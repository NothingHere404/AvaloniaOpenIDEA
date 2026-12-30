//! Avalonia UI for OpenIDEA.
//!
//! Two things live here:
//! * **Live preview** — a pane in the AXAML editor streams interactive
//!   frames from the Avalonia designer via a .NET bridge.
//! * **Project scaffolding** — a command that runs `dotnet new` with the official
//!   Avalonia templates inside the open folder and opens the result in a new window.

use std::collections::{HashMap, HashSet};
use std::time::{Duration, Instant};

use decompile::{
    AVALONIA_XMLNS, CachedLocation, DECOMPILE_TIMER, DecompileKind, DecompileRequest, XAML_XMLNS,
    ensure_decompiler, find_csharp_type, is_xaml_identifier, load_decompile_index,
    qualified_xaml_target, read_project_text, xml_tag_text,
};
use mvvm::{
    MVVM_INDEX_TIMER, MvvmIndex, find_range, line_range, range_for, scan_mvvm, type_declaration,
    word_prefix,
};
use openidea_plugin::diagnostics::DiagnosticsProvider;
use openidea_plugin::host::{self, Command};
use openidea_plugin::providers::{CompletionItem, CompletionKind, CompletionList, Document as EditorDocument, Providers};
use openidea_plugin::text;
use openidea_plugin::views::{Body, View, ViewEvent, Viewport, Views};
use openidea_plugin::{
    Context, Diagnostic, Error, Event, EventKind, FileKind, Invocation, Location, LogLevel,
    NotificationLevel, PickItem, Plugin, Position, Project, Range, Severity, register_plugin,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use completion::{
    apply_case_insensitive_completion_to_open_projects, simple_type_name, xaml_data_type,
};

mod axaml_diagnostics;
mod xaml_events;
mod xaml_values;
mod completion;
mod decompile;
mod mvvm;
mod preview;

use crate::preview::{
    PREVIEW_EDITOR_ID, PREVIEW_IDLE_TIMER, PreviewTarget, Session, WindowState,
    active_axaml_from_editors, focused_axaml, preview_disabled_notice, preview_enabled,
};

fn chinese_ui() -> bool {
    host::locale().split(['-', '_']).next().is_some_and(|language| language.eq_ignore_ascii_case("zh"))
}


#[derive(Clone)]
struct BuildInfo {
    target_path: String,
    host_app: String,
    executable: bool,
}


struct Main {
    /// One previewer session per project window, keyed by the window's project root.
    /// Several OpenIDEA windows (each on a different project) can preview at once
    /// without stealing each other's previewer.
    sessions: HashMap<String, Session>,
    session_counter: u32,
    touch_counter: u64,
    builds: HashMap<String, BuildInfo>,
    preview_targets: HashMap<String, PreviewTarget>,
    preview_projects: HashMap<String, String>,
    windows: HashMap<String, WindowState>,
    preview_idle_timer_active: bool,
    /// Cached CommunityToolkit.Mvvm generated members for editor assistance.
    mvvm: MvvmIndex,
    /// True after `preview.enabled` was observed as off: the previewer processes
    /// have been stopped and nothing runs until the setting is turned back on.
    preview_disabled: bool,
    /// Types waiting for background decompilation (see `DECOMPILE_TIMER`).
    pending_decompiles: Vec<DecompileRequest>,
    /// Whether the repeating decompile poll timer is currently armed.
    decompile_timer_active: bool,
    /// csproj path -> directory of its built assemblies (cached for decompilation).
    decompile_dirs: HashMap<String, String>,
    /// Cached symbol positions in decompiled files (`decompile-index.json`).
    decompile_index: HashMap<String, CachedLocation>,
    /// Latest version seen for each document path and when that version was
    /// first observed. Preview uses it to wait for a typing pause before
    /// rendering and to avoid reading documents while editor providers run.
    recent_documents: HashMap<String, (u64, Instant)>,
    /// When completion, diagnostics or navigation last saw a document change.
    /// Preview work is skipped while this is recent so typing stays responsive.
    last_editor_activity: Option<Instant>,
}

impl Default for Main {
    fn default() -> Self {
        Self {
            sessions: HashMap::new(),
            session_counter: 0,
            touch_counter: 0,
            builds: HashMap::new(),
            preview_targets: HashMap::new(),
            preview_projects: HashMap::new(),
            windows: HashMap::new(),
            preview_idle_timer_active: false,
            mvvm: MvvmIndex::default(),
            preview_disabled: false,
            pending_decompiles: Vec::new(),
            decompile_timer_active: false,
            decompile_dirs: HashMap::new(),
            decompile_index: HashMap::new(),
            recent_documents: HashMap::new(),
            last_editor_activity: None,
        }
    }
}

fn setting_integer(key: &str, default: u64, minimum: u64, maximum: u64) -> u64 {
    host::setting_number(key)
        .filter(|value| value.is_finite())
        .map(|value| value.round().clamp(minimum as f64, maximum as f64) as u64)
        .unwrap_or(default)
}

// ---------------------------------------------------------------------------
// Small path helpers (paths may come with either separator)
// ---------------------------------------------------------------------------

fn norm(path: &str) -> String {
    path.replace('\\', "/")
}

fn trim_dir(path: &str) -> &str {
    path.trim_end_matches(['/', '\\'])
}

fn parent_dir(path: &str) -> &str {
    let p = trim_dir(path);
    match p.rfind(['/', '\\']) {
        Some(i) => &p[..i],
        None => "",
    }
}

fn join(dir: &str, name: &str) -> String {
    format!("{}/{}", trim_dir(dir), name.trim_start_matches(['/', '\\']))
}

fn is_axaml(path: &str) -> bool {
    let lower = path.to_ascii_lowercase();
    lower.ends_with(".axaml") || lower.ends_with(".xaml")
}

/// Project-relative path of `path`, prefixed with `/`, as Avalonia's previewer expects.
fn rel_in_project(project_dir: &str, path: &str) -> String {
    let dir = format!("{}/", norm(project_dir).trim_end_matches('/'));
    let p = norm(path);
    if p.len() > dir.len() && p.get(..dir.len()).is_some_and(|prefix| prefix.eq_ignore_ascii_case(&dir)) {
        format!("/{}", &p[dir.len()..])
    } else {
        format!("/{}", p.rsplit('/').next().unwrap_or(&p))
    }
}

fn base_name(path: &str) -> &str {
    path.rsplit(|c| c == '/' || c == '\\')
        .next()
        .unwrap_or(path)
}

/// Candidate ViewModel file for the background MVVM index. Files with an
/// explicit `x:DataType` or a view-matching name are also found on demand.
fn is_viewmodel_candidate(path: &str) -> bool {
    let name = base_name(path).to_ascii_lowercase();
    name.contains("viewmodel") || name.ends_with("vm.cs")
}

/// Compares two paths from different host APIs, ignoring separator style and case.
fn same_path(a: &str, b: &str) -> bool {
    norm(a).eq_ignore_ascii_case(&norm(b))
}

fn preview_path_key(path: &str) -> String {
    norm(path).to_ascii_lowercase()
}

/// Identifies the project window a previewer session belongs to.
fn project_key(project: &Project) -> String {
    project
        .root()
        .map(|root| norm(&root).to_ascii_lowercase())
        .unwrap_or_default()
}

fn tail(text: &str, max_chars: usize) -> String {
    let count = text.chars().count();
    if count <= max_chars {
        text.to_string()
    } else {
        text.chars().skip(count - max_chars).collect()
    }
}

// ---------------------------------------------------------------------------
// New Avalonia files and language-server bootstrap
// ---------------------------------------------------------------------------

const LSP_PACKAGE: &str = "XamlToCSharpGenerator.LanguageServer.Tool";

/// The Project view passes `{ path, paths }` to context-menu commands. Other
/// callers pass a plain path. Accept both.
fn command_path(arg: Option<&str>) -> Option<String> {
    let arg = arg?.trim();
    if arg.is_empty() {
        return None;
    }
    if let Ok(value) = serde_json::from_str::<Value>(arg) {
        if let Some(path) = value.get("path").and_then(Value::as_str) {
            return Some(path.to_string());
        }
        if let Some(paths) = value.get("paths").and_then(Value::as_array) {
            if let Some(path) = paths.first().and_then(Value::as_str) {
                return Some(path.to_string());
            }
        }
        if let Some(path) = value.as_str() {
            return Some(path.to_string());
        }
        if let Some(path) = value
            .as_array()
            .and_then(|a| a.first())
            .and_then(Value::as_str)
        {
            return Some(path.to_string());
        }
        return None;
    }
    Some(arg.to_string())
}

fn looks_like_file(path: &str) -> bool {
    let name = base_name(path);
    name.contains('.') && !name.starts_with('.')
}

/// Resolves a selected path (absolute or project-relative) to the directory a
/// new view file should be created in.
fn resolve_target_dir(project: &Project, path: &str) -> Option<String> {
    let path = path.trim();
    if path.is_empty() {
        return None;
    }
    let normalized = norm(path);
    let candidate = if (normalized.len() >= 2 && normalized.as_bytes()[1] == b':')
        || normalized.starts_with('/')
        || normalized.starts_with("//")
    {
        normalized
    } else {
        let root = project.root().ok()?;
        join(&root, &normalized)
    };
    let candidate = trim_dir(&candidate).to_string();
    if candidate.is_empty() {
        return None;
    }
    match project.stat(&candidate) {
        Ok(stat) if stat.kind == FileKind::Directory => Some(candidate),
        Ok(stat) if stat.kind == FileKind::File => Some(parent_dir(&candidate).to_string()),
        _ if looks_like_file(&candidate) => Some(parent_dir(&candidate).to_string()),
        _ => Some(candidate),
    }
}

fn target_dir_from(
    ctx: &Invocation,
    arg: Option<&str>,
    project: &Project,
) -> Result<String, Error> {
    // Right-clicking in the Project view puts the clicked file/folder into the
    // invocation; prefer it so a file open in another folder cannot redirect
    // the new view to the wrong directory.
    for path in ctx.selected_paths() {
        if let Some(dir) = resolve_target_dir(project, &path) {
            return Ok(dir);
        }
    }
    if let Some(path) = command_path(arg) {
        if let Some(dir) = resolve_target_dir(project, &path) {
            return Ok(dir);
        }
    }
    if let Some(editor) = ctx.editor() {
        let path = editor.path();
        if !path.is_empty() {
            return Ok(norm(parent_dir(&path)));
        }
    }
    Ok(norm(&project.root()?))
}

fn relative_dir(from: &str, to: &str) -> String {
    let from = norm(from);
    let to = norm(to);
    let from = trim_dir(&from);
    let to = trim_dir(&to);
    if from.is_empty() {
        return to.trim_start_matches('/').to_string();
    }
    if to.len() <= from.len() || to.as_bytes()[from.len()] != b'/' {
        return String::new();
    }
    match (to.get(..from.len()), to.get(from.len() + 1..)) {
        (Some(head), Some(rest)) if head.eq_ignore_ascii_case(from) => rest.to_string(),
        _ => String::new(),
    }
}

fn extract_root_namespace(csproj: &str) -> Option<String> {
    let start = csproj.find("<RootNamespace>")? + "<RootNamespace>".len();
    let rest = &csproj[start..];
    let end = rest.find("</RootNamespace>")?;
    let value = rest[..end].trim();
    if value.is_empty() {
        None
    } else {
        Some(value.to_string())
    }
}

/// Expands the MSBuild property references commonly used in `RootNamespace`.
fn expand_root_namespace(value: &str, project_name: &str) -> String {
    value
        .replace("$(MSBuildProjectName)", project_name)
        .replace("$(AssemblyName)", project_name)
}

fn sanitize_namespace_segment(segment: &str) -> String {
    let mut out = String::new();
    for (i, c) in segment.chars().enumerate() {
        if c.is_alphanumeric() || c == '_' {
            if i == 0 && c.is_numeric() {
                out.push('_');
            }
            out.push(c);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() {
        "Segment".to_string()
    } else {
        out
    }
}

/// Namespace of a folder: `<RootNamespace>` of the nearest .csproj plus the
/// folder path below it, with separators replaced by dots.
fn namespace_for_dir(project: &Project, dir: &str) -> Result<String, Error> {
    let probe = join(dir, "__namespace_probe__.cs");
    let csproj = find_csproj(project, &probe)?;
    let csproj_dir = parent_dir(&csproj);
    let text = project.read_file(&csproj)?;
    let project_name = base_name(&csproj)
        .rsplit_once('.')
        .map(|(stem, _)| stem.to_string())
        .unwrap_or_else(|| base_name(&csproj).to_string());
    let root = extract_root_namespace(&text)
        .map(|value| expand_root_namespace(&value, &project_name))
        .filter(|value| !value.contains("$("))
        .unwrap_or_else(|| project_name.clone());
    let mut parts: Vec<String> = root
        .split('.')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_string)
        .collect();
    if parts.is_empty() {
        parts.push(sanitize_namespace_segment(&project_name));
    }
    for segment in relative_dir(csproj_dir, dir).split(['/', '\\']) {
        if segment.is_empty() || segment == "." || segment == ".." {
            continue;
        }
        parts.push(sanitize_namespace_segment(segment));
    }
    Ok(parts.join("."))
}

fn validate_class_name(name: &str) -> Result<(), Error> {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return Err(Error::Failed("The name cannot be empty.".into()));
    };
    if !(first.is_alphabetic() || first == '_') || !chars.all(|c| c.is_alphanumeric() || c == '_') {
        return Err(Error::Failed(
            "Use a C# identifier: letters, digits and '_', starting with a letter or '_'.".into(),
        ));
    }
    Ok(())
}

fn paired_file_contents(kind: &str, name: &str, namespace: &str) -> (String, String) {
    let (root, size, base) = if kind == "Window" {
        ("Window", " Width=\"800\" Height=\"450\"", "Window")
    } else {
        ("UserControl", "", "UserControl")
    };
    let axaml = format!(
        "<{root} xmlns=\"https://github.com/avaloniaui\"\n\
         \x20        xmlns:x=\"http://schemas.microsoft.com/winfx/2006/xaml\"\n\
         \x20        x:Class=\"{namespace}.{name}\"{size}>\n\
         \x20   <Grid>\n\
         \x20   </Grid>\n\
         </{root}>\n"
    );
    let code_behind = format!(
        "using Avalonia.Controls;\n\n\
         namespace {namespace}\n\
         {{\n\
         \x20   public partial class {name} : {base}\n\
         \x20   {{\n\
         \x20       public {name}()\n\
         \x20       {{\n\
         \x20           InitializeComponent();\n\
         \x20       }}\n\
         \x20   }}\n\
         }}\n"
    );
    (axaml, code_behind)
}

/// Major version of the .NET SDK selected for `project` (it honours a
/// `global.json` because the command runs in the project directory).
fn dotnet_sdk_major(project: &Project) -> Option<u32> {
    let out = host::run_command(
        &Command::new("dotnet").args(["--version"]),
        Some(project),
        None,
    )
    .ok()?;
    if out.status != Some(0) {
        return None;
    }
    out.stdout.trim().split('.').next()?.parse().ok()
}

/// Installs the XAML language server once. Everything is best-effort: no
// permission or .NET SDK means no failure of the plugin itself.
fn ensure_axsg_lsp() {
    let list = match host::run_command(
        &Command::new("dotnet").args(["tool", "list", "--global"]),
        None,
        None,
    ) {
        Ok(output) => output,
        Err(e) => {
            host::log(
                LogLevel::Debug,
                &format!("Cannot check global .NET tools: {e}"),
            );
            return;
        }
    };
    if list.status != Some(0) {
        host::log(
            LogLevel::Debug,
            &format!("dotnet tool list failed: {}", tail(&list.stderr, 1000)),
        );
        return;
    }
    if list
        .stdout
        .to_ascii_lowercase()
        .contains("xamltocsharpgenerator.languageserver.tool")
    {
        return;
    }
    let output = match host::run_command(
        &Command::new("dotnet").args(["tool", "install", "--global", LSP_PACKAGE, "--prerelease"]),
        None,
        None,
    ) {
        Ok(output) => output,
        Err(e) => {
            host::notify(
                NotificationLevel::Warning,
                "Avalonia language server",
                &format!("Could not install axsg-lsp automatically: {e}"),
            );
            return;
        }
    };
    let combined = format!("{}{}", output.stdout, output.stderr);
    if output.status == Some(0) || combined.to_ascii_lowercase().contains("already installed") {
        host::notify(
            NotificationLevel::Info,
            "Avalonia language server installed",
            "axsg-lsp is ready. Restart OpenIDEA so the IDE can discover it for XAML completion and navigation.",
        );
    } else {
        host::notify(
            NotificationLevel::Warning,
            "Avalonia language server",
            &format!(
                "Automatic installation of axsg-lsp failed:\n{}\nInstall it manually with: dotnet tool install --global XamlToCSharpGenerator.LanguageServer.Tool --prerelease",
                tail(&combined, 700)
            ),
        );
    }
}


fn axaml_attribute_definition(
    source: &str, offset: usize, path: &str,
) -> Option<AxamlAttributeDefinition> {
    let document = roxmltree::Document::parse(source).ok()?;
    let node = document.descendants().filter(|node| node.is_element() && node.range().contains(&offset)).last()?;
    for attribute in node.attributes() {
        let name = attribute.range_qname();
        let value = attribute.range_value();
        let on_name = name.contains(&offset);
        if !on_name && !value.contains(&offset) { continue; }
        if on_name && source[name.clone()].contains('.') {
            return qualified_xaml_target(node, source, name, offset)
                .map(|(key, kind)| AxamlAttributeDefinition::Decompile(key, kind));
        }
        if !on_name && node.tag_name().name() == "Setter"
            && attribute.namespace().is_none() && attribute.name() == "Property"
        {
            return qualified_xaml_target(node, source, value, offset)
                .map(|(key, kind)| AxamlAttributeDefinition::Decompile(key, kind));
        }
        let handler = attribute.value().trim();
        if attribute.namespace().is_none() && is_xaml_identifier(handler) {
            let class = document.root_element().attribute((XAML_XMLNS, "Class"))?;
            let project = host::project_of(path)?;
            return axaml_code_behind_handler(&project, path, Some(class), handler)
                .map(AxamlAttributeDefinition::Source);
        }
        break;
    }
    None
}

enum AxamlAttributeDefinition {
    Decompile(String, DecompileKind),
    Source(Location),
}

fn axaml_code_behind_handler(project: &Project, path: &str, class: Option<&str>, handler: &str) -> Option<Location> {
    let paired = format!("{path}.cs");
    if let Some(source) = read_project_text(project, &paired) {
        if let Some(location) = find_csharp_member(&source, &paired, handler, true) {
            return Some(location);
        }
    }
    let class = class?;
    let (namespace, name) = class.rsplit_once('.').unwrap_or(("", class));
    if !is_xaml_identifier(name) { return None; }
    for glob in [format!("**/{name}.axaml.cs"), format!("**/{name}.cs"), format!("**/{name}.*.cs")] {
        for candidate in project.find_files(&glob, 32).unwrap_or_default() {
            if same_path(&candidate, &paired) { continue; }
            let Some(source) = read_project_text(project, &candidate) else { continue; };
            let source_namespace = source.lines().find_map(|line| {
                line.trim_start().strip_prefix("namespace ").map(|value| value.split([';', '{']).next().unwrap_or_default().trim())
            }).unwrap_or_default();
            if source_namespace == namespace && find_csharp_type(&source, &candidate, name).is_some() {
                if let Some(location) = find_csharp_member(&source, &candidate, handler, true) {
                    return Some(location);
                }
            }
        }
    }
    None
}

fn axaml_stem(path: &str) -> String {
    let name = base_name(path);
    name.rsplit_once('.')
        .map(|(stem, _)| stem)
        .unwrap_or(name)
        .to_string()
}

fn utf16_len(text: &str) -> u32 {
    text.chars().map(|c| c.len_utf16() as u32).sum()
}

fn is_xaml_word_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '-'
}

/// Identifier under the caret (or immediately before it), excluding `.` and `:`
/// so a qualified `vm:MainWindowViewModel` yields `MainWindowViewModel`.
fn xaml_word_at(text: &str, offset: usize) -> Option<(usize, usize, String)> {
    let mut pos = offset.min(text.len());
    while pos > 0 && !text.is_char_boundary(pos) {
        pos -= 1;
    }
    let current = text[pos..].chars().next();
    if !current.is_some_and(is_xaml_word_char) {
        if pos == 0 {
            return None;
        }
        let previous = text[..pos].chars().next_back()?;
        if !is_xaml_word_char(previous) {
            return None;
        }
        pos -= previous.len_utf8();
    }
    let mut start = pos;
    while let Some((i, c)) = text[..start].char_indices().next_back() {
        if is_xaml_word_char(c) {
            start = i;
        } else {
            break;
        }
    }
    let mut end = pos;
    for (i, c) in text[pos..].char_indices() {
        if is_xaml_word_char(c) {
            end = pos + i + c.len_utf8();
        } else {
            break;
        }
    }
    (start < end).then(|| (start, end, text[start..end].to_string()))
}

/// Attribute whose quoted value contains the caret: `(name, value)`.
fn attribute_value_at(line: &str, rel: usize) -> Option<(String, String)> {
    let before = line.get(..rel)?;
    let open_rel = before.rfind('"').or_else(|| before.rfind('\''))?;
    let quote = line[open_rel..].chars().next()?;
    let value_start = open_rel + quote.len_utf8();
    let rest = line.get(value_start..)?;
    let value_end = value_start + rest.find(quote)?;
    if rel < value_start || rel > value_end {
        return None;
    }
    let eq_part = line.get(..open_rel)?.trim_end();
    let attr_end = eq_part.strip_suffix('=')?.trim_end();
    let attr_start = attr_end
        .rfind(|c: char| c.is_whitespace() || c == '<')
        .map_or(0, |i| i + 1);
    let attr = attr_end[attr_start..].trim();
    (!attr.is_empty()).then(|| (attr.to_string(), line[value_start..value_end].to_string()))
}

fn is_cs_ident_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

fn find_identifier(line: &str, name: &str) -> Option<usize> {
    if name.is_empty() {
        return None;
    }
    for (i, _) in line.match_indices(name) {
        let before = line[..i].chars().next_back();
        let after = line[i + name.len()..].chars().next();
        if !before.is_some_and(is_cs_ident_char) && !after.is_some_and(is_cs_ident_char) {
            return Some(i);
        }
    }
    None
}

fn location_from_pos(
    path: &str,
    raw_line: &str,
    line_no: u32,
    byte_index: usize,
    len: usize,
) -> Location {
    let column: u32 = raw_line[..byte_index]
        .chars()
        .map(|c| c.len_utf16() as u32)
        .sum();
    let width: u32 = raw_line[byte_index..byte_index + len]
        .chars()
        .map(|c| c.len_utf16() as u32)
        .sum();
    Location {
        path: path.to_string(),
        range: Range::new(
            Position::new(line_no, column),
            Position::new(line_no, column + width),
        ),
    }
}

/// Finds a C# method (or, when `method_only` is false, a property/field) named `name`.
fn find_csharp_member(text: &str, path: &str, name: &str, method_only: bool) -> Option<Location> {
    for (idx, raw) in text.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty()
            || line.starts_with("//")
            || line.starts_with("/*")
            || line.starts_with('*')
            || line.starts_with('[')
            || line.starts_with("using ")
            || line.contains(" class ")
            || line.contains(" struct ")
            || line.contains(" record ")
            || line.contains(" interface ")
        {
            continue;
        }
        let Some(pos) = find_identifier(raw, name) else {
            continue;
        };
        let after = raw[pos + name.len()..].trim_start();
        if after.starts_with('(') {
            let before = raw[..pos].trim_end();
            if method_only && before.split_whitespace().next_back() != Some("void") {
                continue;
            }
            if before.ends_with('.') || before.ends_with("new") || before.ends_with('=') {
                continue;
            }
            return Some(location_from_pos(path, raw, idx as u32, pos, name.len()));
        }
        if !method_only
            && (after.starts_with('{') || after.starts_with("=>") || after.starts_with(';'))
            && line.contains(' ')
        {
            return Some(location_from_pos(path, raw, idx as u32, pos, name.len()));
        }
    }
    None
}


fn ensure_tool_files(dir: &str, files: &[(&str, &[u8])], what: &str) -> Result<(), Error> {
    for (name, bytes) in files {
        let path = join(dir, name);
        let up_to_date = host::fs::read_bytes(&path)
            .map(|b| b.as_slice() == *bytes)
            .unwrap_or(false);
        if !up_to_date {
            host::fs::write_bytes(&path, bytes).map_err(|e| {
                Error::Failed(format!("Cannot write the embedded {what} file {path}: {e}"))
            })?;
        }
    }
    Ok(())
}


fn find_csproj(project: &Project, xaml_path: &str) -> Result<String, Error> {
    let root = norm(&project.root()?);
    let root_prefix = format!("{}/", root.trim_end_matches('/'));
    let path = norm(xaml_path);
    let relative = path.get(..root_prefix.len())
        .filter(|prefix| prefix.eq_ignore_ascii_case(&root_prefix))
        .and_then(|_| path.get(root_prefix.len()..))
        .filter(|relative| !relative.is_empty() && !relative.split('/').any(|part| matches!(part, "" | "." | "..")))
        .ok_or_else(|| Error::Failed(format!("{xaml_path} is not inside the open workspace {root}. Open the folder containing the Avalonia project and this file.")))?;

    let mut dir = parent_dir(relative);
    loop {
        let absolute_dir = if dir.is_empty() {
            root.trim_end_matches('/').to_string()
        } else {
            join(&root, dir)
        };
        let dir_name = base_name(&absolute_dir);
        if !dir_name.is_empty() && !dir_name.ends_with(':') {
            let candidate = join(&absolute_dir, &format!("{dir_name}.csproj"));
            if project.stat(&candidate).is_ok_and(|stat| stat.kind == FileKind::File) {
                return Ok(candidate);
            }
        }

        let glob_dir = dir.replace('[', "[[]").replace('?', "[?]").replace('*', "[*]")
            .replace('{', "[{]").replace('}', "[}]");
        let glob = if dir.is_empty() { "*.csproj".into() } else { format!("{glob_dir}/*.csproj") };
        let mut matches = project.find_files(&glob, 64)?.into_iter()
            .filter(|candidate| same_path(parent_dir(candidate), &absolute_dir));
        if let Some(first) = matches.next() {
            if let Some(second) = matches.next() {
                return Err(Error::Failed(format!("Multiple .csproj files can own {xaml_path}: {} and {}. The preview cannot select one safely.", base_name(&first), base_name(&second))));
            }
            return Ok(first);
        }
        if dir.is_empty() { break; }
        dir = parent_dir(dir);
    }
    Err(Error::Failed(format!("No .csproj was found from {xaml_path} up to workspace {root}. Open the folder containing the Avalonia .csproj, and check that it is visible to the workspace.")))
}

/// Parses the JSON printed by property-only MSBuild evaluation.
fn parse_props(stdout: &str, csproj: &str) -> Result<BuildInfo, String> {
    let start = stdout.find('{').ok_or("no JSON in the MSBuild output")?;
    let end = stdout.rfind('}').ok_or("no JSON in the MSBuild output")?;
    let value: Value = serde_json::from_str(&stdout[start..=end]).map_err(|e| e.to_string())?;
    let props = value
        .get("Properties")
        .ok_or("the MSBuild output has no Properties object")?;
    let get = |key: &str| {
        props
            .get(key)
            .and_then(|v| v.as_str())
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_string)
    };
    let target_path = get("TargetPath").ok_or_else(|| format!("TargetPath is empty for {csproj}"))?;
    let host_app = get("AvaloniaPreviewerNetCoreToolPath").unwrap_or_default();
    Ok(BuildInfo {
        target_path,
        host_app,
        executable: get("OutputType").is_some_and(|kind| matches!(kind.as_str(), "Exe" | "WinExe")),
    })
}

fn build_info(project: &Project, csproj: &str) -> Result<BuildInfo, Error> {
    let out = host::run_command(
        &Command::new("dotnet").args([
            "msbuild",
            csproj,
            "-nologo",
            "-p:Configuration=Debug",
            "-getProperty:TargetPath,AvaloniaPreviewerNetCoreToolPath,OutputType",
        ]),
        Some(project),
        None,
    )?;
    parse_props(&out.stdout, csproj).map_err(|e| {
        Error::Failed(format!(
            "{e}\n{}",
            tail(&format!("{}{}", out.stdout, out.stderr), 3000)
        ))
    })
}

fn reference_includes(project_xml: &str) -> impl Iterator<Item = &str> {
    project_xml.split("<ProjectReference").skip(1).filter_map(|node| {
        let tag = node.split_once('>')?.0;
        let include = tag.split_once("Include")?.1.trim_start().strip_prefix('=')?.trim_start();
        let quote = include.chars().next().filter(|quote| matches!(quote, '\'' | '"'))?;
        Some(include[1..].split_once(quote)?.0)
    })
}

fn normalized_reference(project_file: &str, reference: &str) -> String {
    let reference = norm(reference);
    let path = if reference.starts_with('/') || reference.as_bytes().get(1) == Some(&b':') {
        reference
    } else {
        join(parent_dir(project_file), &reference)
    };
    let mut parts = Vec::new();
    for part in path.split('/') {
        match part {
            "." => {}
            ".." => { parts.pop(); }
            _ => parts.push(part),
        }
    }
    parts.join("/")
}

fn preview_startup_project(project: &Project, library: &str) -> Result<String, Error> {
    let mut candidates: Vec<String> = project.find_files("**/*.csproj", 500)?.into_iter().filter(|path| {
        !same_path(path, library) && project.read_file(path).is_ok_and(|xml| {
            xml_tag_text(&xml, "OutputType").is_some_and(|kind| matches!(kind.as_str(), "Exe" | "WinExe"))
                && reference_includes(&xml).any(|reference| same_path(&normalized_reference(path, reference), library))
        })
    }).collect();
    if candidates.len() == 1 {
        return Ok(candidates.pop().unwrap());
    }
    Err(Error::Failed(if candidates.is_empty() {
        format!("{} is a class library. Open a workspace containing an Avalonia desktop executable that directly references it, then click Retry.", base_name(library))
    } else {
        format!("Multiple executable projects reference {}: {}. Open a workspace containing just the intended Avalonia startup project and its library, then click Retry.", base_name(library), candidates.join(", "))
    }))
}

impl Main {

    fn axaml_diagnostics(&mut self, doc: &EditorDocument) -> Vec<Diagnostic> {
        let chinese = chinese_ui();
        let mut out = axaml_diagnostics::check(&doc.text, chinese);
        if out.iter().any(|item| item.severity == Severity::Error) {
            return out;
        }
        if !doc.text.contains("Command=") {
            return out;
        }
        let members = self.cached_mvvm_members();
        let known: HashSet<&str> = members.map(|member| member.name.as_str()).collect();
        if known.is_empty() {
            return Vec::new();
        }
        let mut running = 0usize;
        for line_with_end in doc.text.split_inclusive('\n') {
            let line = line_with_end.trim_end_matches(['\n', '\r']);
            let line_start = running;
            running += line_with_end.len();
            let Some(cmd) = line.find("Command=") else {
                continue;
            };
            let rest = &line[cmd + "Command=".len()..];
            let Some(bind) = rest.find("{Binding") else {
                continue;
            };
            let after = &rest[bind + "{Binding".len()..];
            let expr = after.split(['}', ',']).next().unwrap_or("").trim();
            if expr.is_empty()
                || expr.contains('.')
                || expr.contains("ElementName")
                || expr.contains("StaticResource")
                || expr.contains("RelativeSource")
                || expr.contains("x:Static")
            {
                continue;
            }
            let leading = after.len() - after.trim_start().len();
            let expr_start =
                line_start + cmd + "Command=".len() + bind + "{Binding".len() + leading;
            let range = range_for(&doc.text, expr_start, expr_start + expr.len());
            if let Some(base) = expr.strip_suffix("Command") {
                if base.is_empty() || known.contains(expr) {
                    continue;
                }
                if known.contains(format!("{base}Command").as_str()) {
                    out.push(
                        Diagnostic::new(
                            range,
                            Severity::Warning,
                            if chinese { format!("未找到命令 `{expr}`，请绑定到 `{base}Command`。") } else { format!("No command named `{expr}` was found; bind to `{base}Command` instead.") },
                        )
                        .code("AVXAML001"),
                    );
                }
            } else if known.contains(format!("{expr}Command").as_str()) {
                out.push(
                    Diagnostic::new(
                        range,
                        Severity::Warning,
                        if chinese { format!("未找到命令 `{expr}`，Toolkit 生成的名称是 `{expr}Command`。") } else { format!("No command named `{expr}` was found; the Toolkit generates `{expr}Command`.") },
                    )
                    .code("AVXAML001"),
                );
            } else if !known.contains(expr) {
                out.push(
                    Diagnostic::new(
                        range,
                        Severity::Warning,
                        if chinese { format!("项目的 ViewModel 中未找到声明或生成的命令 `{expr}`。") } else { format!("No generated or declared command named `{expr}` was found in the project's ViewModels.") },
                    )
                    .code("AVXAML002"),
                );
            }
        }
        out
    }

    fn create_paired_files(
        &mut self,
        ctx: &Invocation,
        arg: Option<&str>,
        kind: &str,
    ) -> Result<Option<String>, Error> {
        let Some(project) = ctx.project() else {
            host::notify(
                NotificationLevel::Warning,
                "Avalonia",
                "Open a folder first, then add an Avalonia file from the Project view.",
            );
            return Ok(None);
        };
        let dir = target_dir_from(ctx, arg, &project)?;
        let namespace = namespace_for_dir(&project, &dir)?;
        let default_name = if kind == "Window" {
            "Window1"
        } else {
            "UserControl1"
        };
        let Some(input) = host::input(&format!("Avalonia: new {kind} name"), Some(default_name))?
        else {
            return Ok(None);
        };
        let mut name = input.trim();
        if let Some(stem) = name
            .strip_suffix(".axaml.cs")
            .or_else(|| name.strip_suffix(".axaml"))
        {
            name = stem;
        }
        validate_class_name(name)?;
        let name = name.to_string();

        let axaml_path = join(&dir, &format!("{name}.axaml"));
        let code_path = join(&dir, &format!("{name}.axaml.cs"));
        for path in [&axaml_path, &code_path] {
            if project.exists(path).unwrap_or(false) {
                return Err(Error::Failed(format!("{path} already exists.")));
            }
        }
        let (axaml, code_behind) = paired_file_contents(kind, &name, &namespace);
        project.write_file(&axaml_path, &axaml)?;
        project.write_file(&code_path, &code_behind)?;
        let _ = host::open_location(&axaml_path, 0, 0);
        host::notify(
            NotificationLevel::Info,
            "Avalonia files created",
            &format!("{axaml_path}\n{code_path}\nNamespace: {namespace}"),
        );
        Ok(None)
    }

    fn new_project(&mut self, ctx: &Invocation) -> Result<Option<String>, Error> {
        let Some(project) = ctx.project() else {
            host::notify(
                NotificationLevel::Warning,
                "Avalonia",
                "Open a folder first (File › Open), then run Avalonia: New Project again. The project is created inside the open folder.",
            );
            return Ok(None);
        };
        let Some(template) = host::pick(
            "Avalonia: choose a project template",
            &[
                PickItem::new("avalonia.mvvm", "Avalonia MVVM App")
                    .description("Recommended: views, view models and CommunityToolkit.Mvvm"),
                PickItem::new("avalonia.app", "Avalonia App")
                    .description("Minimal code-behind application"),
                PickItem::new("avalonia.xplat", "Avalonia Cross-Platform Solution")
                    .description("Desktop plus Android, iOS and browser heads"),
            ],
        )?
        else {
            return Ok(None);
        };
        let Some(name) = host::input("Avalonia: project name", Some("MyAvaloniaApp"))? else {
            return Ok(None);
        };
        let name = name.trim().to_string();
        if name.is_empty()
            || name.starts_with('.')
            || !name
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.'))
        {
            host::notify(
                NotificationLevel::Error,
                "Avalonia",
                "Use a project name made of letters, digits, '_', '-' or '.' (no spaces or path separators).",
            );
            return Ok(None);
        }
        let root = project.root()?;
        let task = host::begin_task("Creating Avalonia project", false);

        let list = host::run_command(
            &Command::new("dotnet").args(["new", "list", "avalonia"]),
            Some(&project),
            None,
        );
        let installed = list
            .map(|o| o.stdout.to_ascii_lowercase().contains("avalonia.app"))
            .unwrap_or(false);
        if !installed {
            task.report(0, Some(2), Some("Installing Avalonia.Templates"));
            let out = host::run_command(
                &Command::new("dotnet").args(["new", "install", "Avalonia.Templates"]),
                Some(&project),
                None,
            )?;
            if out.status != Some(0) {
                return Err(Error::Failed(format!(
                    "Could not install Avalonia.Templates:\n{}",
                    tail(&format!("{}{}", out.stdout, out.stderr), 3000)
                )));
            }
        }
        task.report(1, Some(2), Some("Running dotnet new"));
        let mut command = Command::new("dotnet").args([
            "new",
            &template,
            "-o",
            &name,
            "-n",
            &name,
            "--no-restore",
        ]);
        // Avalonia 12 templates default to net11.0 even when the selected SDK is
        // .NET 10; ask for net10.0 explicitly so new projects build on the
        // minimum supported SDK (and on Windows 10 machines with .NET 10 only).
        if dotnet_sdk_major(&project).is_some_and(|major| major <= 10) {
            command = command.arg("-f").arg("net10.0");
        }
        let out = host::run_command(&command, Some(&project), None)?;
        if out.status != Some(0) {
            return Err(Error::Failed(format!(
                "dotnet new {template} failed:\n{}",
                tail(&format!("{}{}", out.stdout, out.stderr), 3000)
            )));
        }
        let new_dir = join(&root, &name);
        host::notify(
            NotificationLevel::Info,
            "Avalonia project created",
            &format!(
                "{new_dir}\nOpen the new window and edit any .axaml file: the Avalonia Preview opens beside it."
            ),
        );
        let _ = host::open_project(&new_dir, true);
        Ok(None)
    }
}

fn csharp_diagnostics(doc: &EditorDocument) -> Vec<Diagnostic> {
    let symbols = scan_mvvm(&doc.text);
    let mut out = Vec::new();

    if symbols.observable_attribute
        && !symbols.uses_component_model
        && !doc
            .text
            .contains("CommunityToolkit.Mvvm.ComponentModel.ObservableProperty")
    {
        out.push(
            Diagnostic::new(
                find_range(&doc.text, "[ObservableProperty"),
                Severity::Warning,
                "Add `using CommunityToolkit.Mvvm.ComponentModel;` for [ObservableProperty].",
            )
            .code("AVMVVM001"),
        );
    }
    if symbols.relay_attribute
        && !symbols.uses_input
        && !doc
            .text
            .contains("CommunityToolkit.Mvvm.Input.RelayCommand")
    {
        out.push(
            Diagnostic::new(
                find_range(&doc.text, "[RelayCommand"),
                Severity::Warning,
                "Add `using CommunityToolkit.Mvvm.Input;` for [RelayCommand].",
            )
            .code("AVMVVM002"),
        );
    }
    if (symbols.observable_attribute || symbols.relay_attribute) && !symbols.partial_type {
        out.push(
            Diagnostic::new(
                line_range(&doc.text, symbols.first_generator_line.unwrap_or(0)),
                Severity::Warning,
                "CommunityToolkit.Mvvm generators require a `partial` class. Add `partial` to the class declaration.",
            )
            .code("AVMVVM003"),
        );
    }
    for (line, field) in &symbols.field_naming {
        out.push(
            Diagnostic::new(
                line_range(&doc.text, *line),
                Severity::Hint,
                format!(
                    "The Toolkit expects lowerCamel, _lowerCamel or m_lowerCamel fields; `{field}` may generate an unexpected property name."
                ),
            )
            .code("AVMVVM004"),
        );
    }

    let mut known_members: HashSet<String> = HashSet::new();
    for member in symbols
        .properties
        .iter()
        .chain(symbols.commands.iter())
        .chain(symbols.hooks.iter())
    {
        known_members.insert(member.name.clone());
    }
    for method in &symbols.methods {
        known_members.insert(method.clone());
    }
    for can_execute in &symbols.can_execute {
        if !known_members.contains(can_execute) {
            out.push(
                Diagnostic::new(
                    find_range(&doc.text, can_execute),
                    Severity::Warning,
                    format!(
                        "`{can_execute}` is used as CanExecute but is not declared in this file."
                    ),
                )
                .code("AVMVVM005"),
            );
        }
    }

    let known_commands: HashSet<String> = symbols
        .commands
        .iter()
        .map(|m| m.name.clone())
        .chain(symbols.manual_commands.iter().cloned())
        .collect();
    for command in &symbols.notified_commands {
        if !known_commands.contains(command) {
            out.push(
                Diagnostic::new(
                    find_range(&doc.text, command),
                    Severity::Warning,
                    format!("`{command}` is not a generated or declared command in this file."),
                )
                .code("AVMVVM006"),
            );
        }
    }
    out
}

impl DiagnosticsProvider for Main {
    fn diagnostics(&mut self, doc: &EditorDocument) -> Vec<Diagnostic> {
        self.observe_document_version(&doc.path, doc.version);
        match doc.language.as_str() {
            "csharp" | "cs" => {
                let _ = self.update_mvvm_cache(doc);
                csharp_diagnostics(doc)
            }
            "axaml" | "xaml" => self.axaml_diagnostics(doc),
            _ => Vec::new(),
        }
    }
}

impl Plugin for Main {
    fn activate(&mut self, ctx: &Context) -> Result<(), Error> {
        // Parse the embedded Avalonia control schema (warmed for instant
        // completion/diagnostics) and start the background ViewModel index.
        axaml_diagnostics::warm_schema();
        self.decompile_index = load_decompile_index();
        self.preview_disabled = !preview_enabled();
        if let Ok(projects) = host::projects() {
            if let Some(project) = projects.first() {
                self.kick_mvvm_index(project);
            }
        }
        // Follow the focused/previewed document and the preview setting. Subscribing
        // is best-effort so an older host without some event kinds still works.
        for kind in [
            EventKind::EditorFocused,
            EventKind::FileOpened,
            EventKind::FileClosed,
            EventKind::SettingsChanged,
            EventKind::ProjectClosed,
        ] {
            let _ = host::subscribe(kind);
        }
        if ctx.has("project.write") {
            apply_case_insensitive_completion_to_open_projects();
        }
        if ctx.has("process:dotnet") {
            if let Ok(dir) = host::fs::plugin_dir() {
                if let Err(e) = ensure_decompiler(&dir) {
                    host::log(
                        LogLevel::Debug,
                        &format!("Cannot extract the decompiler helper: {e}"),
                    );
                }
            }
            ensure_axsg_lsp();
        }
        Ok(())
    }

    fn handle_events(&mut self, events: &[Event], ctx: &Invocation) {
        for event in events {
            match event {
                Event::EditorFocused(path) => {
                    if let Some(project) = ctx.project() {
                        match path {
                            Some(path) if is_axaml(path) => self.on_active_editor(&project, path),
                            Some(_) => self.on_non_axaml_editor(&project),
                            None => {}
                        }
                    }
                }
                Event::FileOpened(path) => {
                    // Backup for hosts that only report file-opened: act when the file
                    // is also the focused editor.
                    if let Some(project) = ctx.project() {
                        if host::open_editors().is_ok_and(|editors| editors.iter().any(|editor| editor.active && same_path(&editor.path, path))) {
                            if is_axaml(path) {
                                self.on_active_editor(&project, path);
                            } else {
                                self.on_non_axaml_editor(&project);
                            }
                        }
                    }
                }
                Event::ProjectClosed(root) => {
                    let key = norm(root).to_ascii_lowercase();
                    self.windows.remove(&key);
                    self.sessions.remove(&key);
                    if self.mvvm.root.eq_ignore_ascii_case(&norm(root)) {
                        self.mvvm.reset();
                    }
                }
                Event::Other { kind, data } if kind == "file-closed" => {
                    if let (Some(project), Ok(closed)) = (ctx.project(), serde_json::from_str::<String>(data)) {
                        let key = project_key(&project);
                        if self.windows.get(&key).and_then(|state| state.active_xaml.as_deref()).is_some_and(|active| same_path(active, &closed)) {
                            match active_axaml_from_editors().filter(|path| !same_path(path, &closed)) {
                                Some(path) => self.on_active_editor(&project, &path),
                                None => self.on_non_axaml_editor(&project),
                            }
                        }
                    }
                }
                Event::Timer(id) if id == DECOMPILE_TIMER => {
                    self.on_decompile_timer(ctx);
                }
                Event::Timer(id) if id == PREVIEW_IDLE_TIMER => self.reap_idle_previewers(),
                Event::Timer(id) if id == MVVM_INDEX_TIMER => self.on_mvvm_index_timer(ctx),
                Event::Other { kind, .. } if kind == "settings-changed" => {
                    self.mvvm.files.clear();
                    self.mvvm.versions.clear();
                    self.mvvm.reset_documents();
                    if !preview_enabled() { self.enter_preview_disabled(); }
                }
                _ => {}
            }
        }
        if let Some(project) = ctx.project() {
            self.kick_mvvm_index(&project);
        }
        self.kick_decompile_queue();
    }

    fn run_command(
        &mut self,
        id: &str,
        ctx: &Invocation,
        arg: Option<&str>,
    ) -> Result<Option<String>, Error> {
        match id {
            "preview" | "restart-preview" => {
                if !preview_enabled() {
                    self.enter_preview_disabled();
                    host::notify(NotificationLevel::Info, "Avalonia", preview_disabled_notice());
                    let _ = host::open_settings(None);
                } else if let (Some(project), Some(path)) = (ctx.project(), focused_axaml(ctx)) {
                    if id == "restart-preview" {
                        self.reset_preview(&project_key(&project), &path);
                    } else {
                        host::notify(NotificationLevel::Info, "Avalonia", "Choose Editor and Preview or Preview Only in the AXAML editor header.");
                    }
                } else {
                    host::notify(NotificationLevel::Info, "Avalonia", "Open an .axaml file to preview it.");
                }
                Ok(None)
            }
            "preview-settings" => {
                host::open_settings(None)?;
                Ok(None)
            }
            "new-project" => self.new_project(ctx),
            "new-user-control" => self.create_paired_files(ctx, arg, "UserControl"),
            "new-window" => self.create_paired_files(ctx, arg, "Window"),
            other => Err(Error::NotFound(format!("command {other}"))),
        }
    }
}

impl Views for Main {
    fn render(
        &mut self,
        view: &str,
        _viewport: Option<Viewport>,
        _ctx: &Invocation,
    ) -> Result<View, Error> {
        Ok(View::new(Body::Message(if view == PREVIEW_EDITOR_ID {
            "Avalonia Preview".into()
        } else {
            "".into()
        })))
    }

    fn handle(&mut self, view: &str, event: ViewEvent, ctx: &Invocation) -> Result<(), Error> {
        if view == PREVIEW_EDITOR_ID {
            if let ViewEvent::Message(text) = event {
                self.handle_preview_message(&text, ctx);
            }
        }
        Ok(())
    }
}

register_plugin!(Main, views, providers, diagnostics, completion_list);

#[cfg(test)]
mod tests {
    use super::completion::apply_case_insensitive_completion;
    use super::*;
    use openidea_plugin::providers::Providers;
    use serde_json::json;

    #[test]
    fn relative_xaml_paths_use_forward_slashes() {
        assert_eq!(
            rel_in_project(r"D:\src\App", r"D:\src\App\Views\MainWindow.axaml"),
            "/Views/MainWindow.axaml"
        );
        assert_eq!(
            rel_in_project("/home/me/App", "/home/me/App/Views/Main.axaml"),
            "/Views/Main.axaml"
        );
        assert_eq!(rel_in_project("/src/A", "/中文/Main.axaml"), "/Main.axaml");
    }

    #[test]
    fn axaml_errors_follow_ide_language_and_clear_after_unsaved_fix() {
        use openidea_plugin::mock::MockHost;
        let host = MockHost::install().with_capabilities(&[]);
        let path = "/project/Views/Example.axaml";
        let mut plugin = Main::default();
        host.open_editor(path, "axaml", "<Grid><TextBlock />", &[]);
        host.set_locale("zh-CN");
        host.refresh_diagnostics(&mut plugin);
        assert!(host.provider_diagnostics()[path][0].message.contains("未闭合"));
        host.set_locale("en-US");
        host.refresh_diagnostics(&mut plugin);
        assert_eq!(host.provider_diagnostics()[path][0].code.as_deref(), Some("AVXAML100"));
        assert!(!host.provider_diagnostics()[path][0].message.contains("未闭合"));
        host.type_in_editor("</Grid>");
        host.refresh_diagnostics(&mut plugin);
        assert!(!host.provider_diagnostics().contains_key(path));
        assert!(host.process_runs().is_empty());
    }

    #[test]
    fn resolves_nearest_csproj_in_large_windows_workspace() {
        use openidea_plugin::mock::MockHost;
        let host = MockHost::install();
        let root = "E:/workspace/示例";
        host.set_project_root(Some(root));
        host.add_file("Workspace.csproj", "<Project />");
        for number in 0..510 {
            host.add_file(&format!("A{number:03}/Other.csproj"), "<Project />");
        }
        host.add_file("Z模块/桌面/Shell.App.csproj", "<Project />");
        host.add_file("Z模块/桌面/Views/Child/Child.csproj", "<Project />");
        let project = host.invocation().project().unwrap();
        let path = r"e:/workspace/示例/Z模块/桌面/Views\ArchiveAddView.axaml";
        assert_eq!(find_csproj(&project, path).unwrap(), "E:/workspace/示例/Z模块/桌面/Shell.App.csproj");
        assert!(find_csproj(&project, "E:/workspace/示例-other/Main.axaml").is_err());
    }

    #[test]
    fn prefers_project_named_after_its_folder_and_rejects_ambiguous_siblings() {
        use openidea_plugin::mock::MockHost;
        let host = MockHost::install();
        host.add_file("Module/Alpha.csproj", "<Project />");
        host.add_file("Module/Beta.csproj", "<Project />");
        let project = host.invocation().project().unwrap();
        let path = "/project/Module/Views/Main.axaml";
        assert!(find_csproj(&project, path).unwrap_err().to_string().contains("Multiple .csproj"));
        host.add_file("Module/Module.csproj", "<Project />");
        assert_eq!(find_csproj(&project, path).unwrap(), "/project/Module/Module.csproj");
    }

    #[test]
    fn parses_msbuild_properties() {
        let json = r#"{
          "Properties": {
            "TargetPath": "D:\\src\\App\\bin\\Debug\\net11.0\\App.dll",
            "AvaloniaPreviewerNetCoreToolPath": "D:\\nuget\\avalonia\\12.2.2\\tools\\net8.0\\designer\\Avalonia.Designer.HostApp.dll",
            "OutputType": "WinExe"
          }
        }"#;
        let info = parse_props(json, r"D:\src\App\App.csproj").expect("properties");
        assert!(info.target_path.ends_with("App.dll"));
        assert!(info.host_app.ends_with("Avalonia.Designer.HostApp.dll"));
        assert!(info.executable);
    }

    #[test]
    fn recognizes_desktop_startup_project_for_referenced_library() {
        use openidea_plugin::mock::MockHost;
        let host = MockHost::install();
        let invocation = host.invocation();
        let project = invocation.project().unwrap();
        let library = "/project/Library/Views.csproj";
        let startup = "/project/Sample/Desktop.csproj";
        host.add_file(library, "<Project />");
        host.add_file(startup, r#"<Project><PropertyGroup><OutputType>WinExe</OutputType></PropertyGroup><ItemGroup><ProjectReference Include='..\Library\Views.csproj' /></ItemGroup></Project>"#);
        host.add_file("/project/Other/Other.csproj", r#"<Project><PropertyGroup><OutputType>Exe</OutputType></PropertyGroup><ItemGroup><ProjectReference Include="../Library/Other.csproj" /></ItemGroup></Project>"#);
        assert_eq!(preview_startup_project(&project, library).unwrap(), startup);
    }

    #[test]
    fn parses_project_view_command_paths() {
        assert_eq!(command_path(Some(r"/p/Views")), Some("/p/Views".into()));
        assert_eq!(
            command_path(Some(
                r#"{"path":"/p/Views/UserControl1.axaml","paths":["/p/Views/UserControl1.axaml"]}"#
            )),
            Some("/p/Views/UserControl1.axaml".into())
        );
        assert_eq!(
            command_path(Some(r#"{"paths":["/p/Views","/p/Other"]}"#)),
            Some("/p/Views".into())
        );
        assert_eq!(command_path(Some(r#""/p/Views""#)), Some("/p/Views".into()));
        assert_eq!(
            command_path(Some(r#"["/p/Views"]"#)),
            Some("/p/Views".into())
        );
    }

    #[test]
    fn infers_namespace_segments() {
        assert_eq!(
            extract_root_namespace(
                "<Project>\n  <RootNamespace>My.App</RootNamespace>\n</Project>"
            ),
            Some("My.App".into())
        );
        assert_eq!(
            extract_root_namespace(
                "<Project>\n  <RootNamespace>\n    My.App\n  </RootNamespace>\n</Project>"
            ),
            Some("My.App".into())
        );
        assert_eq!(
            expand_root_namespace("$(MSBuildProjectName).Views", "Demo"),
            "Demo.Views"
        );
        assert_eq!(sanitize_namespace_segment("View Models"), "View_Models");
        assert_eq!(sanitize_namespace_segment("2d"), "_2d");
        assert_eq!(sanitize_namespace_segment("视图"), "视图");
        assert_eq!(
            relative_dir(r"D:\src\App", r"D:\src\App\Views\Shared"),
            "Views/Shared"
        );
        assert_eq!(relative_dir("D:/src/App", "D:/src/App"), "");
        assert_eq!(relative_dir("D:/src/App", "D:/src/App2/Views"), "");
        assert_eq!(relative_dir("D:/src/App", "d:/SRC/app/Views"), "Views");
        assert!(validate_class_name("LoginView").is_ok());
        assert!(validate_class_name("登录视图").is_ok());
        assert!(validate_class_name("1Login").is_err());
        assert!(validate_class_name("Login-View").is_err());
    }


    pub(crate) fn host_project(path: &str) -> openidea_plugin::Project {
        // Test helper: obtain the mock project handle through a command-like lookup.
        let project = openidea_plugin::host::project_of(path).expect("mock project");
        project
    }

    #[test]
    fn compares_paths_across_separator_styles_and_case() {
        assert!(same_path(
            r"D:\src\App\Views\Main.axaml",
            "d:/src/app/views/main.axaml"
        ));
        assert!(!same_path(
            "D:/src/App/Views/A.axaml",
            "D:/src/App/Views/B.axaml"
        ));
    }

    #[test]
    fn value_completion_marks_list_incomplete_to_skip_the_language_server() {
        use openidea_plugin::mock::MockHost;
        let _host = MockHost::install();
        let source = r#"<Button HorizontalAlignment="Ce" />"#;
        let doc = EditorDocument {
            path: "/project/Main.axaml".into(),
            language: "axaml".into(),
            version: 1,
            text: source.into(),
        };
        let mut main = Main::default();
        let at = text::position(source, source.find("Ce").unwrap() + 2);
        let list = main.completion_list(&doc, at, None);
        assert!(list.items.iter().any(|item| item.label == "Center"));
        assert!(list.incomplete, "typing on asks only this plugin");

        let source = r#"<Button Command="{Binding Sa}" />"#;
        let doc = EditorDocument {
            path: "/project/Main.axaml".into(),
            language: "axaml".into(),
            version: 1,
            text: source.into(),
        };
        let at = text::position(source, source.find("Sa}").unwrap() + 2);
        let list = main.completion_list(&doc, at, None);
        assert!(!list.incomplete, "binding completion keeps the language server authoritative");
    }

    #[test]

    #[test]
    fn creates_paired_axaml_and_code_behind() {
        let (axaml, cs) = paired_file_contents("UserControl", "LoginView", "My.App.Views");
        assert!(axaml.contains("x:Class=\"My.App.Views.LoginView\""));
        assert!(axaml.contains("<UserControl"));
        assert!(cs.contains("namespace My.App.Views"));
        assert!(cs.contains("public partial class LoginView : UserControl"));
        assert!(cs.contains("InitializeComponent();"));

        let (window_axaml, window_cs) = paired_file_contents("Window", "MainWindow", "My.App");
        assert!(window_axaml.contains("<Window"));
        assert!(window_axaml.contains("Width=\"800\" Height=\"450\""));
        assert!(window_cs.contains("public partial class MainWindow : Window"));
    }
}
