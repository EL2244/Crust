//! Holds changed copies to their sources, apart from cfg(test) items, most layout and most line comments.
use std::collections::BTreeMap;

type Items = BTreeMap<String, Vec<String>>;

/// The first of the signs that renames leave.
const SIGN: char = '\u{e000}';

/// The parts of some lines, cut at commas, semicolons and braces outside quotes. White space outside quotes counts
/// between two words or two operators alone, and a comma that ends the line before a closing bracket does not count.
/// Nor does a line comment, but such a comma counts before one.
fn statements(lines: &[&str]) -> Vec<String> {
    let kind = |c: char| (c.is_alphanumeric() || c == '_', "&|<>=+-*/!".contains(c));
    let (text, mut out, mut part) = (lines.join("\n"), Vec::new(), String::new());
    let (mut quoted, mut escaped, mut gap, mut words) = (false, false, false, false);
    for (at, c) in text.char_indices() {
        let (last, rest) = (part.chars().rfind(|c| *c < SIGN), &text[at + c.len_utf8()..]);
        words = c != '\n' && (words || !quoted && c == '/' && rest.starts_with('/'));
        if words {
            continue;
        }
        let letter = !quoted && last == Some('\'') && rest.starts_with('\'');
        quoted ^= c == '"' && !escaped && !letter;
        escaped = c == '\\' && !escaped;
        if quoted || letter || c >= SIGN {
            part.push(c);
        } else if c.is_whitespace() {
            gap = true;
        } else if c != ',' || !rest.starts_with('\n') || !rest.trim_start().starts_with([')', ']', '}']) {
            part.extend((gap && kind(c) != (false, false) && last.map(kind) == Some(kind(c))).then_some(' '));
            part.extend((c != '}' && (c != ',' || part.is_empty())).then_some(c));
            out.extend(",;{}".contains(c).then(|| std::mem::take(&mut part)));
            out.extend((c == '}').then(|| c.to_string()));
            gap = false;
        }
    }
    out.push(part);
    out.retain(|x| !x.is_empty());
    out
}

/// The text without the signs that renames leave.
fn plain(text: &str) -> String {
    text.chars().filter(|c| *c < SIGN).collect()
}

/// The head of an item with no visibility and no generic part.
fn bare(head: &str) -> String {
    let head = plain(head);
    let head = head.trim().trim_start_matches("pub(crate) ").trim_start_matches("pub(super) ");
    let (mut out, mut depth) = (String::new(), 0);
    for c in head.trim_start_matches("pub ").chars() {
        depth += (c == '<') as i32;
        if depth == 0 {
            out.push(c);
        }
        depth -= (c == '>' && depth > 0) as i32;
    }
    out
}

/// Files each item of the lines, which stand at this indent, under its name, after the attributes of its block.
fn file(lines: &[&str], indent: usize, scope: &str, outer: &[&str], out: &mut Items) {
    let apart = |l: &str| l.len() - l.trim_start().len() != indent || l.trim() == "where";
    let goes_on = |l: &str| apart(l) || l.trim_start().starts_with(['}', ')', ']', '{']);
    let (mut at, mut marks) = (0, outer.to_vec());
    while at < lines.len() {
        let end = at + 1 + lines[at + 1..].iter().take_while(|l| goes_on(l)).count();
        let (unit, head) = (&lines[at..end], bare(lines[at]));
        at = end;
        if head.starts_with("#[") {
            marks.extend(unit);
            continue;
        }
        let words = Vec::from_iter(head.split([' ', '(', ':', ';', '{']).filter(|w| !w.is_empty()));
        let open = unit
            .iter()
            .position(|l| l.ends_with('{'))
            .filter(|_| ["impl", "mod", "trait"].contains(&words[0]));
        let marks = std::mem::replace(&mut marks, outer.to_vec());
        if marks.iter().any(|l| l.trim() == "#[cfg(test)]") {
            continue;
        }
        if let Some(open) = open {
            let name = format!("{scope}{}::", words[1..].join("-"));
            out.entry(name.clone()).or_default().extend(statements(&[&marks, &unit[..=open]].concat()));
            file(&unit[open + 1..unit.len() - 1], indent + 4, &name, &marks, out);
        } else if plain(unit[0]).trim_start().starts_with("use ") {
            let imports = out.entry(format!("{scope}use")).or_default();
            imports.push(statements(&[&marks, unit].concat()).join(","));
            imports.sort_by_key(|x| plain(x));
        } else {
            let name = match words[..] {
                ["const", "fn", name, ..] => name.to_string(),
                ["fn" | "const" | "static" | "struct" | "enum" | "type", name, ..] => name.to_string(),
                _ => words.join("-"),
            };
            out.entry(format!("{scope}{name}")).or_default().extend(statements(&[&marks, unit].concat()));
        }
    }
}

/// The items of some files. Each old name must occur, and gives way to a sign of its own and the new name. Three
/// crates bear numbers for names.
fn items(texts: &[&str], renamed: &[(&str, &str)]) -> Items {
    let code = |l: &&str| !l.trim().is_empty() && !l.trim_start().starts_with("//");
    let mut text = Vec::from_iter(texts.concat().lines().filter(code)).join("\n");
    for ((old, new), sign) in renamed.iter().zip(SIGN..) {
        assert!(text.contains(old), "{old}");
        text = text.replace(old, &format!("{sign}{new}"));
    }
    for (at, name) in ["moulin_core::", "moulin_mpc::", "moulin_unaided::"].iter().enumerate() {
        text = text.replace(name, &format!("{at}::"));
    }
    let mut out = Items::new();
    file(&Vec::from_iter(text.lines()), 0, "", &[], &mut out);
    out
}

/// The statements outside a longest common run, those of the source with a minus and the others with a plus, after
/// their place in the run: the last common statement, how often it has come, and the braces since. The second list
/// holds the common statements with a new name, and their places.
fn apart(signed: &[String], b: &[String]) -> [Vec<String>; 2] {
    let a = Vec::from_iter(signed.iter().map(|x| plain(x)));
    let mut run = vec![vec![0; b.len() + 1]; a.len() + 1];
    for i in (0..a.len()).rev() {
        for j in (0..b.len()).rev() {
            run[i][j] = if a[i] == b[j] { run[i + 1][j + 1] + 1 } else { run[i + 1][j].max(run[i][j + 1]) };
        }
    }
    let (mut i, mut j, mut last, mut seen) = (0, 0, ("", 0, 0), BTreeMap::new());
    let (mut out, mut renamed) = (Vec::new(), Vec::new());
    while i < a.len() || j < b.len() {
        if i < a.len() && j < b.len() && a[i] == b[j] {
            let times = seen.entry(&a[i]).and_modify(|n| *n += 1).or_insert(1);
            last = if a[i].len() > 1 { (&a[i], *times, 0) } else { (last.0, last.1, last.2 + 1) };
            out.pop_if(|x: &mut String| x.starts_with(' '));
            out.push(format!(" {} {} {}", last.0, last.1, last.2));
            renamed.extend((signed[i] != a[i]).then(|| format!("{} {times} {}", signed[i], last.2)));
            (i, j) = (i + 1, j + 1);
        } else if j == b.len() || i < a.len() && run[i + 1][j] >= run[i][j + 1] {
            out.push(format!("-{}", signed[i]));
            i += 1;
        } else {
            out.push(format!("+{}", b[j]));
            j += 1;
        }
    }
    out.pop_if(|x| x.starts_with(' '));
    [out, renamed]
}

/// FNV-1a, which shows a change by mistake and no more.
fn pin(parts: &[String]) -> String {
    let step = |x: u32, byte: u8| (x ^ byte as u32).wrapping_mul(0x0100_0193);
    format!("{:08x}", parts.join("\n").bytes().fold(0x811c_9dc5, step))
}

/// The faults of a copy. Items of one name must be equal, but for those with a pin, name=digest, on what the two
/// hold apart. The pin named * is on the items that the source alone holds, the names of those that the copy alone
/// holds, and the places of new names. So a change of the source alone is a fault, and the same change of both is
/// mostly none where it falls on statements that they share, away from a difference.
pub fn faults(
    file: &str,
    source: &[&str],
    copy: &[&str],
    renamed: &[(&str, &str)],
    pins: &str,
) -> Vec<String> {
    let (source, copy) = (items(source, renamed), items(copy, &[]));
    let (both, alone): (Vec<_>, Vec<_>) = source.keys().cloned().partition(|name| copy.contains_key(name));
    let lacks = alone.iter().flat_map(|name| [name].into_iter().chain(&source[name]));
    let adds = copy.keys().filter(|name| !source.contains_key(*name));
    let (mut found, mut rest) =
        (BTreeMap::new(), Vec::from_iter(lacks.cloned().chain(adds.map(|name| format!("+{name}")))));
    for name in &both {
        let [parts, renamed] = apart(&source[name], &copy[name]);
        rest.extend(renamed.iter().map(|x| format!("={name} {x}")));
        found.insert(name.as_str(), parts);
    }
    found.insert("*", rest);
    found.retain(|_, parts| !parts.is_empty());
    let mut pins = BTreeMap::from_iter(pins.split_whitespace().map(|x| x.rsplit_once('=').expect("a pin")));
    let mut out = Vec::new();
    for (name, parts) in &found {
        if pins.remove(name) != Some(&pin(parts)) {
            out.push(format!("{file}: {name}={}\n    {}", pin(parts), parts.join("\n    ")));
        }
    }
    out.extend(pins.keys().map(|name| format!("{file}: {name} has a pin and no difference")));
    out.extend(both.is_empty().then(|| format!("{file}: no item in common")));
    out
}
