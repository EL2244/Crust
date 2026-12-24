//! Makes two copies of the source of gyre and of its worked host, with the edits of the tables in rules and in variant.
//!
//! A line of a table has fields parted by tabs. "switch NAME TEXT" names a switch and says what it does when it is on.
//! "edit FILE OLD NEW" replaces a text that occurs once in the file, where \n stands for a new line, @NAME for "the
//! switch NAME is on" and #NAME# for the number to which it is set. "add FILE SOURCE" appends the file SOURCE of the
//! folder. Apart from this the copies open private items, which changes no step.
use std::path::{Path, PathBuf};
use std::{env, fs};

struct Edit {
    row: String,
    file: String,
    old: String,
    new: String,
}

fn files(folder: &Path, ending: &str) -> Vec<PathBuf> {
    println!("cargo::rerun-if-changed={}", folder.display());
    let mut out: Vec<_> = fs::read_dir(folder).unwrap().map(|entry| entry.unwrap().path()).collect();
    out.retain(|path| path.to_str().unwrap().ends_with(ending));
    out.sort();
    out
}

/// PadGroup for pad-group.
fn camel(name: &str) -> String {
    name.split('-').map(|word| word[..1].to_uppercase() + &word[1..]).collect()
}

/// The edits of a folder of tables. The switches join the list.
fn tables(folder: &Path, switches: &mut Vec<(String, String)>) -> Vec<Edit> {
    let mut edits = Vec::new();
    for path in files(folder, ".tsv") {
        for (number, line) in fs::read_to_string(&path).unwrap().lines().enumerate() {
            let names: Vec<_> =
                line.split('@').skip(1).map(|rest| rest.split([' ', ')', ';']).next().unwrap()).collect();
            let row = format!("{}, line {} ({})", path.display(), number + 1, names.join(", "));
            let plain = |text: &str| text.replace("\\n", "\n");
            match line.split('\t').collect::<Vec<_>>()[..] {
                ["switch", name, text] => switches.push((name.into(), text.into())),
                ["edit", file, old, new] => {
                    edits.push(Edit { row, file: file.into(), old: plain(old), new: plain(new) })
                }
                ["add", file, source] => {
                    let new = fs::read_to_string(folder.join(source)).unwrap();
                    edits.push(Edit { row, file: file.into(), old: String::new(), new });
                }
                _ => assert!(line.is_empty() || line.starts_with('#'), "{}: {line}", path.display()),
            }
        }
    }
    edits
}

/// Applies the edits of one file. Each old text occurs once in the source, and no two overlap.
fn edited(file: &str, source: &str, edits: &[Edit]) -> String {
    let mut places: Vec<_> = edits
        .iter()
        .filter(|edit| edit.file == file)
        .map(|edit| match edit.old.is_empty() {
            true => (source.len(), edit),
            false => {
                assert!(
                    source.matches(&edit.old).count() == 1,
                    "{}: the text is not once in {file}",
                    edit.row
                );
                (source.find(&edit.old).unwrap(), edit)
            }
        })
        .collect();
    places.sort_by_key(|place| place.0);
    let (mut out, mut at) = (String::new(), 0);
    for (from, edit) in places {
        assert!(from >= at, "{}: the edit overlaps another in {file}", edit.row);
        out += &source[at..from];
        out += &edit.new;
        at = from + edit.old.len();
    }
    out + &source[at..]
}

/// Makes types, fields, constants and functions public.
fn opened(source: &str) -> String {
    let (mut fields, mut foreign) = (false, false);
    let mut out = String::new();
    for line in
        source.replace("pub(crate) ", "pub ").replace("    #[cfg(feature = \"testing\")]\n", "").lines()
    {
        let body = line.trim_start();
        let depth = line.len() - body.len();
        let item =
            depth == 0 && ["struct ", "enum ", "const ", "type ", "fn "].iter().any(|w| body.starts_with(w));
        let method = depth == 4 && body.starts_with("fn ") && !foreign;
        let named = body
            .split_once(": ")
            .is_some_and(|x| x.0.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'));
        out += &line[..depth];
        out += if item || method || fields && depth == 4 && named { "pub " } else { "" };
        out += body;
        out += "\n";
        if depth == 0 && !body.is_empty() && !body.starts_with("//") {
            fields = body.trim_start_matches("pub ").starts_with("struct ") && body.ends_with('{');
            foreign = body.starts_with("impl") && body.contains(" for ");
        }
    }
    out
}

fn copy(here: &Path, to: &Path, root: &str, edits: &[Edit], switches: &[(String, String)]) {
    fs::create_dir_all(to).unwrap();
    let mut sources = files(&here.join("../../gyre/src"), ".rs");
    sources.extend(files(&here.join("../../gyre/examples/support"), "net.rs"));
    let names: Vec<_> = sources.iter().map(|path| path.file_name().unwrap().to_str().unwrap()).collect();
    assert!(edits.iter().all(|edit| names.contains(&&edit.file[..])), "an edit names no file of the source");
    for (path, name) in sources.iter().zip(names) {
        let mut text = opened(&edited(name, &fs::read_to_string(path).unwrap(), edits));
        text = text.replace("crate::", &format!("{root}::")).replace("gyre::", &format!("{root}::"));
        let mut longest: Vec<_> = switches.iter().map(|switch| &switch.0).collect();
        longest.sort_by_key(|name| usize::MAX - name.len());
        for name in longest {
            let switch = format!("crate::switch::Switch::{}", camel(name));
            text = text.replace(&format!("@{name}"), &format!("{switch}.on()"));
            text = text.replace(&format!("#{name}#"), &format!("{switch}.number()"));
        }
        if name == "lib.rs" {
            let kept =
                text.lines().filter(|line| line.starts_with("pub mod ") || line.starts_with("pub use "));
            let quiet = "#[allow(missing_docs, clippy::all)]\npub mod ";
            text = kept.chain(["pub mod net;"]).map(|line| line.replace("pub mod ", quiet) + "\n").collect();
        }
        fs::write(to.join(name), text).unwrap();
    }
}

fn main() {
    let (here, out) = (PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap()), env::var("OUT_DIR").unwrap());
    let mut switches = Vec::new();
    let (rules, variant) =
        (tables(&here.join("rules"), &mut switches), tables(&here.join("variant"), &mut switches));
    copy(&here, &Path::new(&out).join("gyre"), "crate", &rules, &switches);
    copy(&here, &Path::new(&out).join("variant"), "crate::variant", &variant, &switches);
    let mut list = String::from("/// A change to the copied source that a play can turn on.\n");
    list += "#[derive(Clone, Copy, PartialEq, Eq, Debug)]\npub enum Switch {\n";
    for (name, text) in &switches {
        list += &format!("    /// {text}\n    {},\n", camel(name));
    }
    list += &format!("}}\nconst SWITCHES: usize = {};\n", switches.len());
    fs::write(Path::new(&out).join("switches.rs"), list).unwrap();
}
