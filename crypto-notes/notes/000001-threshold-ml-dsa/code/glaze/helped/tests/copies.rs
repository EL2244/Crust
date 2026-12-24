//! The online source follows seven files of pingo. tests/copies.txt holds a digest of the code of each file.
//! For each function, type and constant that this crate has under the same file and name, it holds the count and the
//! digest of the lines that the copy lacks, and it names the others. A change of code there fails the test, which
//! prints the new rows with the lacking lines. They take the place of the old rows once the change is carried over or
//! found to have no place here. A run of mutants skips this test, which sees changes by their text.
use std::collections::BTreeMap;

/// Names that differ throughout.
const NAMES: [(&str, &str); 5] = [
    ("pub(crate) ", ""),
    ("pingo::", "crate::"),
    ("key.set[key.place]", "key.party()"),
    ("key.order[", "key.set["),
    ("own::", "names::"),
];

/// The lines of code of each function, type and constant, under the name of its impl block and its own.
fn items(text: &str) -> BTreeMap<String, Vec<String>> {
    let (mut out, mut block, mut open) = (BTreeMap::<_, Vec<_>>::new(), "", None::<(String, usize)>);
    for raw in text.split("#[cfg(test)]\nmod ").next().unwrap().lines() {
        let (line, indent) = (raw.trim(), raw.len() - raw.trim_start().len());
        if line.is_empty() || line.starts_with("//") {
            continue;
        }
        let line = NAMES.iter().fold(line.to_string(), |l, (old, new)| l.replace(old, new));
        if open.is_none() {
            let bare = line.trim_start_matches("pub ");
            let kind = ["const fn ", "fn ", "struct ", "enum ", "const ", "type "]
                .iter()
                .find(|k| bare.starts_with(*k));
            if let Some(kind) = kind {
                let name =
                    bare[kind.len()..].split(|c: char| !c.is_alphanumeric() && c != '_').next().unwrap();
                open = Some((format!("{block}{name}"), indent));
            } else if indent == 0 {
                block = raw.strip_prefix("impl ").map_or("", |x| x.trim_end_matches('{'));
            }
        }
        if let Some((name, at)) = &open {
            let last = indent == *at && (line.ends_with('}') || line.ends_with(';'));
            out.entry(name.clone()).or_default().push(line);
            open = open.take_if(|_| !last);
        }
    }
    out
}

/// The lines of a that a longest common subsequence with b leaves out.
fn lacking<'a>(a: &'a [String], b: &[String]) -> Vec<&'a str> {
    let mut most = vec![vec![0; b.len() + 1]; a.len() + 1];
    for i in (0..a.len()).rev() {
        for j in (0..b.len()).rev() {
            most[i][j] =
                if a[i] == b[j] { most[i + 1][j + 1] + 1 } else { most[i + 1][j].max(most[i][j + 1]) };
        }
    }
    let (mut out, mut j) = (Vec::new(), 0);
    for i in 0..a.len() {
        while j < b.len() && a[i] != b[j] && most[i][j + 1] > most[i + 1][j] {
            j += 1;
        }
        if j < b.len() && a[i] == b[j] { j += 1 } else { out.push(&a[i][..]) }
    }
    out
}

fn digest(lines: &[&str]) -> String {
    harness::hex(&pingo::hash::bytes::<4>("pingo/copies", &[lines.join("\n").as_bytes()]))
}

/// The row of the file, and one for each item of the base that the copy does not hold whole, with the lines it lacks.
fn rows(file: &str, base: &str, copy: &str) -> Vec<(String, String)> {
    let code: Vec<_> =
        base.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with("//")).collect();
    let mut out = vec![(format!("{file}\tall code\t{}\t{}", code.len(), digest(&code)), String::new())];
    let (base, copy) = (items(base), items(copy));
    for (name, lines) in &base {
        let Some(other) = copy.get(name) else {
            out.push((format!("{file}\t{name}"), String::new()));
            continue;
        };
        let lack = lacking(lines, other);
        if !lack.is_empty() {
            let row = format!("{file}\t{name}\t{} of {}\t{}", lack.len(), lines.len(), digest(&lack));
            out.push((row, lack.join("\n")));
        }
    }
    out
}

macro_rules! held {
    ($($file:literal),*) => {
        [$(rows($file, include_str!(concat!("../../shared/src/", $file)), include_str!(concat!("../src/", $file)))),*]
    };
}

#[test]
fn copies_are_in_step() {
    let found =
        held!("coordinator.rs", "key.rs", "keygen.rs", "lib.rs", "names.rs", "nonce.rs", "session.rs");
    let (found, listed): (_, Vec<_>) = (found.concat(), include_str!("copies.txt").lines().collect());
    found.iter().filter(|x| !listed.contains(&&x.0[..])).for_each(|x| println!("{}\n{}", x.0, x.1));
    listed.iter().filter(|&l| found.iter().all(|x| x.0 != *l)).for_each(|l| println!("old row: {l}"));
    assert!(found.iter().map(|x| &x.0[..]).eq(listed), "the rows above differ from tests/copies.txt");
}
