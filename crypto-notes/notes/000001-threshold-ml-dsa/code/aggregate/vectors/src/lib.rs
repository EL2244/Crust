//! The shared vectors of the two-layer aggregates, and readers for them. The README gives the forms of the files.
#![forbid(unsafe_code)]
mod json;

use harness::stock::{Set, Signer};
pub use json::Json;
use std::collections::BTreeMap;
use std::path::PathBuf;

/// The folders, one for each form.
pub const FORMS: [&str; 5] = ["two-layer", "ring", "tree", "level3", "any-keys"];
/// The forms of a message, by their number in a file.
pub const MESSAGE_FORMS: [&str; 4] = ["pure", "sha512", "sha3-512", "shake256"];

/// The folder that holds the forms' folders.
pub fn folder() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("data")
}

/// The file KIND-NAME.dat of a form.
pub fn file(form: &str, kind: &str, name: &str) -> Vec<u8> {
    let path = folder().join(form).join(format!("{kind}-{name}.dat"));
    std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// The cases of a form.
pub fn cases(form: &str) -> Json {
    let path = folder().join(form).join("cases.json");
    Json::parse(&std::fs::read_to_string(path).expect("the cases"))
}

/// The file of this kind that a case names, after the case's changes.
pub fn changed(form: &str, kind: &str, case: &Json) -> Vec<u8> {
    let mut bytes = file(form, kind, case.get(kind).text());
    for change in case.get(&format!("{kind}_changes")).list() {
        let x = change.list();
        match x[0].text() {
            "xor" => bytes[x[1].index()] ^= x[2].index() as u8,
            "cut" => bytes.truncate(x[1].index()),
            "pad" => bytes.resize(x[1].index(), 0),
            other => panic!("no change is named {other}"),
        }
    }
    bytes
}

/// A message: its form, its context, and its body or digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Text {
    /// One of MESSAGE_FORMS.
    pub form: String,
    /// The context.
    pub ctx: Vec<u8>,
    /// The body, or the digest of a pre-hashed message.
    pub body: Vec<u8>,
}

impl Text {
    /// The message in three values: form, context, body.
    pub fn of(x: &[Json]) -> Text {
        Text { form: x[0].text().into(), ctx: x[1].bytes(), body: x[2].bytes() }
    }
    /// The message of a case.
    pub fn of_case(case: &Json) -> Text {
        match case.get("message").list() {
            [] => Text { form: "pure".into(), ctx: case.get("ctx").bytes(), body: case.get("msg").bytes() },
            x => Text::of(x),
        }
    }
    /// The string that FIPS 204 hashes after tr.
    pub fn formatted(&self) -> Vec<u8> {
        let last = match &self.form[..] {
            "pure" => return [&[0, self.ctx.len() as u8][..], &self.ctx, &self.body].concat(),
            "sha512" => 3,
            "sha3-512" => 10,
            _ => 12,
        };
        let oid = [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, last];
        [&[1, self.ctx.len() as u8][..], &self.ctx, &oid, &self.body].concat()
    }
}

fn number(bytes: &[u8]) -> usize {
    bytes.iter().rev().fold(0, |n, &b| n << 8 | usize::from(b))
}

/// The pairs of a pair list, after its changes, by rising index.
pub fn pairs(form: &str, list: &Json) -> Vec<(u32, Text)> {
    let (bytes, mut pairs) = (file(form, "list", list.get("list").text()), BTreeMap::new());
    let mut rest = &bytes[..];
    while let Some((head, after)) = rest.split_first_chunk::<6>() {
        let (ctx, after) = after.split_at(head[5].into());
        let (body, after) = after[1..].split_at(after[0].into());
        let form = MESSAGE_FORMS[usize::from(head[4])].into();
        pairs.insert(number(&head[..4]) as u32, Text { form, ctx: ctx.into(), body: body.into() });
        rest = after
    }
    for change in list.get("changes").list() {
        let x = change.list();
        if x[0].text() == "drop" {
            pairs.remove(&(x[1].index() as u32))
        } else {
            pairs.insert(x[1].index() as u32, Text::of(&x[2..]))
        };
    }
    pairs.into_iter().collect()
}

/// Signer i under a seed of keys: its seed is u64(seed), u64(i) and 16 zero bytes.
pub fn signer(seed: u64, i: usize) -> Signer {
    let mut xi = [0; 32];
    xi[..8].copy_from_slice(&seed.to_le_bytes());
    xi[8..16].copy_from_slice(&(i as u64).to_le_bytes());
    Signer::from_seed(Set::MlDsa65, &xi)
}

/// The entries (key, message) of a list for unregistered keys, after its changes.
pub fn entries(seed: u64, list: &Json) -> Vec<(Vec<u8>, Text)> {
    let (bytes, mut all) = (file("any-keys", "list", list.get("list").text()), Vec::new());
    let entry = |i: usize, mut text: Text, zeros: usize| {
        text.body.resize(text.body.len() + zeros, 0);
        (signer(seed, i).public_key(), text)
    };
    let mut rest = &bytes[..];
    while let Some((head, after)) = rest.split_first_chunk::<6>() {
        let (ctx, after) = after.split_at(head[5].into());
        let (body, after) = after[2..].split_at(number(&after[..2]));
        let form = MESSAGE_FORMS[usize::from(head[4])].into();
        let text = Text { form, ctx: ctx.into(), body: body.into() };
        all.push(entry(number(&head[..4]), text, number(&after[..4])));
        rest = &after[4..]
    }
    for change in list.get("changes").list() {
        let x = change.list();
        let given = |i: usize| entry(x[i].index(), Text::of(&x[i + 1..]), x[i + 4].index());
        match x[0].text() {
            "drop" => drop(all.remove(x[1].index())),
            "put" => all[x[1].index()] = given(2),
            "add" => all.push(given(1)),
            "keep" => all.truncate(x[1].index()),
            "turn" => all.reverse(),
            "key" if x[2].text() == "xor" => all[x[1].index()].0[x[3].index()] ^= x[4].index() as u8,
            "key" => all[x[1].index()].0.resize(x[3].index(), 0),
            other => panic!("no change is named {other}"),
        }
    }
    all
}

/// The keys of a case of registration: seeded keys, then copies, and keys that end in given bytes.
pub fn listed_keys(seed: u64, case: &Json) -> Vec<Vec<u8>> {
    let seeded: Vec<_> = (0..case.get("n").index()).map(|i| signer(seed, i).public_key()).collect();
    listed_from(&seeded, case)
}

/// The same from seeded keys that the caller holds, at least as many as the case lists.
pub fn listed_from(seeded: &[Vec<u8>], case: &Json) -> Vec<Vec<u8>> {
    let mut keys = seeded[..case.get("n").index()].to_vec();
    for change in case.get("keys").list() {
        let x = change.list();
        keys[x[0].index()] = match x[1].text() {
            "copy" => keys[x[2].index()].clone(),
            _ => (0..1944).map(|i| i as u8).chain(x[2].bytes()).collect(),
        }
    }
    keys
}
