//! Copies the deposit and the four rounds of moulin/helped for tests/builds, with some calls passed through the module
//! odd there, so that a party can run another build. The copy also shows the context of its pads and its picks.
use std::path::Path;
use std::{env, fs};

/// The file, a text that occurs once in it, and its replacement.
const CALLS: [[&str; 3]; 8] = [
    ["deposit.rs", "&image(&batch.key,", "&crate::odd::image(batch.ch.me, &batch.key,"],
    [
        "short.rs",
        "if spent.ch.is_party() {",
        "let image = |a, x| odd::image(spent.ch.me, a, x); if spent.ch.is_party() {",
    ],
    [
        "short.rs",
        "self.pick(ready, &landed.values(0, 0))",
        "self.pick(ready, &odd::w(self.ch.me, landed.values(0, 0)))",
    ],
    ["short.rs", "challenge(&ready.batch, &self.mu,", "odd::pick(self.ch.me, i, &ready.batch, &self.mu,"],
    [
        "short.rs",
        "(v, opened) = (landed.values(0, 0),",
        "(v, opened) = (odd::v(self.ch.me, landed.values(0, 0)),",
    ],
    ["short.rs", "self.third(ready, &v,", "self.third(ready, &odd::inside(self.ch.me, v),"],
    ["short.rs", "response(&ready.batch, &live.pick,", "odd::response(self.ch.me, &ready.batch, &live.pick,"],
    ["short.rs", "impl Short {", VIEWS],
];
const VIEWS: &str = "use crate::odd;
impl Short {
    pub(crate) fn context(&self) -> Digest { self.context }
    pub(crate) fn picked(&self) -> Vec<Pick> { self.live.iter().map(|live| live.pick.clone()).collect() }
";

fn main() {
    for file in ["deposit.rs", "short.rs"] {
        let path = format!("../../moulin/helped/src/{file}");
        println!("cargo::rerun-if-changed={path}");
        let source = fs::read_to_string(&path).unwrap();
        let lines = source.lines().filter(|line| !line.starts_with("//!"));
        let mut copy = String::from_iter(lines.flat_map(|line| [line, "\n"]));
        for [_, old, new] in CALLS.iter().filter(|call| call[0] == file) {
            assert!(copy.matches(old).count() == 1, "the text is not once in {path}: {old}");
            copy = copy.replace(old, new);
        }
        fs::write(Path::new(&env::var("OUT_DIR").unwrap()).join(file), copy).unwrap();
    }
}
