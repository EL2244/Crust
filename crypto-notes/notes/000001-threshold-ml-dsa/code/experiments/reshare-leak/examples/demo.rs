//! Prints the counts that the note quotes. The seeds are fixed, so each run prints the same.
#[path = "../tests/common/mod.rs"]
mod common;
use common::*;
use reshare_leak::attack::edge;
use reshare_leak::receive::Form;

fn main() {
    let row = |name: &str, cell: &dyn Fn(Form) -> String| {
        println!("{name:<58}{:>16}{:>16}{:>16}", cell(FORMS[0]), cell(FORMS[1]), cell(FORMS[2]));
    };
    let pair = |(a, b): (u64, u64)| format!("{a}, {b}");
    row("", &|f| format!("{f:?}"));
    row("honest runs that keep the key, of 1,000", &|f| honest_runs(f, 1000).to_string());
    row("attack: passed, parity right, of 20,000", &|f| pair(attack(f, Some(edge(f)), 20_000)));
    row("control, honest sum: passed, parity right, of 20,000", &|f| pair(attack(f, None, 20_000)));
    row("parities right, wrong in 2,000 approvals of 64 runs", &|f| pair(approvals(f, edge(f), 2000)));
    row("weak test: refused, honest, other point, of 1,200", &|f| format!("{:?}", weak_test(f)));
    row("strong test: not affine, secret refusal, of 3,000", &|f| pair(strong_test(f)));
    row("two worlds, edges: pairs parted of 32, words", &|f| pair(two_worlds(f, Script::Edges)));
    row("two worlds, honest sum plus multiples of q: pairs of 32, words", &|f| {
        pair(two_worlds(f, Script::Multiples))
    });
}
