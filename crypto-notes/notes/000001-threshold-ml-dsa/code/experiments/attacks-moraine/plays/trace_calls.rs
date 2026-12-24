//! The calls of SHA-512 in one check of each stored two-layer aggregate on one message. A round counts its blocks up
//! to the last, and one last block for the chaining value and for each block of output that the check reads. These
//! are counted one by one, while the vector build makes up to four last blocks in a call. The name counts its own
//! blocks and the first blocks of the round calls and of the tree calls. A call of a tree runs on up to eight states.
#[path = "../../../aggregate/verify/tests/common/mod.rs"]
mod common;
use aggregate_vectors::{Text, cases, file};
use aggregate_verify::*;
use attacks_moraine::report;
use common::*;
use std::collections::BTreeSet;

#[test]
fn calls_of_one_check() {
    let (all, mut seen) = (cases("two-layer"), BTreeSet::new());
    for c in all.get("cases").list() {
        let name = c.get("aggregate").text();
        if c.get("verdict").text() != "accept"
            || !c.get("aggregate_changes").list().is_empty()
            || !seen.insert(name)
        {
            continue;
        }
        let header = file("two-layer", "header", c.get("header").text());
        let header = two_layer::open(&header, &id("two-layer", c.get("id").text())).unwrap();
        let (systems, m) = (two_layer::load_for(&header), message(&Text::of_case(c)));
        let bytes = file("two-layer", "aggregate", name);
        // The first check of a process also tests the vector forms.
        let [_, counts] = [(); 2].map(|_| {
            two_layer::verify(&systems, &header, &m, &bytes, ANY).unwrap();
            aggregate_hash::probe::take()
        });
        let [_, rounds, single, key, trees] = counts;
        let outcome = format!(
            "{rounds} rounds, {single} compressions, {key} for the name, {trees} by eights for trees"
        );
        report(&format!("system {}, aggregate {name}", bytes[0]), &outcome, "")
    }
}
