//! The cells that the page compares.
use crate::{cell::*, system::*, wallet::*};
use base::Z;
use std::sync::{Arc, OnceLock};
use Schemes::*;

pub const NAMES: [&str; 15] = [
    "one", "both", "two", "four", "sixteen", "child", "all", "one-fast", "both-fast", "two-fast", "four-fast", "child-fast", "all-fast", "one-shared", "four-shared",
];
/// The registries of the certificate, for one scheme and for two.
pub fn smalls() -> &'static [Arc<Small>; 2] {
    static S: OnceLock<[Arc<Small>; 2]> = OnceLock::new();
    S.get_or_init(|| [(One(0), ""), (Both, "2")].map(|(s, x)| Arc::new(Small::new(s, &shape(&format!("approval{x}")), &shape(&format!("wrap{x}"))))))
}
/// In the cells sixteen, one-shared and four-shared, the signature checks share one matrix, which takes one more row.
/// The shape of sixteen counts it already.
pub fn cell(name: &str) -> Cell {
    let mut sh = shape(name.trim_end_matches("-shared"));
    sh.rows += name.ends_with("shared") as usize;
    match name.trim_end_matches("-fast") {
        "one" => Cell::single(&sh, One(0), 1, None, Z),
        "one-shared" => Cell::single(&sh, One(0), 1, Some(158), Z),
        "both" => Cell::single(&sh, Both, 1, None, Z),
        "two" => Cell::two_schemes(&sh, Z),
        "four" => Cell::single(&sh, One(0), 2, None, Z),
        "four-shared" => Cell::single(&sh, One(0), 2, Some(160), Z),
        "sixteen" => Cell::single(&sh, One(0), 8, Some(192), Z),
        "child" => Cell::with_child(&sh, smalls()[0].clone(), Z),
        _ => Cell::with_child(&sh, smalls()[1].clone(), Z),
    }
}
/// A payment for the cheapest and for the costliest member: (member, witness).
pub fn payments(f: &Cell) -> Vec<(usize, Wit)> {
    let mut o = vec![];
    for (k, m) in f.members.iter().enumerate() {
        match (m, &f.small) {
            (Member::Inline([a, b], n), _) if a == b => o.push((k, inline_cell(1, &Account::new(1, (*a == One(1)) as usize, false, 2, 3), *n))),
            (Member::Child, Some(s)) if k + 1 == f.members.len() => o.push((k, child_cell(1, &Account::new(2, 0, true, 15, 15), s).unwrap())),
            _ => {}
        }
    }
    o
}
