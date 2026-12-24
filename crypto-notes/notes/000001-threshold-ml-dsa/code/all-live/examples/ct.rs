//! One key and one signature on each of four rows, for the check on branches and addresses that depend on secrets.
//! These are 1, 4, 6 and 8 of the table in section 3 of the specification. CT_ROWS names others, split by spaces.
#[allow(dead_code)]
#[path = "demo.rs"]
mod demo;

use all_live::Pieces::{self, Narrow, Stock};
use harness::Meter;
use harness::seed::Seeds;

const ROWS: [(Pieces, usize, usize); 9] = [
    (Narrow, 5, 9),
    (Narrow, 7, 10),
    (Narrow, 11, 15),
    (Narrow, 13, 19),
    (Narrow, 17, 25),
    (Stock, 3, 5),
    (Stock, 4, 7),
    (Stock, 5, 9),
    (Stock, 7, 10),
];

fn main() {
    let named = std::env::var("CT_ROWS").unwrap_or_default();
    for place in if named.trim().is_empty() { "1 4 6 8" } else { &named }.split_whitespace() {
        let (kind, t, n) = ROWS[place.parse::<usize>().expect("a row") - 1];
        demo::run(&mut Meter::new(n), kind, t, n, 1, Seeds::Fixed("ct")).unwrap();
    }
}
