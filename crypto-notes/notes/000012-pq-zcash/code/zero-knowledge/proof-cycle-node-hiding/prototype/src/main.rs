//! hiding-tests view|tables|seeds DIR, or branch|steps DIR NEW: tests of the hiding theorems on the circuits in DIR.
mod branch;
mod common;
mod seeds;
mod steps;
mod tables;
mod view;
use common::Chain;
fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a[1].as_str() {
        "view" => view::main(&mut Chain::new(&a[2], None, 3)),
        "tables" => tables::main(&Chain::new(&a[2], None, 70)),
        "seeds" => seeds::main(&Chain::new(&a[2], None, 70)),
        "steps" => steps::main(&a[2], &a[3]),
        "branch" => branch::main(&a[2], &a[3]),
        _ => panic!("no such test"),
    }
}
