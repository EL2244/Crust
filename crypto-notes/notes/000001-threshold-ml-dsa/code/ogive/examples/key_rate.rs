//! Counts the runs of key generation that end at the key check, on each row. Each run has seeds of its own.
//! Run: cargo run --release -p ogive --example key_rate [-- RUNS]. The file key_rate.txt holds a run.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::keys::{described, run};
use harness::Meter;
use harness::seed::Seeds;
use ogive::Form;

fn main() {
    let runs: u64 = std::env::args().nth(1).map_or(20, |word| word.parse().expect("a number"));
    println!("form | row | T of N | runs | failed the key check | share");
    for row in 1..=16u8 {
        let three = row <= 12;
        let (t, n) = if three { [(3, 5), (2, 3), (3, 4)][row as usize % 3] } else { (3, 4) };
        let (form, name, team) = if three { (Form::Three, "three", 0) } else { (Form::Pairs, "pairs", 3) };
        let fails = |number| {
            let (own, description) = described(form, row, t, n, team, Seeds::Run(number));
            let made = run(&mut Meter::new(n), &own, &description, Seeds::Run(number), 0);
            made.expect("an honest run ends only at the key check").is_none()
        };
        let failed = (0..runs).filter(|number| fails(*number)).count();
        println!("{name} | {row} | {t} of {n} | {runs} | {failed} | {:.3}", failed as f64 / runs as f64);
    }
}
