//! Key generation, then signing, at 3 of 5: the five holders make a key that none of them knows, help prepare
//! attempts, and any three sign. cargo run --release -p gyre-helped --example demo
#[path = "../tests/support/run.rs"]
mod run;

use harness::seed::Seeds;
use harness::{Meter, Phase};

fn main() {
    let cell = run::Cell::a(3, 5, 1, 8);
    let mut meter = Meter::new(cell.n);
    let out = run::run(&mut meter, &cell, 3, Seeds::Fresh).expect("an honest run signs");
    for (message, sig) in &out.signed {
        harness::stock::assert_verifies(&out.pk, b"", message, sig);
    }
    let online = meter.of(Phase::Online);
    println!(
        "Three of five holders signed {} messages under one ML-DSA-65 key ({} attempts in {} batches, {} online rounds); stock verifiers accept every signature.",
        out.signed.len(),
        out.attempts,
        out.batches,
        online.rounds
    );
}
