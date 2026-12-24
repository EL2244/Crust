//! Seventeen of twenty-five parties make a key of FIPS 204's distribution with no dealer, prepare a batch of four
//! attempts, and sign a message with each attempt that passes; three public verifiers of FIPS 204 accept each signature
//! under the one public key.
#[path = "../tests/common/mod.rs"]
mod common;

use harness::seed::Seeds;
use harness::{Meter, Phase};
use moulin_unaided::engine::Lattice;

fn main() {
    let (t, n) = match std::env::args().nth(1).as_deref() {
        Some("small") => (2, 3),
        _ => (17, 25),
    };
    let mut meter = Meter::new(n);
    let outcome =
        common::run::<Lattice>(&mut meter, t, n, 0, 1, 4, Seeds::Fresh).expect("the run ends in a signature");
    let sent = |phase| meter.of(phase).sent.iter().copied().max().unwrap_or(0) as f64 / 1e6;
    println!(
        "{t} of {n} parties signed {} message(s) in {} batch(es); stock verifiers accept. Busiest party sent {:.2} MB in key generation, {:.2} MB in preprocessing and {:.3} MB online.",
        outcome.signatures.len(),
        outcome.batches,
        sent(Phase::Keygen),
        sent(Phase::Offline),
        sent(Phase::Online)
    );
}
