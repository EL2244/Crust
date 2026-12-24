//! Two of three parties make a key with no dealer, prepare one block of 238 attempts and sign a message with each
//! attempt that passes. Three public verifiers of FIPS 204 accept each signature. Two numbers T and N name another cell.
#[path = "../tests/common/mod.rs"]
mod common;

use harness::seed::Seeds;
use harness::{Meter, Phase};
use moulin_block::Eighteen;
use moulin_unaided::engine::{Lattice, long};

fn main() {
    let numbers = Vec::from_iter(std::env::args().skip(1).filter_map(|word| word.parse().ok()));
    let (t, n) = if let [t, n] = numbers[..] { (t, n) } else { (2, 3) };
    let mut meter = Meter::new(n);
    let outcome = common::run::<Lattice, long::Lattice, Eighteen>(&mut meter, (t, n), 1, Seeds::Fresh)
        .expect("the run ends in signatures");
    let sent = |phase| meter.of(phase).sent.iter().copied().max().unwrap_or(0) as f64 / 1e6;
    let cpu = |phase| meter.of(phase).cpu.iter().copied().fold(0.0, f64::max);
    println!(
        "{t} of {n} parties made {} signatures in {} attempts; stock verifiers accept. The busiest party sent {:.2} MB for the block and {:.2} MB online, and spent {:.1} s and {:.1} s.",
        outcome.signatures.len(),
        outcome.attempts,
        sent(Phase::Offline),
        sent(Phase::Online),
        cpu(Phase::Offline),
        cpu(Phase::Online)
    );
}
