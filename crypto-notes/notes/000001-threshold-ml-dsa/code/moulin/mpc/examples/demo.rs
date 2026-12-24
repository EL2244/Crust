//! Three parties multiply two shared random values on the lattice engine, and the final check refuses a false one.
#[path = "../tests/common/mod.rs"]
mod common;

use harness::seed::Seeds;
use harness::{Meter, Phase};
use moulin_mpc::engine::Lattice;

fn main() {
    let mut meter = Meter::new(3);
    let values = common::run::<Lattice>(&mut meter, 3, Seeds::Fixed("demo")).expect("the honest run passes");
    let [x, y, z] = [0, 1, 2].map(|i| values[i].value());
    let tally = meter.of(Phase::Offline);
    println!("{x} times {y} is {z} mod P, in {} rounds and {} bytes a party.", tally.rounds, tally.sent[0]);
    let mut meter = Meter::new(3);
    meter.tamper(|hop, mut message| {
        if hop.step == 4 && hop.from_party && hop.party == 1 {
            message[0] ^= 1;
        }
        Some(message)
    });
    let refusal = common::run::<Lattice>(&mut meter, 3, Seeds::Fixed("demo")).expect_err("the check refuses");
    println!("With one share of x changed, the session ends: {refusal}.");
}
