//! End to end through the coordinator: a pool's coins made by the engine among 8 signers, glaze's opening of the links
//! and check of their MACs, and a signature with real proofs that the stock verifiers accept.
#[allow(dead_code)]
mod common;
use harness::meter::Meter;
use harness::seed::Seeds;
use moulin_mpc::engine::{Lattice, Plain};

#[test]
fn eight_of_eight_on_the_lattice_engine() {
    let mut meter = Meter::new(8);
    common::whole::<Lattice>(&mut meter, 8, 4, Seeds::Fixed("glaze-engine/sign")).expect("signed");
}

#[test]
fn eight_of_eight_on_the_insecure_engine() {
    let mut meter = Meter::new(8);
    common::whole::<Plain>(&mut meter, 8, 4, Seeds::Fixed("glaze-engine/sign")).expect("signed");
}
