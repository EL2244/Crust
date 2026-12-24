//! One run for the check of secrets (code/ct.sh): two signers make the coins of two attempts on the lattice engine,
//! and check their MACs in glaze's rounds of the pool. The harness marks each seed secret, so the pair keys and each
//! session's fresh bytes are secret, and it opens each message that a signer sends. Glaze's own run covers signing.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use moulin_mpc::engine::Lattice;

fn main() {
    let (seeds, mut meter) = (Seeds::Fixed("glaze-engine/ct"), Meter::new(2));
    let (group, keys) = common::cut(2, 13, 2, seeds).expect("a key");
    meter.begin(Phase::Offline);
    common::pool::<Lattice>(&mut meter, &group, keys, 1, seeds, &|_| {}).expect("a pool");
    println!("a pool of two attempts passed the final check and the check of its MACs");
}
