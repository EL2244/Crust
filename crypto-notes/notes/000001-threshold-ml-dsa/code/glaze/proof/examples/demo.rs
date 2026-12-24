//! Commits to a block, makes one attempt's leaf, proves the relation for it, and checks the proof.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::World;
use glaze_proof::{Params, leaf_digest, prove, verify};

fn main() {
    let p = Params::level192();
    let seed = || u64::from_le_bytes(harness::seed::fresh::<8>());
    let world = World::apart(p, ct::open(seed()), seed());
    let st = world.statement();
    let salt = [0u8; 24];
    let digest = leaf_digest(&p, &world.context, st.attempt, &world.opened, &salt);
    let proof =
        prove(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed).expect("an honest proof");
    assert_eq!(verify(&p, &st, &proof), Ok(()));
    println!(
        "A proof of {} bytes for an attempt whose leaf digest begins {:02x}{:02x} was checked.",
        proof.len(),
        digest[0],
        digest[1]
    );
}
