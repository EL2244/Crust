//! Three parties make an ML-DSA-65 key with no trusted party, each with a signature on its reply of round 1. They
//! prepare batches of attempts and sign three messages, one attempt at a time and then four attempts in parallel.
//! Each signature verifies under the stock verifiers. A stock key can enter instead by a dealer's split
//! (World::import).
#[path = "../tests/common/mod.rs"]
mod common;

use common::World;
use harness::seed::Seeds;
use harness::{Meter, Phase};
use nunatak::Roles;

fn main() {
    let mut meter = Meter::new(3);
    let mut world = World::generate_signed(&mut meter, Seeds::Fresh).expect("a key");
    println!("key generation: {} rounds", meter.of(Phase::Keygen).rounds);
    let roles = Roles::new(2, 0, 1).expect("roles");
    for (i, width) in [1, 1, 4].into_iter().enumerate() {
        let message = format!("message {i}");
        let signature =
            world.sign(&mut meter, roles, b"", message.as_bytes(), width, 16).expect("a signature");
        harness::stock::assert_verifies(&world.pk, b"", message.as_bytes(), &signature);
        println!(
            "signed {message:?} {width} at once: {} bytes, accepted by ml-dsa, fips204 and aws-lc-rs",
            signature.len()
        );
    }
    let (before, after) = (meter.of(Phase::Offline).rounds, meter.of(Phase::Online).rounds);
    println!(
        "batches: {}; rounds: {before} before a message and {after} after it, with batches that a signature waited for",
        world.counter
    );
}
