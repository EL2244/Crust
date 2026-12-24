//! The memory and the time of Register on the module digest, for one full shard of each size, on one thread. The
//! cells are 256, 1024 and 4032 keys. The identifier agrees with that of the example costs in aggregate-reference,
//! which takes the same keys.
#[path = "../../registry/examples/support/cost.rs"]
mod cost;

use aggregate_verify::two_layer::register;
use aggregate_verify::{PublicKey, Salt, Serial, VECTOR_BUILD};
use std::num::NonZeroU64;

/// The key of the seed that holds i.
fn key(i: usize) -> PublicKey {
    let (mut seed, mut key, mut secret) = ([0; 32], [0; 1952], [0; 4032]);
    seed[..8].copy_from_slice(&(i as u64).to_le_bytes());
    assert!(mldsa::keygen(mldsa::Set::MlDsa65, &seed, &mut key, &mut secret));
    PublicKey::new(&key)
}

fn main() {
    cost::each(&["256", "1024", "4032"], &format!("feature vector {VECTOR_BUILD}, one thread"), |cell| {
        let list: Vec<_> = (0..cell.parse().unwrap()).map(|i| (key(i), NonZeroU64::MIN)).collect();
        let call = |_| register(&list, Salt::Drawn([0; 56]), &Serial).unwrap();
        let listed = cost::report(&format!("Register, {cell} keys"), cost::runs(), call);
        println!("    identifier {}", harness::hex(&listed.header().id().to_bytes()[..8]))
    })
}
