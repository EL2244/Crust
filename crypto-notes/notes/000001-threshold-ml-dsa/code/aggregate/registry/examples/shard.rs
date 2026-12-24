//! The memory and the time of the commitment to a full shard of each size. The cells are 256, 1024 and 4032 keys.
//! The first digest word agrees with that of the example costs in aggregate-reference, which takes the same keys.
#[path = "support/cost.rs"]
mod cost;

use aggregate_registry::{KEY_BYTES, commitment};

/// The key of the seed that holds i.
fn key(i: usize) -> [u8; KEY_BYTES] {
    let (mut seed, mut key, mut secret) = ([0; 32], [0; KEY_BYTES], [0; 4032]);
    seed[..8].copy_from_slice(&(i as u64).to_le_bytes());
    assert!(mldsa::keygen(mldsa::Set::MlDsa65, &seed, &mut key, &mut secret));
    key
}

fn main() {
    cost::each(&["256", "1024", "4032"], "one thread", |cell| {
        let n: usize = cell.parse().unwrap();
        let (log, cap) = (n.next_power_of_two().ilog2() as usize, if n <= 256 { 4 } else { 5 });
        let keys: Vec<_> = (0..n).map(key).collect();
        let what = format!("{n} keys, 2^{log} offsets");
        let words = cost::report(&what, cost::runs(), |_| commitment(log, cap, &[0; 7], &keys).unwrap());
        println!("    first digest word {:016x}", words[1])
    })
}
