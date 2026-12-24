//! Bytes and rounds of one pool at 8 of 8 by its size, on the lattice engine, with Glaze's links and their check.
//! It serves the cost model in proofs/glaze-variants.md and the control of the count in proofs/glaze-small-pool.md.
//! The key is dealt and seeds are fixed. A line holds one session that reached its end, and names how many started.
//! The five sizes take about 35 core-minutes and 2 GB, and runs/pool_sizes.txt holds their report.
//!
//!     cargo run --release -p glaze-engine --example pool_sizes [-- BLOCKS...]
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use glaze::session::Signer;
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use moulin_mpc::layout::SLOTS;

const T: usize = 8;

fn main() {
    let seeds = Seeds::Run(0);
    let (group, keys) = common::deal(T, seeds).expect("a key");
    let mut signers: Vec<Signer> = keys.into_iter().map(|k| Signer::new(group.clone(), k)).collect();
    let set: Vec<usize> = (0..T).collect();
    let named: Vec<usize> = std::env::args().skip(1).map(|x| x.parse().expect("a count of blocks")).collect();
    // The least pool, three partly filled ones, and one full layout.
    let sizes = if named.is_empty() { vec![1, 2, 113, 834, SLOTS / group.per_block()] } else { named };
    println!("{T} of {T}, chain {}, {} attempts a block", group.row().chain, group.per_block());
    println!("blocks attempts rounds sessions sent-most sent-mean received-most received-mean");
    let mut number = 0;
    for blocks in sizes {
        // An honest session ends early by chance.
        let session = |started: usize| {
            let mut meter = Meter::new(T).with_long_steps();
            number += 1;
            let made = common::prepare(&mut meter, &group, &mut signers, &set, blocks, seeds, number);
            made.ok().map(|_| (started, meter.of(Phase::Offline).clone()))
        };
        let (started, tally) = (1..=3).find_map(session).expect("a pool");
        let both =
            |x: &[u64]| format!("{} {}", x.iter().max().unwrap_or(&0), x.iter().sum::<u64>() / T as u64);
        let (attempts, rounds) = (blocks * group.per_block(), tally.rounds);
        println!("{blocks} {attempts} {rounds} {started} {} {}", both(&tally.sent), both(&tally.received));
    }
}
