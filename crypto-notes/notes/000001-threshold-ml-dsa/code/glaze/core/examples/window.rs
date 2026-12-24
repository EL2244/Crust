//! The share of called attempts whose signature meets the format, in whole sessions of 18 signers at 17 of 25 on
//! ML-DSA-65: the keys of the benchmark, real nonces and proofs, and a check by the stock verifiers. The coins are dealt
//! and moved into the window, so the first attempt of each block is called and no joint test selects it. Blocks hold
//! two attempts in place of 372.
//! cargo run --release -p glaze --example window -- [KEYS [BLOCKS]]   (one key and four blocks by default; dealing a key
//! takes about half an hour of one core)
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Fail, Plan, Prepared};
use glaze::params::{self, Format, Row};
use glaze::session::{Group, Signer};
use harness::seed::Seeds;
use harness::{Meter, bench};
use std::sync::Arc;

fn in_window(
    meter: &mut Meter,
    g: &Arc<Group>,
    signers: &mut [Signer],
    set: &[usize],
    blocks: usize,
    seeds: Seeds,
    pool: u64,
) -> Result<Prepared, Fail> {
    common::prepare_changed(meter, g, signers, set, blocks, seeds, pool, &common::into_window)
}

fn main() {
    let numbers: Vec<usize> = std::env::args().skip(1).map(|a| a.parse().expect("a number")).collect();
    let (keys, blocks) = (*numbers.first().unwrap_or(&1), *numbers.get(1).unwrap_or(&4));
    let row = params::find(Format::MlDsa65, 17, 25, 18, params::WIDTHS_65, 11).expect("a row");
    let (row, set): (Row, Vec<usize>) = (Row { per_block: 2, ..row }, (0..18).collect());
    let (mut signed, mut called) = (0, 0);
    for key in 0..keys as u8 {
        let deal =
            |s| Some((90 + 4 * key + s, common::big_key(row, 90 + 4 * key + s, bench::threads()).ok()?));
        let (seed, (group, held)) = (0..4).find_map(deal).expect("a key passes its check");
        let mut signers: Vec<Signer> = held.into_iter().map(|k| Signer::new(group.clone(), k)).collect();
        let (mut meter, plan) =
            (Meter::new(18).with_long_steps(), (in_window as common::Maker, Plan::Whole(blocks, 1)));
        let counts = common::sign_all(&mut meter, &group, &mut signers, &set, plan, Seeds::Run(key as u64));
        println!("key of seed {seed}: {} signatures of {} calls", counts.signed, counts.passes);
        (signed, called) = (signed + counts.signed, called + counts.passes);
    }
    let share = signed as f64 / called as f64;
    let error = (share * (1.0 - share) / called as f64).sqrt();
    println!("all keys: {signed} of {called}, {share:.3} +- {error:.3}");
}
