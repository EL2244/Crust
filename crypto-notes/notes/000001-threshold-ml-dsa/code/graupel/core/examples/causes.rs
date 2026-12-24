//! Replays the benchmark's runs at 2 of 3 and sorts each attempt by how it ended; then signs many times on the engine
//! in the clear with the same keys, to tell a rate that depends on the key from chance.
//!
//! Usage: cargo run --release -p graupel --example causes -- [SIGNATURES_IN_THE_CLEAR]
#[path = "../tests/common/mod.rs"]
mod common;

use common::clear::{self, Clear};
use common::memo::Memo;
use common::{OUTCOMES, run};
use graupel::dealer::{deal, deal_with};
use graupel::engine::Fhe;
use graupel::table::Table;
use harness::Meter;
use harness::seed::Seeds;

fn take() -> [u64; 4] {
    std::mem::take(&mut *OUTCOMES.lock().unwrap())
}

fn main() {
    let many: u64 = std::env::args().nth(1).map_or(1_000, |x| x.parse().unwrap());
    let signers = [1u8, 2];
    for repeat in 0..2u64 {
        let seeds = Seeds::Run(repeat);
        let dealt = deal(2, 3, &seeds.get("dealer", 0, 0));
        let table =
            Table::load_with(&dealt.table, |r| Fhe::load(&mut |row| r.row(row)).map(Memo::new)).unwrap();
        let mut meter = Meter::new(3).with_threaded_parties();
        run(&mut meter, &dealt, &table, &signers, 24, seeds).unwrap();
        println!(
            "key {repeat}, homomorphic engine, the bench's run: [signed, no pick, lock shut, out of bounds] = {:?}",
            take()
        );
        let dealt =
            deal_with(2, 3, &seeds.get("dealer", 0, 0), &mut |s, t| t.extend_from_slice(&clear::part(s)));
        let table = Table::load_with(&dealt.table, Clear::load).unwrap();
        let mut meter = Meter::new(3);
        run(&mut meter, &dealt, &table, &signers, many, Seeds::Run(1_000 + repeat)).unwrap();
        let counts = take();
        let all: u64 = counts.iter().sum();
        println!(
            "key {repeat}, engine in the clear, {all} attempts: {counts:?}, rate {:.4}",
            counts[0] as f64 / all as f64
        );
    }
}
