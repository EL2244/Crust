//! Rows of the cost of one resharing at the common cells, from T of N to a new committee of the same size. A
//! resharing reads three rows of the table and no block, so the engine in the clear serves. The new committee then
//! signs once, outside the rows, under the stock verifiers.
#[path = "../../core/tests/common/mod.rs"]
mod common;
#[path = "../tests/common/mod.rs"]
mod resharing;

use common::clear::{self, Clear};
use graupel::dealer::{Dealt, deal_with};
use graupel::table::Table;
use graupel_reshare::{Committee, kem_public_key};
use harness::seed::Seeds;
use harness::{Meter, Setting, bench};

fn main() {
    let repeats = if bench::quick() { 1 } else { 3 };
    for (t, n) in bench::cells(&[(2, 3), (3, 5), (7, 10), (17, 25), (67, 100)]) {
        let signers: Vec<u8> = (1..=t as u8).collect();
        let mut meters = Vec::new();
        for repeat in 0..repeats {
            let seeds = Seeds::Run(repeat);
            let mut dealt = deal_with(t as u8, n as u8, &seeds.get("dealer", 0, 0), &mut |secrets, table| {
                table.extend_from_slice(&clear::part(secrets))
            });
            let table = Table::load_with(&dealt.table, Clear::load).expect("the table loads");
            let hosts: Vec<[u8; 64]> = (0..2 * n).map(|k| seeds.get("host", k, 0)).collect();
            let committee = |order, hosts: &[[u8; 64]]| Committee {
                threshold: t as u8,
                order,
                keys: hosts.iter().map(kem_public_key).collect(),
            };
            committee(0, &hosts[..n]).register(&mut dealt).expect("the keys are fit");
            let (new, mut meter) = (committee(1, &hosts[n..]), Meter::new(2 * n));
            let (shares, group) =
                resharing::run(&mut meter, &dealt, &table, &hosts, &signers, &new, seeds, 0).unwrap();
            let moved = Dealt { group, shares, table: Vec::new() };
            common::run(&mut Meter::new(n), &moved, &table, &signers, 1, seeds).unwrap();
            meters.push(meter);
        }
        bench::report("graupel", &Setting::new(t, n, t - 1), &meters);
    }
}
