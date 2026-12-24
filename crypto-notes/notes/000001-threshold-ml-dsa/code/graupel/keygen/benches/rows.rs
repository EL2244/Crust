//! Rows of the cost of one key generation at the common cells, on the lattice engine. Parties start threads, so they
//! run one after another and each call is timed by the whole process. The key then signs once, outside the rows, under
//! the stock verifiers. All parties share one process, so a cell needs about 0.6 GB for each party and 4 GB more.
#[path = "../tests/common/mod.rs"]
mod common;
#[path = "../../core/tests/common/mod.rs"]
mod signing;

use graupel::engine::Fhe;
use graupel::table::Table;
use graupel_keygen::engine::Lattice;
use harness::seed::Seeds;
use harness::{Meter, Setting, bench};
use signing::memo::Memo;

fn main() {
    let threads = bench::threads();
    let mut cells = vec![(2, 3), (3, 5), (7, 10), (17, 25)];
    // This cell takes hours of processor time, and runs only when it is named.
    cells.extend(std::env::args().any(|a| a == "67-of-100").then_some((67, 100)));
    for (t, n) in bench::cells(&cells) {
        let (mut meter, seeds) = (Meter::new(n).with_threaded_parties(), Seeds::Run(0));
        let key = common::run::<Lattice>(&mut meter, t as u8, n, seeds).unwrap();
        let table =
            Table::load_with(&key.table, |r| Fhe::load(&mut |row| r.row(row)).map(Memo::new)).unwrap();
        let signers = Vec::from_iter((n - t + 1..=n).map(|party| party as u8));
        signing::run(&mut Meter::new(n).with_threaded_parties(), &key, &table, &signers, 1, seeds).unwrap();
        bench::report("graupel", &Setting::new(t, n, t - 1).with("threads", threads), &[meter]);
    }
}
