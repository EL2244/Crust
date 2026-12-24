//! Three parties make a key of 2 of 3 with no dealer, and two of them sign on the homomorphic engine. Stock
//! verifiers accept the signatures.
#[path = "../tests/common/mod.rs"]
mod common;
#[path = "../../core/tests/common/mod.rs"]
mod signing;

use common::Ended;
use graupel::engine::Fhe;
use graupel::table::Table;
use graupel_keygen::engine::Lattice;
use harness::seed::Seeds;
use harness::{Meter, Phase};
use signing::memo::Memo;

fn main() {
    // An honest run can end by chance, as on the key bit, and a new committee then starts again.
    let attempt = |_| {
        let mut meter = Meter::new(3).with_threaded_parties();
        match common::run::<Lattice>(&mut meter, 2, 3, Seeds::Fresh) {
            Ok(key) => Some((meter, key)),
            Err(Ended::Parties(_, causes)) if causes.iter().flatten().all(|cause| cause.by_chance()) => None,
            Err(ended) => panic!("{ended:?}"),
        }
    };
    let (meter, key) = (0..16).find_map(attempt).expect("a key in 16 runs");
    let tally = meter.of(Phase::Keygen);
    println!("a key in {} rounds; bytes sent by each party: {:?}", tally.rounds, tally.sent);
    let table = Table::load_with(&key.table, |r| Fhe::load(&mut |row| r.row(row)).map(Memo::new)).unwrap();
    signing::run(&mut Meter::new(3).with_threaded_parties(), &key, &table, &[1, 3], 1, Seeds::Fresh).unwrap();
    println!("ml-dsa, fips204 and aws-lc-rs accept the signatures");
}
