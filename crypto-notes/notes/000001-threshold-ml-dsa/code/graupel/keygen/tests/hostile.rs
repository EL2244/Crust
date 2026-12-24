//! One altered message on the plain engine causes no panic. The first test stops after round 22, with no key.
//! The second ends or leaves a key that signs. The trial block reads no message of its own and is left out.
mod common;
#[path = "../../core/tests/common/mod.rs"]
mod signing;

use common::run_part;
use graupel::engine::Fhe;
use graupel::table::Table;
use graupel_keygen::engine::Plain;
use graupel_keygen::rounds::MASK;
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use harness::vectors::digest;
use signing::memo::Memo;
use std::collections::HashMap;
use std::sync::Mutex;

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn the_rounds_of_the_engine_refuse_or_bear_each_change() {
    let run =
        |meter: &mut Meter, seeds| run_part::<Plain>(meter, 0..MASK, (2, 2), seeds, None, &mut |_, _, _| ());
    campaign(|| Meter::new(2), run).assert_clean();
}

#[test]
#[ignore = "slow: each case is most of a whole run"]
fn the_later_rounds_refuse_or_bear_each_change() {
    // The first run on each seed is the honest one. A later run that ends with other shares must show that they sign.
    let honest = Mutex::new(HashMap::new());
    let run = |meter: &mut Meter, seeds: Seeds| {
        let key =
            run_part::<Plain>(meter, MASK - 1..usize::MAX, (2, 3), seeds, None, &mut |_, _, _| ())?.unwrap();
        let shares = Vec::from_iter(key.shares.iter().map(|share| digest(&share.encode())));
        if *honest.lock().unwrap().entry(seeds.get::<8>("name", 0, 0)).or_insert(shares.clone()) != shares {
            let table =
                Table::load_with(&key.table, |r| Fhe::load(&mut |row| r.row(row)).map(Memo::new)).unwrap();
            for signers in [[1, 3], [2, 3]] {
                signing::run(&mut Meter::new(3).with_threaded_parties(), &key, &table, &signers, 1, seeds)
                    .unwrap();
            }
        }
        Ok::<_, common::Ended>(())
    };
    campaign(|| Meter::new(3), run).assert_clean();
}
