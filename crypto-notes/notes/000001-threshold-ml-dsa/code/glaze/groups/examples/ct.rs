//! One run for the check of secrets (code/ct.sh): a deal, a table, a piece of the walk, a whole check on one listed set,
//! a store written and read, a key, and refusals of these but the table. Pools and signing are those of glaze-joined,
//! which has its own run.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use glaze_groups::class::Class;
use glaze_groups::deal::Deal;
use glaze_groups::rests::{Fail, Job};
use glaze_groups::store::{Body, Refused, Store};
use harness::seed::Seeds;

const SET: [usize; 7] = [0, 1, 2, 3, 4, 5, 6];

type Change = fn(&mut Body);

fn deal(class: &Class) -> Deal {
    let fresh = Seeds::Fixed("glaze-groups/ct").get("deal", 0, 0);
    ct::watch_stack((0, 0), || Deal::new(class, &[5; 64], &fresh)).expect("a deal")
}

/// What a load and a key give after a change, under a true tag or under the tag from before.
fn after(row: u8, from: &Store, retag: bool, change: impl Fn(&mut Body)) -> Result<(), Refused> {
    let mut store = Store::read(from.record(), 0, &from.write()).expect("a store");
    change(store.body());
    if retag {
        store.retag();
        let bytes = store.write();
        store = ct::watch_stack((1, 4), || Store::read(from.record(), 0, &bytes))?;
    }
    let drawn = ct::watch_stack((1, 5), || store.drawn())?;
    ct::watch_stack((1, 6), || drawn.key(row, &SET)).map(drop)
}

fn main() {
    for row in [140, 148] {
        let walked = deal(&common::class(&[row], &[]));
        let table = ct::watch_stack((0, 1), || walked.table(0)).expect("a table");
        let pass = ct::watch_stack((0, 2), || table.check(Job::From(1 << 6))).expect("a pass");
        assert_eq!(pass.count(), 3);
        drop(table);
        assert!(ct::watch_stack((1, 3), || walked.finish(&[pass])).is_none());

        let listed = deal(&common::class(&[row], &[127]));
        let passes = SET.map(|i| listed.table(i).and_then(|t| t.check(Job::Set(127))).expect("a pass"));
        let stores = ct::watch_stack((0, 3), || listed.finish(&passes)).expect("stores");
        let mut bytes = ct::watch_stack((0, 4), || stores[0].write());
        let store = ct::watch_stack((0, 5), || Store::read(stores[0].record(), 0, &bytes)).expect("a store");
        let drawn = ct::watch_stack((0, 6), || store.drawn()).expect("a table");
        ct::watch_stack((0, 7), || drawn.key(row, &SET)).expect("a key");

        assert!(drawn.key(row, &[0, 1, 2, 3, 4, 5, 7]).err() == Some(Refused::Form));
        assert!(Store::read(store.record(), 1, &bytes).err() == Some(Refused::Form));
        bytes[40] ^= 1;
        assert!(Store::read(store.record(), 0, &bytes).err() == Some(Refused::Faulty));
        let changes: [(bool, Change); 8] = [
            (true, |b| b.share[4] = ct::secret([0; 256])),
            (true, |b| b.share[6][255] = ct::secret(1_048_573)),
            (true, |b| b.seeds.own[0] ^= 1),
            (true, |b| *b.seeds.own = ct::secret([0; 32])),
            (true, |b| b.seeds.shared[4] = ct::secret([0; 32])),
            (true, |b| b.pairs[3] = ct::secret([0; 32])),
            (true, |b| b.pairs[3] = b.pairs[5]),
            (false, |b| b.share[0][0] ^= 1),
        ];
        for (retag, change) in changes {
            assert_eq!(after(row, &store, retag, change), Err(Refused::Faulty));
        }
    }
    // Zero bytes for a deal, and rests that are too long or too short.
    let class = common::class(&[148], &[127]);
    assert!(Deal::new(&class, &[5; 64], &ct::secret([0; 64])).is_none());
    for factor in [1400, 400] {
        let wide = deal(&class.widened(factor));
        let table = wide.table(0).expect("a table");
        assert_eq!(ct::watch_stack((1, 2), || table.check(Job::Set(127))), Err(Fail::Check));
        drop(table);
        assert_eq!(after(148, &common::unchecked(wide)[0], false, |_| {}), Err(Refused::Check));
    }
    let wide = deal(&common::class(&[148], &[]).widened(1400));
    let table = wide.table(0).expect("a table");
    assert_eq!(ct::watch_stack((1, 2), || table.check(Job::From(1 << 6))), Err(Fail::Check));
    println!("two keys ran each call, and each refusal came");
}
