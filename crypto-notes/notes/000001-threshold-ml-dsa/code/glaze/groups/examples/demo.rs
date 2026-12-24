//! A key on triples at 7 of 10, checked on all sets, its file, and a signature by a set of seven on the lattice engine.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use glaze_centred::{Alone, Basis};
use glaze_groups::deal::Deal;
use glaze_groups::store::Store;
use harness::meter::{Meter, Phase};
use harness::seed::{Seeds, fresh};
use moulin_mpc::engine::Lattice;
use std::sync::Arc;

/// A key under the name of a description, its file, and pools. It gives the rounds online, or None if no signature
/// comes.
fn life(did: [u8; 64]) -> Option<u64> {
    let class = common::class(&[common::SMALL], &[]);
    let deal = |_| {
        let deal = Deal::new(&class, &did, &fresh())?;
        let each = |i| common::check(&class, &deal.table(i).ok()?, i, 1, 1, 4);
        let passes: Option<Vec<_>> = (0..class.n()).map(each).collect();
        deal.finish(&passes?.concat())
    };
    let stores = (0..8).find_map(deal).expect("a key passes its check");
    println!("Each party keeps {} seeds in a store of {} bytes.", class.seeds() + 1, Store::size(&class));
    let (record, mut group) = (stores[0].record(), None);
    let file =
        Basis::make(&record.public(), &Alone).expect("a basis").file(&ct::open(fresh()), &Alone, |bytes| {
            group = record.group(common::SMALL, bytes, None).ok();
            group.is_some()
        });
    file.expect("a file passes its test");
    let group = Arc::new(group.expect("a group").0);
    let (mut meter, keys) = (Meter::new(7), common::keys(&stores, common::SMALL, &[0, 1, 2, 3, 4, 5, 6]));
    common::run::whole::<Lattice>(&mut meter, &group, keys, 3, Seeds::Fresh).ok()?;
    Some(meter.of(Phase::Online).rounds)
}

fn main() {
    // By chance an honest session of the engine ends early. The second try takes a new key under another name, since
    // the count of starts under a key never begins anew and a description serves one key.
    let rounds = life([5; 64]).or_else(|| life([6; 64])).expect("an honest run signs");
    println!("7 of 10 signed in {rounds} rounds online, and stock verifiers accept.");
}
