//! The run for ct.sh: pair keys, key generation, a dealt key on keys of three, batches, Commit, a chain, and a load with
//! two holders away.
#[path = "../tests/common/mod.rs"]
mod common;

use common::World;
use frazil_large::profile::Profile;
use harness::{Meter, seed::Seeds};

fn main() {
    let (p, mut m) = (Profile::row(5, 7, 2).unwrap(), Meter::new(7));
    drop(World::made(&mut m, &p, Seeds::Run(1)));
    let mut w = World::dealt(&mut m, &p.chained().on_groups(), Seeds::Run(1)).small(2, 2);
    w.short = true;
    w.coordinator.reschedule(2, 1).unwrap();
    drop(w.sign(&mut m, &w.signers(2), b"", b"m").unwrap());
    let mut w = World::dealt(&mut m, &p.with_absent(), Seeds::Run(5)).small(2, 4);
    w.short = true;
    w.seat(&w.signers(1));
    drop(w.sign(&mut m, &w.signers(1), b"", b"m").unwrap());
}
