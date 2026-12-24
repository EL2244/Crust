//! A second run for ct.sh (CT_EXAMPLE=forms): stored shares, deep circuits, lists with one attempt among all holders,
//! key generation for absent holders, and true showings beside a false one.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Fail, World, dealt, recorded};
use frazil_large::Abort;
use frazil_large::key::Share;
use frazil_large::profile::Profile;
use harness::meter::Silence;
use harness::{Meter, seed::Seeds};

fn main() {
    let (p, mut m, seeds) = (Profile::row(5, 7, 2).unwrap(), Meter::new(7), Seeds::Run(5));
    let (keys, holders) = recorded(&mut m, &p, seeds);
    let stored =
        dealt(&p, &holders, &keys, seeds).iter().map(|s| Share::decode(&s.encode()).unwrap()).collect();
    let mut w = World::of(stored, keys, seeds, (0, 0)).small(2, 2);
    drop(w.sign(&mut m, &w.signers(0), b"", b"m").unwrap());
    drop(World::made(&mut m, &p.with_absent(), seeds));
    let mut w = World::dealt(&mut m, &p.chained(), seeds).small(2, 4);
    w.short = true;
    w.coordinator.reschedule(2, 1).unwrap();
    drop(w.sign(&mut m, &w.signers(0), b"", b"m").unwrap());
    // Show has the kind 7, and its key follows the short name and the position.
    m.tamper(|hop, mut b| {
        if !hop.from_party && b.first() == Some(&7) && b.len() >= 44 {
            b[12] ^= (hop.party == 0) as u8;
        }
        Some(b)
    });
    let end = w.sign(&mut m, &w.signers(0), b"", b"m").err();
    assert_eq!(end, Some(Fail::Party(0, Silence::Aborted(Abort::Used))));
}
