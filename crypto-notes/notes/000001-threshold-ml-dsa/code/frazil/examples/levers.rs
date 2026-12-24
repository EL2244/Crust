//! Four holders make keys with all five levers, and changing sets of three sign under the stock verifiers.
#[path = "../tests/common/mod.rs"]
mod common;

use common::World;
use frazil::profile::{Form, Profile};
use harness::meter::Phase::{Offline, Online};
use harness::{Meter, seed::Seeds};
use seed_engine::keys::Long;

fn main() {
    for (form, first) in [(Form::Two, false), (Form::Three, false), (Form::Three, true)] {
        let (p, mut m) = (Profile::row(form, 3, 4, 1).unwrap().with_all_levers(), Meter::new(4));
        let mut w = World::with_no_dealer(&mut m, &p, Long::Aes, Seeds::Fresh);
        w.coordinator.index_first(first).unwrap();
        (0..12).for_each(|i| drop(w.sign(&mut m, w.signers(i), b"", b"m").unwrap()));
        let most = |phase| m.of(phase).sent.iter().max().unwrap() / 1000;
        let (ahead, after, rounds) = (most(Offline), most(Online), m.of(Online).rounds);
        println!(
            "{form:?}, index first {first}: 12 signatures, {ahead} kB ahead, {after} kB in {rounds} rounds after"
        );
    }
}
