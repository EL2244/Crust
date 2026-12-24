//! The run for ct.sh: pair keys, set-up, key generation, stored forms, enrolment, batches on both circuits, hand-offs
//! and all steps of signing, on slots and on one slot, and a false showing.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Fail, World, generate, set_up};
use harness::meter::{Phase, Silence};
use harness::{Meter, seed::Seeds};
use outside_tables::Abort;
use outside_tables::coordinator::Schedule;
use outside_tables::key::Share;
use outside_tables::pairs::Pairs;
use outside_tables::profile::Profile;
use outside_tables::view::SHOW;
use seed_engine::keys::Long;

fn main() {
    for ((m, h, n, t), long, short) in [
        ((4, 1, 3, 2), Long::Aes, false),
        ((3, 1, 3, 3), Long::Keccak, true),
        ((7, 2, 6, 6), Long::Aes, true),
    ] {
        let (p, mut meter, seeds) = (Profile::row(m, h, n, t).unwrap(), Meter::new(m + n), Seeds::Run(1));
        let (pairs, keys) = set_up(&mut meter, &p, long, seeds).unwrap();
        let (shares, told) =
            (0..8).find_map(|run| generate(&mut meter, (&pairs, &keys), (seeds, run)).ok()).unwrap();
        let shares = shares.iter().map(|s| Share::decode(&p, &s.encode()).unwrap()).collect();
        let pairs: Vec<_> = pairs.iter().map(|x| Pairs::decode(&x.encode()).unwrap()).collect();
        let mut w = World::of((shares, &told), keys, &pairs, seeds).small(2);
        w.short = short;
        w.coordinator
            .reschedule(Schedule { width: 2 * short as usize, early: short, length: 3, least: 1 })
            .unwrap();
        drop(w.sign(&mut meter, w.signers(0), b"m").unwrap());
        // The first byte of a token follows the kind, the short name, the position and the bit.
        meter.tamper(|hop, mut b| {
            if hop.phase == Phase::Online && !hop.from_party && b.first() == Some(&SHOW) {
                b[13] ^= 1;
            }
            Some(b)
        });
        let end = w.sign(&mut meter, w.signers(0), b"m").err();
        assert_eq!(end, Some(Fail::Party(m, Silence::Aborted(Abort::Test))));
    }
}
