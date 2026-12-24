//! The run of the sealed form for ct.sh (CT_EXAMPLE=sealed CT_FEATURES=sealed): set-up, key generation, stored forms,
//! batches, Commit and signing in both forms, on slots and on one slot, with named signers and late approval, and a false showing.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{World, keys, listed};
use frazil::Abort;
use frazil::key::Share;
use frazil::profile::{Form, Profile};
use frazil::sealed::Guards;
use harness::{Meter, seed::Seeds};
use seed_engine::keys::{Long, Terms};
use seed_engine::sealed::{Process, load};

fn main() {
    for (form, (t, n, f), long, short, guards) in [
        (Form::Three, (3, 4, 1), Long::Aes, false, Guards::Signers(0)),
        (Form::Two, (3, 4, 1), Long::Keccak, true, Guards::All),
        (Form::Three, (3, 3, 1), Long::Keccak, true, Guards::All),
        (Form::Two, (3, 3, 1), Long::Aes, true, Guards::All),
        (Form::Two, (3, 3, 1), Long::Aes, true, Guards::None),
    ] {
        let (p, mut m, seeds) =
            (Profile::row(form, t, n, f).unwrap().with_guards(guards), Meter::new(n), Seeds::Run(1));
        let p = p.with_late_approval(n == 4 && short);
        let terms = Terms { n, f, holders: [0; 64], long, slots: p.slots };
        // Each holder keeps one process, through which it reads its keys.
        let mut processes: Vec<_> = (0..n).map(|_| Process::new(&keys::BUILD)).collect();
        let (shares, keys) = if p.sealed() {
            let (mut keys, kems) = keys::set_up_in(&mut m, &terms, seeds, &mut processes).unwrap();
            let shares = keys::generate_sealed(&mut m, &p, (&mut keys, &kems), seeds).unwrap();
            (shares, keys.iter().zip(&mut processes).map(|(k, x)| load(&k.encode(), x).unwrap()).collect())
        } else {
            let on = listed(&p, long, seeds);
            m.begin(harness::meter::Phase::Keygen);
            (keys::generate(&mut m, &p, &on, seeds).unwrap(), on.0)
        };
        let stored = shares.iter().map(|s| Share::decode(&s.encode()).unwrap()).collect();
        let mut w = World::of(stored, keys, seeds, (0, 0)).small(2);
        w.short = short;
        (0..2).for_each(|i| drop(w.sign(&mut m, w.signers(i), b"", b"m").unwrap()));
        // The first byte of the key follows the kind, the short name of the coin and the position.
        let mut owed = w.coordinator.ask().remove(2);
        owed[12] ^= 1;
        assert_eq!(w.parties[2].sign(None, &owed), Err(Abort::Test));
        println!("{form:?} {t} of {n}, {guards:?}: signed");
    }
}
