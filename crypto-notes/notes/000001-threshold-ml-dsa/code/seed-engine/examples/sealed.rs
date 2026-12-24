//! The sealed form for ct.sh: a set-up, its stored form, batches and runs.
#[path = "../tests/common/mod.rs"]
mod common;

use common::honest;
use common::sealed::{Case, attached, set_up};
use common::signer::{Attempt, SETTINGS, names, play, terms};
use harness::Meter;
use harness::seed::Seeds;

fn main() {
    let seeds = Seeds::Fixed("ct");
    for (kind, guards) in [(0, 7), (1, 7), (2, 15)] {
        let (t, mut m) = (Case::new(kind, None, 0, false).terms, Meter::new(6));
        let keys = set_up(&mut m, &t, seeds).expect("keys");
        let case = Case::new(kind, Some(keys[0].terms), guards, false);
        case.check(&honest(&mut m, &keys, &case, seeds, 0).expect("a pass"));
        let mut out = keys[0].own(&[1; 64]).expect("a key");
        keys[0].private(&[2; 64], b"x", &mut out[..]).expect("a value");
    }
    for (n, f, slots, online, flat) in [SETTINGS[2], SETTINGS[6]] {
        let t = terms(n, f, slots);
        let a = Attempt::new(&t, 1);
        let end = play(&attached(&t, seeds), &a, (online, flat), names(0, 0), 0, &mut |_| {});
        assert!(end.stops.iter().all(Option::is_none));
    }
}
