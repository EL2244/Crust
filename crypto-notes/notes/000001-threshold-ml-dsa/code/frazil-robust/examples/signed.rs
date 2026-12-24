//! The second run for ct.sh, on lies that are signed: points of pairs and of keys, single keys, accounts on (Z1) and on
//! rows of a dead batch, also with folds, and each form of certificate, at 3 of 4 (CT_EXAMPLE=signed CT_FEATURES=lab).
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Lie, World, both, generate, last, once, other_key, real_set_up};
use frazil_robust::letter::{KEYS, LIST};
use frazil_robust::stock::Held;
use frazil_robust::{Party, Share};
use harness::{Meter, seed::Seeds};
use seed_engine::firm::rule::TRUE_ROWS;
use seed_engine::keys::{Keys, Long};

/// Holder 2 changes its state once, and signs false accounts.
fn bent(mut change: impl FnMut(&mut Party, u8) -> bool + 'static) -> Lie {
    let mut done = false;
    Box::new(move |j, p, b, _| {
        p.inside().0.without.1 = if j == 2 { TRUE_ROWS } else { 0 };
        done = done || (j == 2 && change(p, last(b).0));
    })
}

/// The same at each List.
fn stock(change: fn(&mut Held)) -> Lie {
    bent(move |p, kind| kind == LIST && p.inside().1.0.iter_mut().map(change).count() == 0)
}

fn main() {
    let (seeds, mut m) = (Seeds::Run(1), Meter::new(4));
    let set_up = real_set_up(&mut m, 1, Long::Aes, seeds);
    let shares = generate(&mut m, &set_up, seeds);
    let key = bent(|p, _| {
        let all = p.ahead().into_iter().flat_map(|a| a.nonces.iter_mut().flatten());
        all.filter_map(|n| n.keys.get_mut(1)).map(|k| k.0[0] ^= 1).count() > 0
    });
    let scaled =
        || bent(|p, _| p.ahead().and_then(|a| a.kits.first_mut()).map(|k| k.scaled[1] ^= 1 << 21).is_some());
    let lies = [
        other_key(2),
        stock(|x| x.kits.iter_mut().flatten().for_each(|k| k.0.mask ^= 1)),
        stock(|x| x.attempts.iter_mut().flatten().for_each(|a| a.data.lanes[0] = 0)),
        scaled(),
        both(key, once(2, KEYS, 1, 40)),
        Box::new(|_, _, _, _| {}),
        scaled(),
    ];
    for (i, lie) in lies.into_iter().enumerate() {
        let stored = shares.iter().map(|s| Share::decode(&s.encode()).unwrap()).collect();
        let again = set_up.iter().map(|k| Keys::decode(&k.encode()).unwrap()).collect();
        let mut w = World::of(stored, again, seeds).small(3);
        (w.short, w.lie) = (true, Some(lie));
        // The last batch runs among three, with folds.
        w.choose(|c| (c.preparers, c.certify) = (if i == 6 { 7 } else { 15 }, true));
        if i == 5 {
            w.parties[3].inside().0.crew.spoil(3, 3);
        }
        while w.coordinator.active() == 15 && w.batches < 4 {
            w.last = w.batches + 1;
            w.sign(&mut m, b"", b"m");
        }
        if let Ok(turn) = w.coordinator.resume() {
            w.drive(&mut m, turn, (b"", b"m"));
        }
        let found = w.coordinator.certificates().len();
        assert!(i != 6 || (w.coordinator.active(), w.coordinator.counts().trials, found) == (0b1011, 1, 1));
        println!(
            "{i}: active {:04b}, {found} certificates, {:?}",
            w.coordinator.active(),
            w.coordinator.counts()
        );
    }
}
