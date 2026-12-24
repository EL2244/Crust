//! Lies in batches and in accounts: each ends with the cheater named or late, and nobody else. The lies on single keys
//! run on dealt batches, and the others on real ones. One lie comes at List, and all others ahead of the message.
mod common;

use common::{Lie, World, both, last, once};
use frazil_robust::ahead::{Ahead, Stage};
use frazil_robust::letter::{ACCOUNT, JOIN, KEYS, LIST, STEP, SUMS};
use harness::{Meter, seed::Seeds};
use seed_engine::Set;
use seed_engine::firm::rule::TRUE_ROWS;

/// The named holders and those that are out. Each event puts one holder out, so no other holder was hit.
#[track_caller]
fn end(w: &World) -> (Set, Set) {
    let out = w.p.all() & !w.coordinator.active();
    assert_eq!(w.coordinator.counts().events, out.count_ones() as u64);
    (w.coordinator.named(), out)
}

/// One batch under a lie. It gives the named holders, those that are out, and the accounts.
fn among(f: usize, preparers: Set, lie: Lie) -> (Set, Set, u64) {
    let mut w = World::dealt(f, Seeds::Run(6), false).small(3);
    (w.lie, w.short) = (Some(lie), preparers != w.p.all());
    w.choose(|c| c.preparers = preparers);
    w.batch(&mut Meter::new(w.p.n));
    (end(&w).0, end(&w).1, w.coordinator.counts().trials)
}

/// The same, with the last holders left out.
fn play(f: usize, out: usize, lie: Lie) -> (Set, Set, u64) {
    among(f, (1 << (3 * f + 1 - out)) - 1, lie)
}

/// The letters of kind STEP in a batch with its run.
fn steps(f: usize, out: usize) -> usize {
    let count = std::rc::Rc::new(std::cell::Cell::new(0));
    let seen = count.clone();
    play(f, out, Box::new(move |j, _, b, _| seen.set(seen.get() + (j == 0 && last(b).0 == STEP) as usize)));
    count.get()
}

/// A changed bit in the steps with these numbers, the first three and the last seven among them.
fn changed(f: usize, out: usize, stride: usize, part: usize, parts: usize) {
    let (all, mut trials) = (steps(f, out), 0);
    let picked = (1..=all).filter(|c| c % stride == 0 || c + 7 > all || *c < 4);
    for count in picked.skip(part).step_by(parts) {
        let (named, gone, more) = play(f, out, once(1, STEP, count, 13 * count as isize));
        assert!(gone == 0b10 && named & !gone == 0, "{f} {out} {count} of {all}: {named} {gone}");
        trials += more;
    }
    assert!(trials > 0 || part == 0);
}

macro_rules! each {
    ($($name:ident: $call:expr;)*) => { $(#[test] fn $name() { $call })* };
}

each! {
    a_changed_bit_among_four_ends_with_its_sender_0: changed(1, 0, 3, 0, 2);
    a_changed_bit_among_four_ends_with_its_sender_1: changed(1, 0, 3, 1, 2);
    a_changed_bit_among_three_ends_with_its_sender_0: changed(1, 1, 6, 0, 2);
    a_changed_bit_among_three_ends_with_its_sender_1: changed(1, 1, 6, 1, 2);
    a_changed_bit_among_six_ends_with_its_sender_0: changed(2, 1, 19, 0, 3);
    a_changed_bit_among_six_ends_with_its_sender_1: changed(2, 1, 19, 1, 3);
    a_changed_bit_among_six_ends_with_its_sender_2: changed(2, 1, 19, 2, 3);
    false_points_among_four_are_named: false_points(1, 0);
    false_points_among_three_are_named: false_points(1, 1);
    false_points_among_six_are_named: false_points(2, 1);
    accounts_on_a_dead_batch_name_by_number: gap(|a| a.kits.first_mut().map(|k| k.scaled[1] ^= 1 << 21).is_some());
    accounts_on_an_audit_name_by_number:
        gap(|a| a.nonces.iter_mut().flatten().map(|n| n.drawn.mask[5] ^= 1).count() > 0);
}

/// A liar whose signature misses the changed sum is late after accounts, and one whose own openings miss it is named at once.
#[test]
fn lies_at_join_and_in_the_audit_end_with_their_sender() {
    // In the audited attempt holder 1 opens centres of both parts, holder 2 those of x_2, and holder 3 nothing. Holders 1
    // and 2 also open their points of mu. The sums on x_1, x_2, mu and the keys start at the bytes 0, 544, -64 and -32,
    // and no single opening is held against the last one.
    assert_eq!(play(1, 0, once(3, JOIN, 1, 3)), (8, 8, 0));
    for (j, named) in [(1, [1, 1, 1, 0]), (2, [0, 1, 1, 0]), (3, [0; 4])] {
        for (at, named) in [0, 544, -64, -32].into_iter().zip(named) {
            let end = (named << j, 1 << j, 1 - named as u64);
            assert_eq!(play(1, 0, once(j, SUMS, 1, at)), end, "{j} {at}");
        }
    }
}

#[test]
fn a_signed_false_account_has_a_certificate() {
    let mut w = World::dealt(1, Seeds::Run(5), false).small(12);
    let lie: Lie = Box::new(|j, p, b, _| {
        if j == 2 && last(b).0 == LIST {
            let (h, stock) = p.inside();
            h.without.1 = TRUE_ROWS;
            stock.0.iter_mut().flat_map(|x| &mut x.kits).flatten().for_each(|k| k.0.mask ^= 1);
        }
    });
    w.lie = Some(lie);
    w.choose(|c| c.certify = true);
    w.sign(&mut Meter::new(4), b"", b"m").unwrap();
    assert!(end(&w) == (0b100, 0b100) && w.coordinator.certificates().iter().map(|c| c.0).eq([0b100]));
}

/// Holder j changes its own state once it is there, and signs false accounts.
fn bent(j: usize, mut change: impl FnMut(&mut Ahead) -> bool + 'static) -> Lie {
    let mut done = false;
    Box::new(move |who, p, _, _| {
        if who == j {
            p.inside().0.without.1 = TRUE_ROWS;
            done = done || p.ahead().is_some_and(&mut change);
        }
    })
}

fn false_points(f: usize, out: usize) {
    let nonce = |after: bool, top: u64| {
        move |a: &mut Ahead| {
            let ready = matches!(a.stage, Stage::Passed) == after;
            let mut all = a.nonces.iter_mut().flatten().filter(|n| ready && !n.x.is_empty()).peekable();
            all.peek().is_some() && all.map(|n| n.x[1500] ^= top).count() > 0
        }
    };
    let all: [(&str, Lie); 5] = [
        ("scaled mask", bent(1, |a| a.kits.first_mut().map(|k| k.scaled[1] ^= 1 << 21).is_some())),
        ("r", bent(1, |a| a.nonces.first_mut().map(|n| n.as_mut().unwrap().drawn.r[3] ^= 1 << 16).is_some())),
        ("x in the run", bent(1, nonce(false, 1 << 16))),
        ("x in the sums", bent(1, nonce(true, 2))),
        (
            "mu in the sums",
            bent(1, |a| {
                matches!(a.stage, Stage::Passed)
                    && a.nonces.iter_mut().flatten().map(|n| n.drawn.mask[5] ^= 1).count() > 0
            }),
        ),
    ];
    for (what, lie) in all {
        let (named, gone, trials) = play(f, out, lie);
        let sums = what.ends_with("sums");
        assert!(
            named == 0b10 && gone == 0b10 && (trials == 1 || sums),
            "{f} {out} {what}: {named} {gone} {trials}"
        );
    }
}

/// Among preparers with a gap a liar signs a false account, alone and beside holder 2, which cuts its own.
fn gap(change: fn(&mut Ahead) -> bool) {
    assert_eq!(among(1, 0b1110, bent(2, change)), (0b100, 0b100, 1));
    let cut: Lie = Box::new(|j, _, b, x| {
        x.as_mut().filter(|_| j == 2 && last(b).0 == ACCOUNT).map(Vec::pop);
    });
    assert_eq!(among(2, 0b111_0110, both(bent(5, change), cut)), (0b10_0100, 0b10_0100, 1));
}

#[test]
fn false_points_of_single_keys_end_in_accounts() {
    for preparers in [127, 126] {
        let mut w = World::dealt(2, Seeds::Run(7), true).small(3);
        w.choose(|c| c.preparers = preparers);
        w.bend = Some((2, |n| n.keys.iter_mut().skip(1).take(1).for_each(|k| k.0[0] ^= 1)));
        w.lie = Some(once(6, KEYS, 1, 40));
        w.batch(&mut Meter::new(7));
        assert!(end(&w) == (0, 0b100_0000) && w.coordinator.counts().trials == 1);
        w.batch(&mut Meter::new(7));
        assert_eq!(end(&w), (0b100, 0b100_0100));
    }
}

#[test]
fn a_false_key_in_a_dead_batch_has_a_certificate() {
    let mut w = World::dealt(1, Seeds::Run(8), false).small(3);
    w.parties[3].inside().0.crew.spoil(3, 3);
    w.choose(|c| c.certify = true);
    w.batch(&mut Meter::new(4));
    assert!(end(&w) == (0b1000, 0b1000) && w.coordinator.certificates().iter().map(|c| c.0).eq([0b1000]));
}

/// One bit is off in a kept key or, at the question for a signed value, in a seed. The holder signs nothing and is late.
#[test]
fn a_fault_in_a_key_or_a_seed_signs_nothing() {
    for seed in [false, true] {
        let mut w = World::dealt(1, Seeds::Run(8), false).small(3);
        let crew = &mut w.parties[3].inside().0.crew;
        if seed {
            crew.spoil(3, 3)
        } else {
            crew.flip(3, 3)
        };
        w.lie = Some(Box::new(move |j, p, b, _| {
            let (kind, body) = last(b);
            assert_ne!(kind, frazil_robust::letter::KEY);
            if seed && j == 3 && kind == frazil_robust::letter::QUESTION && body[0] == 5 {
                let h = p.inside().0;
                let (mut stored, one) = (h.keys.encode(), h.keys.seed(1).unwrap());
                let at = stored.windows(32).position(|y| y == one).unwrap();
                stored[at] ^= 1;
                h.keys = seed_engine::keys::Keys::forged(&stored);
            }
        }));
        w.batch(&mut Meter::new(4));
        assert_eq!((w.coordinator.named(), w.coordinator.active()), (0, 0b111));
    }
}
