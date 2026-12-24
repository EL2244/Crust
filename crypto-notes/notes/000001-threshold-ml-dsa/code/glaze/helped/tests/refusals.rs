//! Table 5 of the specification from Commit on: each test refuses a changed message or a step out of order, beside a
//! twin that passes, in each role.
#![allow(clippy::type_complexity)]
#[allow(dead_code)]
mod common;
use common::rig::{CTX, LAYOUT, List, MSG, World, ramp, second, set, six, teams, triangle, wide};
use glaze_helped::Abort::{Malformed, Refused, Test};
use glaze_helped::key::Outside;
use glaze_helped::session::Approval;
use mldsa::ring;
use pingo::field::Fe;
use pingo::names::{self, HASH, SD};
use pingo::params::{FOLD, LEAF, SIZES};
use pingo::wire::{self, Reader};
use pingo::{hash, seeds, stream};
use rayon::prelude::*;

/// The steps of a block, and the places of fields: V, the first cm, and in Answer the scores.
const REVEAL: usize = 1;
const PROVE: usize = 3;
const ANSWER: usize = 4;
const CMS: usize = 10;
const SCORES: usize = 4 + HASH;
/// Within a proof of a block of two attempts: its entries.
const ENTRIES: usize = 32 + 64;

fn shift(m: &mut [u8], at: usize, by: u16) {
    let x = u16::from_le_bytes([m[at], m[at + 1]]).wrapping_add(by) & 8191;
    m[at..at + 2].copy_from_slice(&x.to_le_bytes());
}

fn name(m: &mut [u8], v: u64) {
    m[2..10].copy_from_slice(&v.to_le_bytes());
}

fn sum(m: &[u8]) -> u16 {
    m.chunks(2).fold(0u16, |s, x| s.wrapping_add(u16::from_le_bytes([x[0], x[1]])))
}

fn proof_len(w: &World) -> usize {
    names::proof_len(&w.keys[0].group().d, LAYOUT)
}

/// After any number of its steps a signer refuses each other step, and Reveal in the other role, and the refusal
/// uses the block up.
#[test]
fn steps_of_a_block_run_once_and_in_order() {
    let cases: Vec<_> = [ramp(), triangle()].into_iter().flat_map(|w| (0..5).map(move |p| (w, p))).collect();
    cases.par_iter().for_each(|&(w, place)| {
        let (run, s) = (w.passing(), w.script());
        let (order, approves, helper) =
            (run.steps_of(place), run.approves(place), (0..3).find(|&p| !run.approves(p)));
        // The calls 0 to 4 are the steps in the role of an approver, and 5 is Reveal in that of a helper.
        let call = |run: &mut common::rig::Rig, which: usize| match which {
            REVEAL => run.approve(place, &s.reveal[if place < 3 { 1 } else { 3 }], CTX, MSG),
            5 => run.at(place).help(&s.reveal[if place < 3 { helper.unwrap() } else { 4 }]),
            _ => run.step(place, which),
        };
        for done in 0..=order.len() {
            let next = order.get(done).copied();
            let right = next.map(|step| if step == REVEAL && !approves { 5 } else { step });
            for which in 0..6 {
                let mut run = w.before(place, next.unwrap_or(5));
                assert_eq!(call(&mut run, which).is_ok(), Some(which) == right, "{place} {done} {which}");
                assert!(
                    next.is_none_or(|step| run.step(place, step) == Err(Refused)),
                    "{place} {done} {which}"
                );
            }
        }
    });
}

/// A request for no block of the pool, or with no number, changes nothing. A long request of Commit uses the block up.
#[test]
fn a_block_is_picked_from_the_pool() {
    for step in 0..5 {
        let mut run = ramp().before(1, step);
        let mut request = run.request(1, step);
        request[0] = 2;
        assert_eq!(run.step_on(1, step, &request), Err(Refused));
        assert_eq!(run.step_on(1, step, &[0]), Err(Malformed));
        assert!(run.step(1, step).is_ok());
    }
    let mut run = ramp().passing();
    assert_eq!(run.step_on(1, 0, &[0, 0, 0]), Err(Malformed));
    assert_eq!(run.step(1, 0), Err(Refused));
    // Place 0 is idle in block 1 of the ramp, and active in both blocks of a named set.
    assert_eq!(run.step_on(0, 0, &[1, 0]), Err(Refused));
    assert!(triangle().passing().step_on(0, 0, &[1, 0]).is_ok());
    assert_eq!(triangle().passing().step_on(3, 0, &[1, 0]), Err(Refused));
}

/// (C14): an approval for another description, key, set or party is refused, and nothing changes.
#[test]
fn an_approval_names_key_set_and_party() {
    let changes: [fn(&mut Approval); 10] = [
        |a| a.did[0] ^= 1,
        |a| a.did[63] ^= 1,
        |a| a.kid[0] ^= 1,
        |a| a.kid[63] ^= 1,
        |a| a.set[0] += 1,
        |a| *a.set.last_mut().unwrap() += 1,
        |a| a.set.truncate(a.set.len() - 1),
        |a| a.set.push(30),
        |a| a.set.swap(0, 1),
        |a| a.party += 1,
    ];
    for (w, place) in [(ramp(), 1), (ramp(), 3), (triangle(), 1), (teams(), 1), (teams(), 7)] {
        let mut run = w.before(place, REVEAL);
        let request = run.request(place, REVEAL);
        let approval = |run: &common::Run| common::approval(&run.group, &run.set, run.order[place], CTX, MSG);
        for change in changes {
            let mut other = approval(&run);
            change(&mut other);
            assert_eq!(run.at(place).approve(&request, &other), Err(Refused));
        }
        // The list of places, and the place for the party, serve only where they are the set and the number.
        let other = common::approval(&run.group, &run.order, run.order[place], CTX, MSG);
        assert!(run.order == run.set || run.at(place).approve(&request, &other) == Err(Refused));
        let other = common::approval(&run.group, &run.set, place, CTX, MSG);
        assert!(run.order[place] == place || run.at(place).approve(&request, &other) == Err(Refused));
        let own = approval(&run);
        assert!(run.at(place).approve(&request, &own).is_ok());
    }
}

/// (A2), (A3) and (A4): V has T_0 holders, and the role follows it. A refusal uses the block up.
#[test]
fn the_approvers_are_tested_in_each_role() {
    let cases = [(ramp(), 0..5), (triangle(), 0..5), (teams(), 0..9)];
    let cases: Vec<_> = cases.into_iter().flat_map(|(w, places)| places.map(move |p| (w, p))).collect();
    cases.par_iter().for_each(|&(w, place)| {
        let (step, me, n) = (REVEAL, 1u64 << w.keys[place].party(), w.n());
        let with = |v: u64| w.changed(place, step, &|m| name(m, v));
        let (other, absent) = (w.v & !me, !(w.v | me) & ((1 << n) - 1));
        let (one, new) = (other & other.wrapping_neg(), absent & absent.wrapping_neg());
        // Another set of T_0 holders that gives the same role passes.
        assert_eq!([with(w.v), with(w.v ^ one ^ new)], [None; 2], "{place}");
        let other_role = if w.v & me == 0 { w.v ^ one ^ me } else { w.v ^ me ^ new };
        for v in [0, w.v ^ one, w.v ^ new, w.v ^ one ^ (1 << n), w.v ^ one ^ (1 << 63), other_role] {
            assert_eq!(with(v), Some(Refused), "{place} {v:x}");
        }
        let mut run = w.before(place, step);
        let mut request = run.request(place, step);
        name(&mut request, other_role);
        assert!(run.step_on(place, step, &request).is_err() && run.step(place, step) == Err(Refused));
    });
}

/// (A2) and (A5) on a closed key: V lies in the signer set, and no holder approves from outside.
#[test]
fn a_closed_key_takes_no_approver_outside() {
    for closed in [false, true] {
        let (w, end) = (six(closed), closed.then_some(Refused));
        for place in [0, 1, 5, 7] {
            assert_eq!(w.changed(place, REVEAL, &|_| {}), None);
            for j in [2, 23] {
                assert_eq!(w.changed(place, REVEAL, &|m| name(m, w.v ^ set(&[24, j]))), end);
            }
        }
        for j in [3, 10] {
            assert_eq!(w.outside(j, &[2, 0, 0, 0, 0, 0, 0, 0], CTX, MSG).err(), end);
        }
        let mut run = w.passing();
        let block = run.committed(0);
        assert_eq!(run.coordinator.reveal(block, w.v ^ set(&[24, 2]), CTX, MSG).err(), end);
        assert!(run.whole(1).all());
    }
}

/// (C6) and the lengths of Reveal.
#[test]
fn reveal_tests_its_request() {
    for (w, places) in [
        (ramp(), vec![1, 2, 3, 4]),
        (triangle(), vec![0, 2, 3, 4]),
        (wide(), vec![5, 6]),
        (teams(), vec![0, 5]),
    ] {
        for place in places {
            let with = |change: &dyn Fn(&mut Vec<u8>)| w.changed(place, REVEAL, change);
            let (active, other) = (w.keys[0].group().d.row.active, (place + 1) % 3);
            assert_eq!([with(&|_| {}), with(&|m| m[CMS + 64 * other] ^= 1)], [None; 2]);
            for at in [0, 63] {
                let own = with(&|m| m[CMS + 64 * place + at] ^= 1);
                assert_eq!(own, (place < active).then_some(Refused));
            }
            assert_eq!(with(&|m| m.push(0)), Some(Malformed));
            assert_eq!(with(&|m| m.truncate(m.len() - 1)), Some(Malformed));
            assert_eq!(with(&|m| m.truncate(m.len() - 64)), Some(Malformed));
            assert_eq!(with(&|m| m.extend([0; 64])), Some(Malformed));
            assert_eq!(with(&|m| m.truncate(6)), Some(Malformed));
        }
    }
    for place in [1, 3] {
        let with = |len: usize| {
            let mut run = ramp().before(place, REVEAL);
            let request = run.request(place, REVEAL);
            (run.approve(place, &request, &vec![0; len], MSG).err(), run.step(place, REVEAL).err())
        };
        assert_eq!([with(255), with(256)], [(None, Some(Refused)), (Some(Refused), Some(Refused))]);
    }
}

/// One signer binds another content: another message, context, mu, V, cm or sum. Then gates do not fit covers, and
/// nobody scores.
#[test]
fn unequal_contents_stop_at_the_gates() {
    let cases: Vec<_> = [0, 2, 3, 4].into_iter().flat_map(|p| (0..6).map(move |c| (p, c))).collect();
    cases.par_iter().for_each(|&(place, case)| {
        let mut run = ramp().passing();
        let (mut s, mut each) = run.before_reveal(0);
        let (len, helps) = (each[place].len(), place % 2 == 0 && place > 0);
        match case {
            1 | 2 if helps => each[place][len - 64 * (case - 1) - (2 - case)] ^= 1,
            3 => name(&mut each[place], if place == 2 { set(&[0, 3, 4]) } else { set(&[0, 2, 3]) }),
            4 => each[place][CMS + 64] ^= 1,
            5 => each[place][len - 1 - if helps { 64 } else { 0 }] ^= 1,
            _ => {}
        }
        let mut sent = vec![Vec::new(); 5];
        for p in 0..5 {
            sent[p] = match (p == place && !helps, case) {
                (true, 1) => run.approve(p, &each[p], CTX, b"another message").unwrap(),
                (true, 2) => run.approve(p, &each[p], b"", MSG).unwrap(),
                _ => run.reveal(p, &each[p]).unwrap(),
            };
        }
        let request = run.coordinator.revealed(&mut s, &sent).unwrap();
        let end = (case > 0).then_some(Test);
        assert!((0..3).all(|p| run.at(p).score(&request, &[1; 32]).err() == end), "{place} {case}");
    });
}

/// (C7), with gates and approval keys: a keeper's sd opens only under the value of each idle signer and
/// of each approver outside. The coordinator sees this itself.
#[test]
fn score_needs_each_gate_each_approval_key_and_each_sd() {
    let with = |w: &'static World, change: &dyn Fn(&mut List), after: &dyn Fn(&mut Vec<u8>, &List), place| {
        let mut run = w.passing();
        let (mut s, each) = run.before_reveal(0);
        let mut sent = run.reveals(0, &each).unwrap();
        change(&mut sent);
        let mut request = run.coordinator.revealed(&mut s, &sent).unwrap();
        let (opened, true_request) = (run.coordinator.opened(&s), request.clone());
        after(&mut request, &sent);
        let end = run.at(place).score(&request, &[1; 32]).err();
        assert!(request != true_request || opened == end.is_none());
        end
    };
    assert_eq!(with(ramp(), &|_| {}, &|_, _| {}, 1), None);
    for m in 0..3 {
        assert_eq!(with(ramp(), &|s| s[3][32 * m..32 * m + 32].fill(0), &|_, _| {}, 1), Some(Test));
        assert_eq!(with(ramp(), &|s| s[4][32 * m + 31] ^= 1, &|_, _| {}, 1), Some(Test));
        assert_eq!(with(ramp(), &|_| {}, &|r, _| r[2 + SD * m + 47] ^= 1, 1), Some(Test));
    }
    assert_eq!(with(ramp(), &|s| s[3].rotate_left(32), &|_, _| {}, 1), Some(Test));
    assert_eq!(with(ramp(), &|s| s.swap(3, 4), &|_, _| {}, 1), Some(Test));
    // A keeper takes its own sd from the request, so its covered reply does not serve.
    for p in [1, 2] {
        let covered = |r: &mut Vec<u8>, s: &List| r[2 + SD * p..2 + SD * (p + 1)].copy_from_slice(&s[p]);
        assert_eq!(with(ramp(), &|_| {}, &covered, p), Some(Test));
    }
    assert_eq!(with(ramp(), &|_| {}, &|r, _| r[2..].rotate_left(SD), 1), Some(Test));
    assert_eq!(with(ramp(), &|_| {}, &|r, _| r.push(0), 1), Some(Malformed));
    assert_eq!(with(ramp(), &|_| {}, &|r, _| r.truncate(r.len() - 1), 1), Some(Malformed));
    // On teams: the parties 3 and 22 approve from outside, and 0, 10 and 24 are idle. The slot 5 has no cover.
    assert_eq!(with(teams(), &|_| {}, &|r, s| assert_eq!(r[2 + 5 * SD..], s[21]), 0), None);
    for (j, m) in [(3, 0), (3, 4), (22, 2), (10, 4), (0, 1), (24, 3)] {
        assert_eq!(with(teams(), &|s| s[j][32 * m + 31] ^= 1, &|_, _| {}, 5), Some(Test));
    }
    assert_eq!(with(teams(), &|s| s.swap(3, 22), &|_, _| {}, 0), Some(Test));
    assert_eq!(with(teams(), &|s| s[22].rotate_left(32), &|_, _| {}, 0), Some(Test));
    assert_eq!(with(wide(), &|_| {}, &|r, _| r[2 + 6 * SD] ^= 1, 0), Some(Test));
}

/// (A5) to (A7). The step keeps no state.
#[test]
fn approve_tests_approval_and_receivers() {
    let (w, did, kid) = (teams(), teams().keys[0].group().did, teams().keys[0].group().kid);
    let ask = |r: u64| w.outside(3, &r.to_le_bytes(), CTX, MSG);
    let keepers = set(&[1, 5, 9, 13, 17]);
    let reply = ask(keepers).unwrap();
    assert!(reply.len() == 160 && ask(keepers).unwrap() == reply);
    // One key for each receiver, by rising number, whatever the other receivers are.
    assert_eq!(ask(set(&[5, 17])).unwrap(), [&reply[32..64], &reply[128..]].concat());
    assert!(ask(1 << 24).is_ok() && ask(1).is_ok());
    for r in [0, keepers | 1 << 3, 1 << 3, keepers | 1 << 25, 1 << 63] {
        assert_eq!(ask(r), Err(Refused));
    }
    for len in [0, 7, 9] {
        assert_eq!(w.outside(3, &[2; 9][..len], CTX, MSG), Err(Malformed));
    }
    let long = |len: usize| w.outside(3, &keepers.to_le_bytes(), &vec![0; len], MSG).err();
    assert_eq!([long(255), long(256)], [None, Some(Refused)]);
    let word = |did, kid, party| Outside { did, kid, party, ctx: CTX.to_vec(), message: MSG.to_vec() };
    let on = |a: Outside| w.stores[3].approve(&keepers.to_le_bytes(), &a).err();
    let flip = |x: [u8; 64], at: usize| core::array::from_fn(|i| x[i] ^ (i == at) as u8);
    assert_eq!([on(word(did, kid, 3)), on(word(did, kid, 22))], [None, Some(Refused)]);
    for at in [0, 63] {
        assert_eq!([on(word(flip(did, at), kid, 3)), on(word(did, flip(kid, at), 3))], [Some(Refused); 2]);
    }
    // Message, context, sender and receiver each change a key. At N = T no holder approves from outside.
    let others = [
        w.outside(3, &[2, 0, 0, 0, 0, 0, 0, 0], CTX, b""),
        w.outside(3, &[2, 0, 0, 0, 0, 0, 0, 0], b"", MSG),
    ];
    assert!(others.iter().all(|x| x.as_ref().unwrap()[..] != reply[..32]));
    assert_ne!(w.outside(1, &[8, 0, 0, 0, 0, 0, 0, 0], CTX, MSG).unwrap(), reply[..32]);
    assert_eq!(ramp().outside(3, &[1, 0, 0, 0, 0, 0, 0, 0], CTX, MSG), Err(Refused));
}

/// (C8).
#[test]
fn prove_tests_the_call() {
    for (w, place) in [(ramp(), 1), (ramp(), 2), (triangle(), 0), (wide(), 6)] {
        let with = |change: &dyn Fn(&mut Vec<u8>)| w.changed(place, PROVE, change);
        let (own, other) = (4 + 2 * place, if place == 0 { 6 } else { 4 });
        assert_eq!([with(&|_| {}), with(&|m| shift(m, other, 1))], [None; 2]);
        assert_eq!(with(&|m| shift(m, own, 1)), Some(Refused));
        assert_eq!(with(&|m| shift(m, other, 1400)), Some(Refused));
        assert_eq!(with(&|m| shift(m, other, 8192 - 1400)), Some(Refused));
        assert_eq!([with(&|m| m[2] = 1), with(&|m| m[2] = 2)], [Some(Refused); 2]);
        assert_eq!(with(&|m| m[other + 1] |= 0x20), Some(Malformed));
        assert_eq!([with(&|m| m.truncate(m.len() - 1)), with(&|m| m.push(0))], [Some(Malformed); 2]);
    }
    // A block takes one call.
    let second = ramp().passing().before_prove(0, 1).unwrap().2;
    assert!(ramp().before(2, PROVE).at(2).prove(&second).is_ok());
    assert_eq!(ramp().before(2, ANSWER).at(2).prove(&second), Err(Refused));
}

#[test]
fn the_window_has_two_exact_ends() {
    let (run, w) = (ramp().passing(), ramp());
    let coin =
        common::deal_coins(&w.keys, run.coordinator.names()[0], LAYOUT, common::Source::Middle(0), &[0; 32])
            [0];
    let onto = |m: &mut [u8], at: usize, goal: u16| {
        let now = coin.wrapping_add(sum(&m[at..at + 6]));
        shift(m, at, goal.wrapping_sub(now));
    };
    let d = run.group.d;
    for (goal, end) in
        [(d.low - 1, Some(Refused)), (d.low, None), (d.high - 1, None), (d.high, Some(Refused))]
    {
        assert_eq!(w.changed(2, PROVE, &|m| onto(m, 4, goal)), end);
        for place in [1, 2, 3, 4] {
            assert_eq!(w.changed(place, ANSWER, &|m| onto(m, SCORES, goal)), end);
        }
    }
}

/// (C11) to (C13), in each role and at slots past the keepers.
#[test]
fn answer_tests_its_request() {
    let cases =
        [(ramp(), 1), (ramp(), 2), (ramp(), 3), (ramp(), 4), (triangle(), 4), (wide(), 8), (teams(), 6)];
    cases.par_iter().for_each(|&(w, place)| {
        let (run, len) = (w.passing(), proof_len(w));
        let (active, extra) = (run.group.d.row.active, run.group.d.extra);
        let with = |change: &dyn Fn(&mut [u8])| w.changed(place, ANSWER, &|m| change(m));
        let (proofs, count) = (SCORES + 2 * active, active - usize::from(place < active));
        assert_eq!(with(&|_| {}), None);
        assert_eq!([with(&|m| shift(m, SCORES, 1400)), with(&|m| m[2] = 2)], [Some(Refused); 2]);
        assert_eq!(with(&|m| m[proofs - 1] |= 0x20), Some(Malformed));
        let leaf = ENTRIES + wire::masked_len(&SIZES[..LEAF], extra) - 2;
        for first in [proofs, proofs + (count - 1) * len] {
            for at in [0, 32, ENTRIES - 1, ENTRIES, leaf] {
                assert_eq!(with(&|m| m[first + at] ^= 1), Some(Test));
            }
            let folding = first + len - 32 * FOLD;
            assert_eq!(with(&|m| second(&mut m[folding..folding + 32])), Some(Malformed));
            // The bits that fill the last byte of the entries must be zero.
            assert!(SIZES.iter().map(|&m| m as u32 + extra).sum::<u32>() % 8 != 0);
            assert_eq!(with(&|m| m[folding - 1] |= 0x80), Some(Malformed));
        }
        assert_eq!(with(&|m| m[proofs..proofs + 2 * len].rotate_left(len)), Some(Test));
        assert_eq!(with(&|m| m.copy_within(proofs..proofs + len, proofs + len)), Some(Test));
        let cut = |by: usize| w.changed(place, ANSWER, &|m| m.truncate(m.len() - by));
        assert_eq!([cut(1), cut(len), w.changed(place, ANSWER, &|m| m.push(0))], [Some(Malformed); 3]);
        // Its own call, at an active signer: another commitment hash or score.
        for at in [4, 3 + HASH, SCORES + 2 * (place % active)] {
            assert_eq!(with(&|m| m[at] ^= 1), (place < active).then_some(Refused));
        }
    });
    // The other attempt, with the own score in place and a sum in the window.
    let (w, other) = (ramp(), ramp().passing().before_prove(0, 1).unwrap().2);
    let moved = |place: usize| {
        w.changed(place, ANSWER, &|m| {
            let by = sum(&other[4..]).wrapping_sub(sum(&m[SCORES..SCORES + 6]));
            shift(m, SCORES, by);
            m[2] = 1;
        })
    };
    assert_eq!([1, 2, 3, 4].map(moved), [Some(Refused), Some(Refused), Some(Test), Some(Test)]);
    // A proof whose path leads to the root of another block of one named set.
    let (mut run, len) = (triangle().passing(), proof_len(triangle()));
    let early = run.before_answer(0).1.swap_remove(1);
    let mut request = run.before_answer(1).2.swap_remove(4);
    let at = request.len() - 2 * len;
    request[at..at + len].copy_from_slice(&early);
    assert_eq!(run.at(4).answer(&request), Err(Test));
}

/// Changes that pass a signer's own tests give it another view. Then the pads do not cancel, and no lock opens.
#[test]
fn unequal_views_open_no_lock() {
    let (len, proofs) = (proof_len(ramp()), SCORES + 6);
    let cases: [(&[usize], &(dyn Fn(&mut [u8]) + Sync)); 9] = [
        (&[], &|_| {}),
        (&[4], &|m| m[4] ^= 1),
        (&[4], &|m| shift(m, SCORES + 4, 1)),
        (&[1], &|m| shift(m, SCORES, 1)),
        (&[3], &|m| (shift(m, SCORES, 1), shift(m, SCORES + 2, 8191)).1),
        (&[3], &|m| m[proofs + len - 32] ^= 1),
        (&[2], &|m| m[proofs + len - 32 * FOLD - 9] ^= 1),
        (&[4], &|m| m[proofs + 3 * len - 32] ^= 1),
        // All but its owner get one changed proof.
        (&[1, 2, 3, 4], &|m| m[proofs + len - 64] ^= 1),
    ];
    cases.par_iter().for_each(|(places, change)| {
        let mut run = ramp().passing();
        let (s, _, mut each) = run.before_answer(0);
        places.iter().for_each(|&p| change(&mut each[p]));
        let replies = run.answers(&each).unwrap();
        let end = run.end(0, s, &replies);
        assert!(if places.is_empty() { end.signs() } else { end.none() });
    });
}

/// Less its pads on the view, each part of a signer is its weight times key plus blind times one point of the check
/// value, and these points give zero.
#[test]
fn parts_read_the_view() {
    let mut run = triangle().passing();
    let (s, _, each) = run.before_answer(0);
    let (replies, weights) = (run.answers(&each).unwrap(), seeds::lagrange(5));
    let point = |j: usize, view: &[u8; 64]| {
        let locks = run.keys[j].seeds().locks(s.view(), &[0, 1, 2]);
        let mut parts: Vec<Fe> =
            (0..3).map(|m| Reader::new(&replies[j][32 * m..]).field().unwrap()).collect();
        for l in (0..5).filter(|&l| l != j) {
            let ends = [run.order[j], run.order[l]];
            let mut pads = stream::one("pingo/pad", &run.link(ends[0], ends[1]), set(&ends), view);
            let mut pad = || if l > j { hash::field(&mut pads) } else { -hash::field(&mut pads) };
            parts.iter_mut().for_each(|x| *x = *x - pad());
        }
        let of = |m: usize| (parts[m] * weights[j].inverse() - locks.keys[m]) * locks.blinds[m].inverse();
        (of(0) == of(1) && of(1) == of(2)).then(|| of(0))
    };
    let sum = (0..5).map(|j| point(j, s.view()).unwrap() * weights[j]).fold(Fe::ZERO, |a, b| a + b);
    assert!(sum == Fe::ZERO && point(4, s.view()) != Some(Fe::ZERO) && point(4, s.content()).is_none());
}

/// Less its masks on the view, its lock and c times its share, the response of an active helper is a short nonce.
#[test]
fn responses_read_the_view() {
    let mut run = triangle().passing();
    let (s, _, each) = run.before_answer(0);
    let (reply, key) = (run.at(0).answer(&each[0]).unwrap(), &run.keys[0]);
    let largest = |view: &[u8; 64], locked: bool| {
        let values = wire::unpack(&reply[96..], 23, 1280).unwrap();
        let mut z: Vec<[u32; 256]> = values.chunks(256).map(|p| p.try_into().unwrap()).collect();
        for l in [3, 4] {
            names::shift(&mut stream::one("pingo/mask", &key.links()[l], set(&[0, l]), view), false, &mut z);
        }
        if locked {
            names::shift(&mut names::lock(s.view(), 0, &run.lock_keys(0, s.view())[0]), false, &mut z);
        }
        let (c, share) = (names::challenge(&each[0][4..4 + HASH]).0, &key.turns()[0].as_ref().unwrap().share);
        (0..5).for_each(|l| ring::sub_assign(&mut z[l], &ring::multiply(&c, &share[l])));
        ring::vector_norm(&z, 5)
    };
    assert!(largest(s.view(), true) < 1 << 19);
    assert!(largest(s.content(), true) > 1 << 21 && largest(s.view(), false) > 1 << 21);
}

#[test]
fn a_shifted_or_missing_part_keeps_its_lock_shut() {
    let with = |change: &dyn Fn(&mut List)| {
        let mut run = ramp().passing();
        let (s, _, each) = run.before_answer(0);
        let mut replies = run.answers(&each).unwrap();
        change(&mut replies);
        let end = run.end(0, s, &replies);
        (end.opened, end.signature.is_some())
    };
    assert_eq!(with(&|_| {}), (vec![true; 3], true));
    assert_eq!(with(&|r| r[4][32] ^= 1), (vec![true, false, true], false));
    assert_eq!(with(&|r| r[4].fill(0)), (vec![false; 3], false));
    assert_eq!(with(&|r| r[2][..96].rotate_left(32)), (vec![false; 3], false));
    assert_eq!(with(&|r| r[2][200] ^= 0x10), (vec![true; 3], false));
}

/// Void rotations, a slip in a score and a long entry come from module lab: (C8) to (C10) and (C13).
#[cfg(feature = "lab")]
#[test]
fn void_rotations_and_false_entries_are_refused() {
    use glaze_helped::Abort::Own;
    use glaze_helped::lab::Cheat;
    let with = |place: usize, step: usize, cheat: Cheat| {
        let mut run = triangle().passing();
        run.at(place).cheat(cheat);
        run.steps_of(place).into_iter().filter(|&s| s < step).for_each(|s| drop(run.step(place, s).unwrap()));
        run
    };
    let void = |k, party| Cheat { void: Some((0, k, party)), ..Cheat::default() };
    // Party 3 has place 1. It sends zero for its void attempt, and refuses a call whose sum lies in the window.
    let sent = with(1, PROVE - 1, void(0, 3)).step(1, PROVE - 1).unwrap();
    assert!(sent[..2] == [0, 0] && sent[2..] != [0, 0]);
    let mut call = triangle().script().prove.clone();
    let own = sum(&call[6..8]);
    shift(&mut call, 4, own);
    call[6..8].fill(0);
    assert_eq!(with(1, PROVE, void(0, 3)).at(1).prove(&call), Err(Refused));
    for (cheat, end) in [(void(0, 3), Some(Test)), (void(1, 3), None), (void(0, 1), None)] {
        for place in [0, 3, 4] {
            assert_eq!(with(place, ANSWER, cheat.clone()).step(place, ANSWER).err(), end);
        }
    }
    let slip = |by: i64| {
        let (mut run, mut call) =
            (with(0, PROVE, Cheat { slip: by, ..Cheat::default() }), triangle().script().prove.clone());
        shift(&mut call, 4, by as u16);
        run.at(0).prove(&call).err()
    };
    assert_eq!([slip(0), slip(3)], [None, Some(Own)]);
    assert_eq!(with(0, PROVE, Cheat { long_entry: true, ..Cheat::default() }).step(0, PROVE), Err(Own));
}

#[test]
fn work_ahead_changes_no_message_and_a_closed_block_is_used_up() {
    let replies = |ahead: bool| {
        let mut run = ramp().passing();
        assert!(!ahead || (0..5).all(|p| run.at(p).ahead(1).is_ok()));
        let each = run.before_answer(1).2;
        run.answers(&each).unwrap()
    };
    assert_eq!(replies(false), replies(true));
    for place in 0..5 {
        for step in ramp().passing().steps_of(place) {
            let mut run = ramp().before(place, step);
            assert!(run.at(place).ahead(0).is_ok());
            assert_eq!([run.at(place).ahead(0), run.at(place).ahead(2)], [Err(Refused); 2]);
            run.at(place).close(1);
            run.at(place).close(2);
            assert!(run.step(place, step).is_ok());
            let mut run = ramp().before(place, step);
            run.at(place).close(0);
            assert_eq!((run.step(place, step).err(), run.at(place).ahead(0)), (Some(Refused), Err(Refused)));
        }
    }
}

/// Lists and replies that are short or long and steps out of order give the coordinator a refusal and no panic.
#[test]
fn the_coordinator_tests_counts_and_ends() {
    let changed = |list: &List, at: usize| {
        let mut out = [list.clone(), list.clone(), list.clone(), list.clone()];
        out[0].pop();
        out[1][at].push(0);
        out[2][at].pop();
        out[3].push(list[at].clone());
        out
    };
    let mut run = ramp().passing();
    let sent = run.commits(0);
    assert!(changed(&sent, 2).iter().all(|x| run.coordinator.committed(0, x).err() == Some(Malformed)));
    assert_eq!(run.coordinator.committed(2, &sent).err(), Some(Refused));
    let reveal = |v: u64, ctx: &[u8]| {
        run.coordinator.reveal(run.coordinator.committed(0, &sent).unwrap(), v, ctx, MSG)
    };
    let ends = [reveal(0b11, CTX).err(), reveal(0b100011, CTX).err(), reveal(run.v, &[0; 256]).err()];
    assert_eq!(ends, [Some(Refused); 3]);
    let (mut s, each) = reveal(run.v, CTX).unwrap();
    assert!(!run.coordinator.opened(&s));
    let sent = run.reveals(0, &each).unwrap();
    assert_eq!(run.coordinator.scored(&mut s, &vec![vec![0; 4]; 3]).err(), Some(Refused));
    for at in [2, 3, 4] {
        assert!(
            changed(&sent, at).iter().all(|x| run.coordinator.revealed(&mut s, x).err() == Some(Malformed))
        );
    }
    let request = run.coordinator.revealed(&mut s, &sent).unwrap();
    let sent = run.scores(0, &request).unwrap();
    assert_eq!(run.coordinator.proved(&mut s, &vec![vec![0; proof_len(ramp())]; 3]).err(), Some(Refused));
    for x in changed(&sent, 2) {
        assert_eq!(run.coordinator.scored(&mut s, &x).err(), Some(Malformed));
        assert_eq!(run.coordinator.passing(&s, &x).err(), Some(Malformed));
    }
    assert_eq!(run.coordinator.passing(&s, &sent), Ok(2));
    let request = run.coordinator.scored(&mut s, &sent).unwrap().unwrap().1;
    let proofs = run.proofs(0, &request).unwrap();
    assert!(changed(&proofs, 2).iter().all(|x| run.coordinator.proved(&mut s, x).err() == Some(Malformed)));
    let each = run.coordinator.proved(&mut s, &proofs).unwrap();
    let sent = run.answers(&each).unwrap();
    let answered = |x: &List| {
        let mut run = ramp().passing();
        let s = run.before_answer(0).0;
        run.coordinator.answered(s, x).err()
    };
    assert_eq!(answered(&sent), None);
    for at in [2, 4] {
        assert!(changed(&sent, at).iter().all(|x| answered(x) == Some(Malformed)));
    }
    for (value, end) in [(ring::Q - 1, None), (ring::Q, Some(Malformed))] {
        let mut x = sent.clone();
        x[2][96..99].copy_from_slice(&value.to_le_bytes()[..3]);
        assert_eq!(answered(&x), end);
    }
    let mut x = sent.clone();
    second(&mut x[4][..32]);
    assert_eq!(answered(&x), Some(Malformed));
    let mut run = ramp().passing();
    let s = run.before_score(0).0;
    assert_eq!(run.coordinator.answered(s, &sent).err(), Some(Refused));
}

/// A block or session of another pool is refused at each step of the coordinator, and so is a place past the signers.
#[test]
fn the_coordinator_serves_blocks_of_its_own_pool() {
    let (mut run, other) = (ramp().passing(), ramp().tossed(&|_, _| {}).0);
    let sent = run.commits(0);
    let block = || run.coordinator.committed(0, &sent).unwrap();
    assert_eq!(other.reveal(block(), run.v, CTX, MSG).err(), Some(Refused));
    let (mut s, each) = run.coordinator.reveal(block(), run.v, CTX, MSG).unwrap();
    let sent = run.reveals(0, &each).unwrap();
    assert_eq!(other.revealed(&mut s, &sent).err(), Some(Refused));
    let request = run.coordinator.revealed(&mut s, &sent).unwrap();
    assert!(run.coordinator.opened(&s) && !other.opened(&s));
    let sent = run.scores(0, &request).unwrap();
    assert_eq!((other.passing(&s, &sent), other.scored(&mut s, &sent)), (Err(Refused), Err(Refused)));
    let request = run.coordinator.scored(&mut s, &sent).unwrap().unwrap().1;
    let proofs = run.proofs(0, &request).unwrap();
    assert_eq!(other.proved(&mut s, &proofs).err(), Some(Refused));
    let each = run.coordinator.proved(&mut s, &proofs).unwrap();
    let replies = run.answers(&each).unwrap();
    assert_eq!(other.answered(s, &replies), Err(Refused));
    assert_eq!(
        [run.group.slot(0, 2), run.group.slot(0, 5), run.group.slot(0, usize::MAX)],
        [Some(2), None, None]
    );
}
