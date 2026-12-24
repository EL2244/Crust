//! What the steps leave on the stack. After each step the test reads the stack of its own thread through
//! /proc/self/mem.
#![cfg(target_os = "linux")]
mod common;
#[path = "common/stack.rs"]
mod stack;

use common::{grouped, mixed, set_up, share};
use harness::Meter;
use harness::seed::Seeds;
use kem::Set::MlKem1024;
use large_engine::base::{Ring, Wide};
use large_engine::keys::{Keys, Request, Salt};
use large_engine::list::{self, Part};
use large_engine::points::Terms;
use large_engine::relay::Relay;
use large_engine::run::Run;
use large_engine::setup::{self, Setup};
use large_engine::{groups, hash};
use stack::{FEW, deep, dump, left};
use std::collections::HashSet;
use std::hint::black_box;
use zeroize::Zeroizing;

const SEEDS: Seeds = Seeds::Fixed("stack");

#[test]
fn the_steps_of_a_batch_wipe_their_stack() {
    deep(|| steps(0));
    deep(|| steps(1));
}

#[test]
fn so_do_those_on_keys_of_three_and_on_a_part() {
    deep(|| steps(2));
    deep(|| steps(3));
}

/// On a program with each kind of place, with wide wires, on keys of three, or by values on a part.
fn steps(form: usize) {
    let t = [Terms::most(5, 1), Terms::new(8, 1, 3)][form / 2];
    let (mut keys, (mut plan, mut inputs, _)) =
        (set_up(&mut Meter::new(t.n), &t, SEEDS).unwrap(), mixed(&t, form == 2, SEEDS));
    match form {
        1 => (plan, inputs) = common::wide(&t),
        2 => keys = grouped(&mut Meter::new(t.n), &keys, SEEDS).unwrap(),
        3 => (keys, plan, inputs) = common::by_values(&keys),
        _ => {}
    }
    let t = keys[0].terms();
    let salts: Vec<_> = keys.iter().map(|k| Salt::draw(k, &[3; 64], &SEEDS.get("salt", k.me(), 0))).collect();
    let names = salts.iter().map(Salt::bytes).collect();
    let request = Request { kid: [3; 64], setup: keys[0].name(), body: Vec::new(), salts: names };
    let (mut runs, mut sent, mut most) = (Vec::with_capacity(t.n), vec![Vec::new(); t.n], 0);
    for (j, x) in salts.into_iter().zip(inputs).enumerate() {
        let (mut x, fresh, mut run) = (Some(x), SEEDS.get("own", j, 0), Box::new(None));
        let mut start = || {
            let (salt, inputs) = x.take().unwrap();
            *run = Run::start(&keys[j], plan.clone(), &request, salt, inputs, &fresh).ok();
        };
        // The moves of salt and run leave public names and pointers.
        assert!(left(&mut start) <= 12 * FEW);
        let (run, out) = run.unwrap();
        runs.push(run);
        sent[j] = out;
    }
    let mut relay = Relay::new(plan.clone(), &request).unwrap();
    while !relay.ended() {
        let replies = relay.round(&sent).unwrap();
        for j in 0..t.n {
            let fresh = SEEDS.get("note", j, 0);
            let mut step =
                || sent[j] = runs[j].step(&keys[j], &replies[j], &fresh).unwrap().unwrap_or_default();
            if j == 0 { most = most.max(left(&mut step)) } else { step() }
        }
    }
    assert!(most <= FEW, "a step leaves {most} bytes");
    assert!(left(&mut || drop(keys[0].layer(&[1; 64]))) <= FEW);
    let fresh: [u8; 64] = SEEDS.get("salt", 0, 1);
    assert!(!shows(&dump(&mut || _ = black_box(Salt::draw(&keys[0], &[3; 64], &fresh).bytes())), &fresh));
    // The control: a call with no wipe leaves more.
    assert!(left(&mut || _ = black_box(&mut [7u8; 1 << 10])) > 2 * FEW);
}

#[test]
fn the_set_up_leaves_no_key() {
    deep(|| {
        let t = Terms::most(5, 1);
        let secret: Vec<[u8; 64]> = (0..t.n).map(|j| SEEDS.get("kem", j, 0)).collect();
        let kems: Vec<_> = secret.iter().map(setup::kem_key).collect();
        let fresh: Vec<[u8; 64]> = (0..t.n).map(|j| SEEDS.get("fresh", j, 0)).collect();
        let start = |j: usize| Setup::new(&t, j, &kems, &secret[j], &fresh[j]).unwrap();
        let (states, mut sent): (Vec<_>, Vec<_>) = (0..t.n).map(start).unzip();
        let (mut states, mut dumps): (Vec<_>, _) =
            (states.into_iter().map(Some).collect(), vec![dump(&mut || drop(start(0)))]);
        let mut words =
            Vec::from_iter([&secret[0], &fresh[0]].iter().flat_map(|x| x.chunks(32)).map(<[u8]>::to_vec));
        let name = hash::digest("large-engine/setup-name", &[&t.encode(), &kems.concat(), &sent.concat()]);
        for round in 1..setup::ROUNDS {
            let replies = setup::relay(&t, round, &sent).unwrap();
            for j in 0..t.n {
                let stack = dump(&mut || {
                    let (state, out) = states[j].take().unwrap().step(&replies[j]).unwrap();
                    (states[j], sent[j]) = (Some(state), out);
                });
                dumps.extend((j == 0).then_some(stack));
            }
            for l in (1..t.n).filter(|_| round == 1) {
                let mut coins = [0; 32];
                hash::oracle("large-engine/setup-coins", &[&secret[0], &fresh[0], &name, &[0, l as u8]])
                    .squeeze(&mut coins);
                let own =
                    kem::decapsulate(MlKem1024, &secret[l], &sent[0][1568 * (l - 1)..1568 * l]).unwrap();
                assert_eq!(*kem::encapsulate(MlKem1024, &kems[l], &coins).unwrap().1, *own);
                words.extend([coins.to_vec(), own.to_vec()]);
            }
            if round == 2 {
                words.extend((1..t.n).map(|l| {
                    kem::decapsulate(MlKem1024, &secret[0], &replies[0][1568 * (l - 1)..1568 * l])
                        .unwrap()
                        .to_vec()
                }));
                words.extend((1..t.n).map(|l| sent[l][..32].to_vec()));
            }
        }
        let (reply, mut keys) = (setup::relay(&t, setup::ROUNDS, &sent).unwrap(), None);
        dumps.push(dump(&mut || keys = states[0].take().unwrap().finish(&reply[0]).ok()));
        words.extend(keys.unwrap().encode()[164..292].chunks(32).map(<[u8]>::to_vec));
        for (i, d) in dumps.iter().enumerate() {
            let found = d[d.len() - (1 << 19)..].windows(32).find_map(|x| words.iter().position(|w| w == x));
            assert_eq!(found, None, "call {i}");
        }
        // The control: a planted word is found.
        let d = dump(&mut || _ = black_box(&mut <[u8; 32]>::try_from(&words[5][..]).unwrap()));
        assert!(d[d.len() - (1 << 19)..].windows(32).any(|x| x == words[5]));
    });
}

/// Whether eight bytes in a row of one of these keys stand in the stack.
fn shows(stack: &[u8], keys: &[u8]) -> bool {
    let words: HashSet<_> = keys.chunks(32).filter(|x| *x != [0; 32]).flat_map(|x| x.windows(8)).collect();
    stack[stack.len() - (1 << 19)..].windows(8).any(|x| words.contains(x))
}

#[test]
fn keys_of_three_stores_and_parts_leave_no_key() {
    deep(|| {
        let t = Terms::most(5, 1);
        let pairs = set_up(&mut Meter::new(t.n), &t, SEEDS).unwrap();
        let fresh: Vec<[u8; 64]> = (0..t.n).map(|j| SEEDS.get("groups", j, 0)).collect();
        let start = |j: usize| groups::Setup::new(&pairs[j], &fresh[j]).unwrap();
        let (states, mut sent): (Vec<_>, Vec<_>) = (0..t.n).map(start).unzip();
        let (mut states, mut dumps): (Vec<_>, _) =
            (states.into_iter().map(Some).collect(), vec![dump(&mut || drop(start(1)))]);
        for round in 1..groups::ROUNDS {
            let replies = groups::relay(&t, round, &sent).unwrap();
            for j in 0..t.n {
                let stack = dump(&mut || {
                    let (state, out) = states[j].take().unwrap().step(&replies[j]).unwrap();
                    (states[j], sent[j]) = (Some(state), out);
                });
                dumps.extend((j == 1).then_some(stack));
            }
        }
        let (reply, mut keys) = (groups::relay(&t, groups::ROUNDS, &sent).unwrap(), None);
        dumps.push(dump(&mut || keys = states[1].take().unwrap().finish(&reply[1]).ok()));
        let (keys, part) = (keys.unwrap(), t.among(&[0, 1, 3, 4], 1));
        let stored = keys.encode();
        dumps.push(dump(&mut || drop(keys.encode())));
        dumps.push(dump(&mut || assert!(Keys::decode(&stored).is_ok())));
        dumps.push(dump(&mut || assert!(keys.among(&part).is_some())));
        // Keys by value leave their public terms and names.
        assert!(left(&mut || drop(start(1))) <= 6 * FEW);
        assert!(left(&mut || assert!(Keys::decode(&stored).is_ok())) <= 3 * FEW);
        assert!(left(&mut || assert!(keys.among(&part).is_some())) <= 3 * FEW / 2);
        // Fresh bytes, keys and the digest of the store.
        let words = [&fresh[1], &stored[132..]].concat();
        for (i, d) in dumps.iter().enumerate() {
            assert!(!shows(d, &words), "call {i}");
        }
        // The control: a planted key is found.
        let key = &stored[132 + 32 * t.n..][..32];
        assert!(shows(&dump(&mut || _ = black_box(&mut <[u8; 32]>::try_from(key).unwrap())), &words));
    });
}

#[test]
fn lists_wipe_their_stack() {
    deep(|| {
        let t = Terms::most(5, 1);
        let (keys, parts) = (
            set_up(&mut Meter::new(t.n), &t, SEEDS).unwrap(),
            [Part { ring: Ring::Wide, count: 9, degree: t.degree() }],
        );
        let own: Vec<_> = share::<Wide>(&t, &[(1..10).collect()], 1).into_iter().map(|x| [x]).collect();
        let send = |j: usize| list::send(&keys[j], &[1; 64], &own[j], 0);
        let replies = list::relay(&t, &parts, &(0..t.n).map(send).collect::<Vec<_>>()).unwrap().0;
        let take = || list::take(&keys[0], &[1; 64], (&parts, &own[0]), &replies[0], 0).ok();
        // The results are freed after the count, so that the frames of the allocator stay out of it.
        let (mut sent, mut taken) = (None, None);
        assert!(left(&mut || sent = Some(send(0))) <= FEW && left(&mut || taken = take()) <= FEW);
        assert!(sent.is_some() && taken.is_some());
    });
}

/// The bytes that each call of holder 1 leaves, from the start to the end of a set-up among five.
fn played<S>(
    start: impl Fn(usize) -> (S, Vec<u8>),
    relay: impl Fn(usize, &[Vec<u8>]) -> Vec<Vec<u8>>,
    step: impl Fn(S, &[u8]) -> (S, Vec<u8>),
    finish: impl Fn(S, &[u8]) -> Keys,
) -> Vec<usize> {
    let mut out = vec![left(&mut || drop(start(1)))];
    let (mut states, mut sent): (Vec<_>, Vec<_>) = (0..5).map(start).map(|x| (Some(x.0), x.1)).unzip();
    for round in 1..setup::ROUNDS {
        for (j, reply) in relay(round, &sent).iter().enumerate() {
            let bytes = left(&mut || {
                let next = step(states[j].take().unwrap(), reply);
                (states[j], sent[j]) = (Some(next.0), next.1);
            });
            out.extend((j == 1).then_some(bytes));
        }
    }
    let reply = relay(setup::ROUNDS, &sent).swap_remove(1);
    out.push(left(&mut || drop(finish(states[1].take().unwrap(), &reply))));
    out
}

/// States by value leave their public terms, names and pointers.
#[test]
fn set_ups_stores_and_salts_wipe_their_frames() {
    deep(|| {
        let t = Terms::most(5, 1);
        let secret: Vec<[u8; 64]> = (0..t.n).map(|j| SEEDS.get("kem", j, 0)).collect();
        let (kems, pairs): (Vec<_>, _) =
            (secret.iter().map(setup::kem_key).collect(), set_up(&mut Meter::new(t.n), &t, SEEDS).unwrap());
        let mut all = played(
            |j| Setup::new(&t, j, &kems, &secret[j], &[7; 64]).unwrap(),
            |round, sent| setup::relay(&t, round, sent).unwrap(),
            |s, b| s.step(b).unwrap(),
            |s, b| s.finish(b).unwrap(),
        );
        all.extend(played(
            |j| groups::Setup::new(&pairs[j], &[7; 64]).unwrap(),
            |round, sent| groups::relay(&t, round, sent).unwrap(),
            |s, b| s.step(b).unwrap(),
            |s, b| s.finish(b).unwrap(),
        ));
        all.push(left(&mut || drop(pairs[1].encode())));
        all.push(left(&mut || _ = black_box(Salt::draw(&pairs[1], &[3; 64], &[7; 64]).bytes())));
        let most = [6, 9, 9, 9, 6, 9, 9, 9, 1, 2].map(|x| x * FEW);
        assert!(all.iter().zip(most).all(|(left, most)| *left <= most), "{all:?}");
    });
}

/// The depth of the lowest byte other than zero in the first 2 kB, which lie within a wipe of 4 kB.
fn reach(call: &mut dyn FnMut()) -> usize {
    let stack = dump(call);
    (1 << 11) - stack[stack.len() - (1 << 11)..].iter().position(|&x| x != 0).unwrap()
}

#[inline(never)]
fn bare<const N: usize>() -> Zeroizing<Vec<u8>> {
    ct::wiped!(N, { Zeroizing::new(black_box(&mut [7; 1 << 8]).to_vec()) })
}

/// Beside a call that does nothing but wipe, a store leaves no deeper frame.
#[test]
fn a_store_leaves_the_frames_of_its_wipe_alone() {
    deep(|| {
        let t = Terms::most(5, 1);
        let keys = set_up(&mut Meter::new(t.n), &t, SEEDS).unwrap();
        // The results are freed after the reads, so that the frames of the allocator stay out of them.
        let mut kept = [None, None, None];
        let wiped = reach(&mut || kept[0] = Some(bare::<{ 1 << 12 }>()));
        let stored = reach(&mut || kept[1] = Some(keys[1].encode()));
        assert!(stored <= wiped + 96, "{stored} {wiped}");
        assert!(reach(&mut || kept[2] = Some(bare::<0>())) > wiped + 96, "the control is found");
    });
}
