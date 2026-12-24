//! What the calls of a holder and of the dealer leave on the stack.
#![cfg(target_os = "linux")]
mod common;
#[path = "../../large-engine/tests/common/stack.rs"]
mod stack;

use common::{World, recorded, set_up};
use frazil_large::coordinator::Turn;
use frazil_large::items::{LOAD, Order};
use frazil_large::key::{GROUP_BYTES, Share};
use frazil_large::keygen::{Host, Keygen};
use frazil_large::profile::Profile;
use frazil_large::{Approval, Party, dealer};
use harness::{Meter, seed::Seeds};
use large_engine::hash;
use large_engine::keys::Keys;
use stack::{FEW, deep, dump, left};
use std::hint::black_box;

const SEEDS: Seeds = Seeds::Run(3);

/// One round of calls. It gives the answers, and notes in most what the call of the first party leaves.
fn round<S>(states: &mut [S], most: &mut usize, call: &dyn Fn(usize, &mut S) -> Vec<u8>) -> Vec<Vec<u8>> {
    let mut out = vec![Vec::new(); states.len()];
    *most = left(&mut || out[0] = call(0, &mut states[0])).max(*most);
    (1..states.len()).for_each(|j| out[j] = call(j, &mut states[j]));
    out
}

/// The bytes of the stack that differ after calls 0 and 1, which run on other secrets. Copies of known, words
/// from 2^46 to 2^48 at any byte, and bytes among 0, 1, 0xa5 and 0xff do not count if both calls leave one,
/// secret or not. Calls 2 and 3 repeat the secrets, and a byte must repeat too, since allocator sizes vary.
fn apart(calls: usize, known: [&[u8]; 2], call: &mut dyn FnMut(usize)) -> usize {
    let all: Vec<_> = (0..calls).map(|i| dump(&mut || call(i))).collect();
    let (a, b, c, d) = (&all[0], &all[1], &all[2 % calls], &all[3 % calls]);
    let address = |x: &[u8]| (1..4).contains(&(u64::from_le_bytes(x.try_into().unwrap()) >> 46));
    let plain = |x: u8| [0, 1, 0xa5, 0xff].contains(&x);
    let counts = |i: usize| a[i] != b[i] && a[i] == c[i] && b[i] == d[i] && !(plain(a[i]) && plain(b[i]));
    let mut other: Vec<bool> = (0..a.len()).map(counts).collect();
    for (i, (x, y)) in a.windows(8).zip(b.windows(8)).enumerate().filter(|(_, (x, y))| x != y) {
        let copies = known[0].windows(8).zip(known[1].windows(8)).any(|both| both == (x, y));
        if copies || (address(x) && address(y)) {
            other[i..i + 8].fill(false);
        }
    }
    other.iter().filter(|x| **x).count()
}

/// Room for the results of four calls.
fn four<T>() -> Vec<Option<T>> {
    (0..4).map(|_| None).collect()
}

/// The bytes with a new digest at their end.
fn ended(label: &str, mut b: Vec<u8>) -> Vec<u8> {
    let at = b.len() - 64;
    let end = hash::digest(label, &[&b[..at]]);
    b[at..].copy_from_slice(&end);
    b
}

/// Each call runs on two sets of pair keys, points and fresh bytes under one group.
#[test]
fn calls_on_keys_and_shares_leave_no_secret_on_the_stack() {
    deep(|| {
        let p = Profile::row(5, 7, 2).unwrap();
        let (keys, holders) = recorded(&mut Meter::new(7), &p, SEEDS);
        let strings =
            (1..).find_map(|run| dealer::deal(&p, &p.terms, &keys[0].name(), &[run; 64]).ok()).unwrap();
        let changed = keys[0].encode().iter().enumerate().map(|(i, b)| b ^ (i >= 132) as u8).collect();
        let keys = [keys[0].clone(), Keys::decode(&ended("large-engine/keys", changed)).unwrap()];
        let moved = [&strings[0][..GROUP_BYTES + 1], &strings[1][GROUP_BYTES + 1..]].concat();
        let strings = [strings[0].to_vec(), ended("frazil-large/string", moved)];
        let fresh: Vec<([u8; 32], [u8; 64])> =
            (0..2).map(|i| (SEEDS.get("a", i, 0), SEEDS.get("b", i, 0))).collect();
        let (none, mut shares, mut stored) = ([&[][..]; 2], four(), four());
        let take =
            |i: usize| dealer::take((&p, &holders, &keys[i], &[3; 64]), &[], &strings[i], &fresh[i].0).ok();
        let mut most = vec![apart(4, none, &mut |i| shares[i] = take(i % 2))];
        let shares: Vec<Share> = shares.into_iter().flatten().collect();
        most.push(apart(4, none, &mut |i| stored[i] = Some(shares[i].encode())));
        most.push(apart(4, none, &mut |i| assert!(shares[i].fits(&keys[i % 2]))));
        let (mut loaded, mut parties, mut begun) = (four(), four(), four());
        most.push(apart(4, none, &mut |i| loaded[i] = Share::decode(stored[i].as_ref().unwrap()).ok()));
        let mut both: Vec<_> =
            loaded.into_iter().zip(keys.iter().cycle()).map(|(x, k)| x.map(|x| (x, k.clone()))).collect();
        most.push(apart(4, none, &mut |i| {
            parties[i] = both[i].take().and_then(|x| Party::new(x.0, x.1).ok())
        }));
        let start = |i: usize| Keygen::new(&p, &holders, &keys[i], &fresh[i].1).unwrap();
        let salts = [start(0).1, start(1).1];
        most.push(apart(4, [&salts[0], &salts[1]], &mut |i| begun[i] = Some(start(i % 2))));
        assert!(
            parties.iter().all(Option::is_some) && most.iter().all(|x| *x < 16),
            "they differ in {most:?}"
        );
        // The control: a key that is left shows.
        assert!(apart(4, none, &mut |i| _ = black_box(&mut fresh[i % 2].0.clone())) > 24);
    });
}

/// The zeros with which a call ends the part of the stack that it wrote.
fn zeros(f: &mut dyn FnMut()) -> usize {
    dump(f).iter().skip_while(|b| **b == 0xa5).skip(FEW).take_while(|b| **b == 0).count() + 2 * FEW
}

/// The wipe of each of these calls reaches below all of its frames, with the depth that it names.
#[test]
fn stores_and_starts_wipe_their_frames() {
    deep(|| {
        let p = Profile::row(5, 7, 2).unwrap();
        let (keys, kems) = recorded(&mut Meter::new(7), &p, SEEDS);
        let (share, fresh) = (common::dealt(&p, &kems, &keys, SEEDS).swap_remove(0), SEEDS.get("a", 0, 0));
        let (mut stored, mut loaded, mut begun, mut party) =
            (None, Box::new(None), Box::new(None), Box::new(None));
        let mut all = vec![zeros(&mut || stored = Some(share.encode()))];
        all.push(zeros(&mut || *loaded = Share::decode(stored.as_ref().unwrap()).ok()));
        all.push(zeros(&mut || *begun = Keygen::new(&p, &kems, &keys[0], &fresh).ok()));
        let mut both = loaded.take().map(|x| (x, keys[0].clone()));
        all.push(zeros(&mut || *party = both.take().and_then(|x| Party::new(x.0, x.1).ok())));
        let deal = |run: u8| dealer::deal(&p, &p.terms, &keys[0].name(), &[run; 64]).ok();
        let (strings, mut taken) = ((1..).find_map(deal).unwrap(), Box::new(None));
        let own = SEEDS.get("b", 0, 0);
        let take = || dealer::take((&p, &kems, &keys[0], &[3; 64]), &[], &strings[0], &own).ok();
        all.push(zeros(&mut || *taken = take()));
        assert!(begun.is_some() && party.is_some() && taken.is_some());
        assert!(all.iter().zip([16, 18, 19, 17, 18]).all(|(x, depth)| *x >= 1 << depth), "{all:?}");
    });
}

#[test]
fn the_dealer_wipes_its_stack() {
    deep(|| {
        let p = Profile::row(5, 7, 2).unwrap();
        let deal = |run: u8| dealer::deal(&p, &p.terms, &[1; 64], &[run; 64]);
        let (run, mut strings) = ((1..).find(|&run| deal(run).is_ok()).unwrap(), None);
        let most = left(&mut || strings = deal(run).ok());
        assert!(most <= FEW, "the deal leaves {most} bytes");
    });
}

#[test]
fn key_generation_wipes_its_stack() {
    deep(|| {
        let p = Profile::row(5, 7, 2).unwrap();
        let (keys, mut most) = (set_up(&mut Meter::new(7), &p, SEEDS), 0);
        let start = |j: usize| {
            Keygen::new(&p, &common::record(&p, SEEDS), &keys[j], &SEEDS.get("keygen", j, 0)).unwrap()
        };
        let (mut states, mut sent): (Vec<_>, Vec<_>) = (0..7).map(start).unzip();
        let mut host = Host::new(&p, &keys[0].name()).unwrap();
        for r in 0.. {
            let replies = host.round(&sent).unwrap();
            if states[0].waits_for_end() {
                // Two holders end on one group. The wipe of this call covers the frames of the allocator.
                let (mut last, mut shares): (Vec<_>, _) = (states.drain(..2).map(Some).collect(), four());
                let own: Vec<[u8; 32]> = (0..2).map(|j| SEEDS.get("own", j, 0)).collect();
                let gap = apart(2, [&[]; 2], &mut |j| {
                    shares[j] = last[j].take().unwrap().finish(&keys[j], &[], &replies[j], &own[j]).ok()
                });
                assert!(
                    shares[0].is_some() && shares[1].is_some() && gap < 16,
                    "the ends differ in {gap} bytes"
                );
                break;
            }
            let step =
                |j: usize, s: &mut Keygen| s.step(&keys[j], &replies[j], &SEEDS.get("keys", j, r)).unwrap();
            sent = round(&mut states, &mut most, &step);
        }
        assert!(most <= FEW, "a step leaves {most} bytes");
    });
}

#[test]
fn batches_commit_and_lists_wipe_their_stack() {
    deep(|| prepare_and_sign(false));
    deep(|| prepare_and_sign(true));
}

fn prepare_and_sign(absent: bool) {
    let p = Profile { absent, ..Profile::row(5, 7, 2).unwrap().chained() };
    let (mut w, mut most) = (World::dealt(&mut Meter::new(7), &p, SEEDS), 0);
    w.coordinator.reschedule(2, 1).unwrap();
    if absent {
        w.coordinator.seat(&[0, 1, 2, 3, 4, 5, 6], 1).unwrap();
    }
    let orders =
        [LOAD, Order { kits: true, count: 8, short: false }, Order { kits: false, count: 8, short: true }];
    for (number, order) in orders.into_iter().enumerate().skip(!absent as usize) {
        let (asks, number, kits) = (w.coordinator.ask(), number as u64, !order.attempts());
        let salt = |j: usize, x: &mut Party| x.salt(&SEEDS.get("salt", j, number), &asks[j]).unwrap();
        let salts = round(&mut w.parties, &mut most, &salt);
        let request = w.coordinator.request(&order, &salts).unwrap();
        let join = |j: usize, x: &mut Party| x.join(&SEEDS.get("join", j, number), &request).unwrap();
        let mut sent = round(&mut w.parties, &mut most, &join);
        for r in 0.. {
            let (replies, last) = w.coordinator.batch(&sent).unwrap();
            let step = |j: usize, x: &mut Party| {
                x.step(&SEEDS.get("step", j, number << 16 | r), &replies[j]).unwrap()
            };
            sent = round(&mut w.parties, &mut most, &step);
            if last {
                break;
            }
        }
        let shown = w.coordinator.committed(&sent).unwrap();
        w.parties.iter_mut().filter(|_| !kits).for_each(|x| x.take(&shown).unwrap());
    }
    assert!(most <= FEW, "a call leaves {most} bytes");
    let (ids, group) = (w.signers(0), w.parties[0].group().clone());
    let mut turn = w.coordinator.begin(&ids, b"", b"m").unwrap();
    while let Turn::List(entries) | Turn::Step(entries) = &turn {
        let list = matches!(turn, Turn::List(_));
        let answer = |j: usize, x: &mut Party| {
            x.sign(Approval::new(&group, &ids, b"", b"m").filter(|_| list), &entries[j]).unwrap()
        };
        let answers = round(&mut w.parties[..5], &mut most, &answer);
        turn = w.coordinator.round(&answers).unwrap();
    }
    // The moves of an approval leave its public digests.
    assert!(matches!(turn, Turn::Signed(_)) && most <= 4 * FEW, "a call leaves {most} bytes");
}
