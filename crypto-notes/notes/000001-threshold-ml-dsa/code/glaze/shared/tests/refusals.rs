//! Tests of the steps refuse a changed message or a step out of order, each beside a twin that passes.
#![allow(clippy::type_complexity)]
#[allow(dead_code)]
mod common;
#[cfg(feature = "lab")]
use common::rig::ready;
use common::rig::{CTX, MSG, passing, small};
use common::{Fail, Run, Source};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::ring;
use pingo::Abort::{self, Malformed, Refused, Test};
use pingo::coordinator::{After, Coordinator};
use pingo::engine::{Coins, Layout};
use pingo::field::Fe;
use pingo::key::Key;
#[cfg(feature = "lab")]
use pingo::lab::Cheat;
use pingo::names::{self, HASH, SD};
use pingo::params::{self, FOLD, LEAF, SIZES};
use pingo::session::Pool;
use pingo::wire::{self, Reader};
use pingo::{hash, seeds, stream};
use std::sync::{Arc, OnceLock};

const LAYOUT: Layout = Layout { blocks: 2, attempts: 2 };

/// A pool in which the coordinator's message of one step to one place is changed. It gives the step that refused,
/// the first place that did and why.
fn pool_with(
    step: usize,
    place: usize,
    change: impl Fn(&mut Vec<u8>) + 'static,
) -> Result<Run, (&'static str, usize, String)> {
    let (mut meter, party) = (Meter::new(7), small()[0].set()[place]);
    meter.tamper(move |hop, mut m| {
        if (hop.step, hop.party, hop.from_party) == (step, party, false) {
            change(&mut m);
        }
        Some(m)
    });
    match common::pool(&mut meter, small(), LAYOUT, Source::Middle(0), Seeds::Fixed("rig"), 0, &|_, _| {}) {
        Ok(run) => Ok(run),
        Err(Fail::Party(step, place, why)) => Err((step, place, why)),
        Err(other) => panic!("{other:?}"),
    }
}

fn refused(
    step: usize,
    place: usize,
    change: impl Fn(&mut Vec<u8>) + 'static,
) -> (&'static str, usize, String) {
    pool_with(step, place, change).err().expect("a refusal")
}

fn at(step: &'static str, place: usize, why: Abort) -> (&'static str, usize, String) {
    (step, place, format!("Aborted({why:?})"))
}

/// x + P, the second string of 32 bytes for a field value.
fn second(x: &mut [u8]) {
    let mut carry = 0;
    for i in 0..32 {
        let sum = x[i] as u16 + [0xed, 0xff, 0x7f][(i > 0) as usize + (i == 31) as usize] + carry;
        (x[i], carry) = (sum as u8, sum >> 8);
    }
}

#[test]
fn the_twin_passes() {
    let mut run = pool_with(9, 0, |_| {}).expect("a pool");
    for b in 0..2 {
        let end = run.whole(b);
        assert!(end.all() && end.signature.is_some());
    }
}

#[test]
fn name_refuses_another_set_or_size() {
    assert_eq!(refused(0, 1, |m| m[8] = 4), at("name", 1, Refused));
    assert_eq!(refused(0, 1, |m| m.swap(0, 2)), at("name", 1, Refused));
    assert_eq!(refused(0, 2, |m| m[10] = 0), at("name", 2, Refused));
    assert_eq!(refused(0, 2, |m| m[10] = 3), at("name", 2, Refused));
    assert_eq!(refused(0, 2, |m| m[12] = 3), at("name", 2, Refused));
    assert_eq!(refused(0, 3, |m| m.push(0)), at("name", 3, Malformed));
    let name =
        |layout| Pool::name(small()[0].clone(), &names::request(small()[0].set(), layout), layout, &[1; 64]);
    assert!(name(Layout { blocks: 256, attempts: 256 }).is_ok_and(|x| x.1 != [1; 32]));
    assert_eq!(name(Layout { blocks: 256, attempts: 257 }).err(), Some(Refused));
}

#[test]
fn a_list_must_hold_the_own_bytes() {
    assert_eq!(refused(1, 2, |m| m[64] ^= 1), at("start", 2, Refused));
    assert_eq!(refused(1, 2, |m| m[95] ^= 1), at("start", 2, Refused));
    assert_eq!(refused(1, 2, |m| m[64..128].rotate_left(32)), at("start", 2, Refused));
    assert_eq!(refused(1, 2, |m| m.truncate(128)), at("start", 2, Malformed));
    let sent = |i| hash::bytes::<32>("pingo/fresh", &[&Seeds::Fixed("rig").get::<64>("name", i, 1)]);
    let earlier: Vec<u8> = small()[0].set().iter().flat_map(|&i| sent(i)).collect();
    assert_eq!(refused(1, 0, move |m| m.clone_from(&earlier)), at("start", 0, Refused));
    // Another signer's bytes give another name, and so another toss.
    assert_eq!(refused(1, 4, |m| m[0] ^= 1), at("ready", 4, Test));
}

#[test]
fn the_toss_binds_all_roots() {
    assert_eq!(refused(3, 4, |m| *m.last_mut().unwrap() ^= 1), at("ready", 4, Test));
    assert_eq!(refused(3, 4, |m| m[5] ^= 1), at("ready", 4, Test));
    // The polynomial passes through the first three points, so a false list there shows at the others.
    assert_eq!(refused(3, 0, |m| m[5] ^= 1), at("ready", 3, Test));
    assert_eq!(refused(3, 1, |m| m.truncate(m.len() - 1)), at("toss", 1, Malformed));
    assert_eq!(refused(3, 1, |m| m.push(0)), at("toss", 1, Malformed));
}

#[test]
fn the_polynomial_is_tested_and_has_one_form() {
    for c in 0..3 {
        assert_eq!(refused(4, 2, move |m| m[32 * c] ^= 1), at("ready", 2, Test));
        assert_eq!(refused(4, 2, move |m| second(&mut m[32 * c..32 * c + 32])), at("ready", 2, Malformed));
    }
    assert_eq!(refused(4, 2, |m| m.extend([0; 32])), at("ready", 2, Malformed));
}

/// A false polynomial through a signer's own point passes its test. That signer then holds another tr, and no block
/// gets past Score.
#[test]
fn a_false_toss_at_one_signer_releases_nothing() {
    for place in [0, 4] {
        let change = move |m: &mut Vec<u8>| {
            let read = |c: usize| Reader::new(&m[32 * c..]).field().unwrap();
            let (low, high) = (read(0) - Fe::small(place as u64 + 1), read(1) + Fe::ONE);
            m[..64].copy_from_slice(&[low.encode(), high.encode()].concat());
        };
        let mut run = pool_with(4, place, change).expect("a pool");
        let (_, request) = run.before_score(0);
        assert_eq!(run.scores(0, &request).err(), Some(Test));
    }
}

/// The coordinator, the pools and three messages up to the coefficients of the toss. change sees the coins of place 4.
fn before_ready(change: fn(&mut Coins)) -> (Coordinator, Vec<Pool>, [Vec<u8>; 3]) {
    let keys = small();
    let (mut c, request) = Coordinator::new(keys[0].group().clone(), keys[0].set(), LAYOUT).unwrap();
    let name = |p: usize| Pool::name(keys[p].clone(), &request, LAYOUT, &[p as u8; 64]).unwrap();
    let (mut pools, fresh): (Vec<_>, Vec<_>) = (0..5).map(name).unzip();
    let list = c.named(&fresh).unwrap();
    let pid = pools.iter_mut().map(|p| p.start_dealt(&list).unwrap()).last().unwrap();
    let masked = common::deal_coins(keys, &pid, LAYOUT, Source::Middle(0), &[0; 32]);
    let coins = |place| {
        let mut out = Coins { masked: masked.clone(), digest: [0; 64] };
        if place == 4 {
            change(&mut out);
        }
        out
    };
    c.coins_dealt(coins(0));
    let roots: Vec<_> =
        pools.iter_mut().enumerate().map(|(p, x)| x.coins_dealt(coins(p), &[9; 32]).unwrap()).collect();
    let lists = c.rooted(&roots).unwrap();
    let points: Vec<_> = pools.iter_mut().zip(&lists).map(|(p, m)| p.toss(m).unwrap()).collect();
    let toss = c.tossed(&points).unwrap();
    (c, pools, [list, lists[0].clone(), toss])
}

/// A signer with another coin or another digest of the engine holds another tr.
#[test]
fn unequal_coins_release_nothing() {
    let cases: [(fn(&mut Coins), _); 3] =
        [(|_| {}, None), (|c| c.masked[3] ^= 1, Some(Test)), (|c| c.digest[0] ^= 1, Some(Test))];
    for (change, end) in cases {
        let (coordinator, pools, [_, _, toss]) = before_ready(change);
        let mut run = Run { coordinator, ..passing() };
        for (place, mut pool) in pools.into_iter().enumerate() {
            pool.ready(&toss).unwrap();
            *run.at(place) = pool;
        }
        let (_, request) = run.before_score(0);
        assert_eq!(run.scores(0, &request).err(), end);
    }
}

#[test]
fn steps_of_a_pool_run_once_and_in_order() {
    let (_, mut pools, [list, roots, toss]) = before_ready(|_| {});
    assert_eq!(pools[1].commit(&[0, 0], &[1; 32]).err(), Some(Refused));
    assert!(pools[1].ready(&toss).is_ok() && pools[1].commit(&[0, 0], &[1; 32]).is_ok());
    // A repeated step ends the pool.
    assert_eq!(pools[0].toss(&roots).err(), Some(Refused));
    assert_eq!(pools[0].ready(&toss).err(), Some(Refused));
    assert_eq!(pools[2].start(&list).err(), Some(Refused));
    assert_eq!(pools[2].ready(&toss).err(), Some(Refused));
    assert!(pools[3].ready(&toss).is_ok());
    assert_eq!(pools[3].ready(&toss).err(), Some(Refused));
    assert_eq!(pools[3].commit(&[1, 0], &[1; 32]).err(), Some(Refused));
    // A failed test ends it too.
    assert_eq!((pools[4].ready(&[0; 96]).err(), pools[4].stored()), (Some(Test), 0));
    assert_eq!(pools[4].ready(&toss).err(), Some(Refused));
}

/// The signers that pass the engine, where place 1 takes a further call on the list or the reply of each round.
fn engine(further: &dyn Fn(usize, &mut Pool, &[u8], &[u8])) -> usize {
    let keys = small();
    let (mut c, request) = Coordinator::new(keys[0].group().clone(), keys[0].set(), LAYOUT).unwrap();
    let name = |p: usize| Pool::name(keys[p].clone(), &request, LAYOUT, &[p as u8; 64]).unwrap();
    let (mut pools, fresh): (Vec<_>, Vec<_>) = (0..5).map(name).unzip();
    let list = c.named(&fresh).unwrap();
    let mut sent: Vec<_> = pools.iter_mut().map(|p| p.start(&list).unwrap()).collect();
    for round in 1.. {
        match c.coins(&sent) {
            Ok(After::Coins(reply)) => {
                further(round, &mut pools[1], &list, &reply);
                let Ok(next) = pools.iter_mut().map(|p| p.coins(&reply)).collect() else { break };
                sent = next;
            }
            Ok(After::Roots(each)) => {
                return pools.iter_mut().zip(each).filter_map(|(p, m)| p.roots(&m, &[9; 32]).ok()).count();
            }
            Err(_) => break,
        }
    }
    0
}

#[test]
fn the_engine_takes_one_list_and_each_reply_once() {
    let rounds = std::cell::Cell::new(0);
    assert_eq!(engine(&|r, _, _, _| rounds.set(r)), 5);
    for at in 1..=rounds.get() {
        let list =
            |r, p: &mut Pool, list: &[u8], _: &[u8]| assert!(r != at || p.start(list).err() == Some(Refused));
        let reply = |r, p: &mut Pool, _: &[u8], reply: &[u8]| _ = (r == at).then(|| p.coins(reply));
        assert_eq!((engine(&list), engine(&reply)), (0, 0), "round {at}");
    }
}

#[test]
fn steps_of_a_block_run_once_and_in_order() {
    let mut run = passing();
    assert_eq!(run.at(0).commit(&[2, 0], &[1; 32]).err(), Some(Refused));
    assert_eq!(run.at(1).commit(&[1, 0, 0], &[1; 32]).err(), Some(Malformed));
    assert_eq!(run.at(1).commit(&[1, 0], &[1; 32]).err(), Some(Refused));
    assert_eq!(run.at(0).commit(&[1, 0], &[1; 32]).err(), Some(Refused));
    let (mut s, reveal) = run.before_reveal(0);
    let sent = run.reveals(&reveal).unwrap();
    let score = run.coordinator.revealed(&mut s, &sent).unwrap();
    let sent = run.scores(0, &score).unwrap();
    let (_, prove) = run.coordinator.scored(&mut s, &sent).unwrap().unwrap();
    let proofs = run.proofs(0, &prove).unwrap();
    let answer = run.coordinator.proved(&mut s, &proofs).unwrap();
    // The same seeds give the same messages. After any number of steps each other step is refused, and it uses the
    // block up.
    let step = |run: &mut Run, place: usize, which: usize| match which {
        0 => {
            let fresh = run.seeds.get("commit", run.set[place], 0);
            run.at(place).commit(&[0, 0], &fresh)
        }
        1 => run.reveal(place, &reveal[place], CTX, MSG),
        2 => {
            let fresh = run.seeds.get("score", run.set[place], 0);
            run.at(place).score(&score, &fresh)
        }
        3 => run.at(place).prove(&prove),
        _ => run.at(place).answer(&answer[place]),
    };
    for (place, order) in [(1, &[0, 1, 2, 3, 4][..]), (4, &[1, 4][..])] {
        for done in 0..=order.len() {
            for wrong in (0..5).filter(|w| order.get(done) != Some(w)) {
                let mut run = passing();
                assert!(order[..done].iter().all(|&w| step(&mut run, place, w).is_ok()));
                assert_eq!(step(&mut run, place, wrong).err(), Some(Refused), "{place} {done} {wrong}");
                if let Some(&next) = order.get(done) {
                    assert_eq!(step(&mut run, place, next).err(), Some(Refused), "{place} {done} {wrong}");
                }
            }
        }
    }
}

#[test]
fn reveal_tests_its_request() {
    type Change = fn(&mut Vec<u8>);
    let cases: [(usize, Change, Abort); 6] = [
        (1, |m| m[2 + 64] ^= 1, Refused),
        (1, |m| m.push(0), Malformed),
        (1, |m| m.truncate(m.len() - 1), Malformed),
        (1, |m| m.truncate(2 + 3 * 64 + 64), Malformed),
        (3, |m| m.push(0), Malformed),
        (3, |m| m[0] = 2, Refused),
    ];
    for (place, change, why) in cases {
        let mut run = passing();
        let mut request = run.before_reveal(0).1.swap_remove(place);
        change(&mut request);
        assert_eq!(run.reveal(place, &request, CTX, MSG).err(), Some(why));
    }
    let mut run = passing();
    let each = run.before_reveal(0).1;
    assert_eq!(run.reveal(0, &each[0], &[0; 256], MSG).err(), Some(Refused));
    assert!(run.reveal(1, &each[1], &[0; 255], MSG).is_ok());
}

/// One signer binds another content: another message or context, another cm or another sum. Then the gates do not fit
/// the covers, and nobody scores.
#[test]
fn unequal_contents_stop_at_the_gates() {
    for place in [0, 2, 3, 4] {
        for case in 0..4 {
            let mut run = passing();
            let (mut s, mut each) = run.before_reveal(0);
            match case {
                2 => each[place][2 + 64] ^= 1,
                3 => *each[place].last_mut().unwrap() ^= 1,
                _ => {}
            }
            let told = |p| match (p == place, case) {
                (true, 0) => (CTX, &b"another message"[..]),
                (true, 1) => (&b""[..], MSG),
                _ => (CTX, MSG),
            };
            let sent =
                (0..5).map(|p| run.reveal(p, &each[p], told(p).0, told(p).1).unwrap()).collect::<Vec<_>>();
            let request = run.coordinator.revealed(&mut s, &sent).unwrap();
            assert!(
                (0..3).all(|p| run.at(p).score(&request, &[1; 32]).err() == Some(Test)),
                "{place} {case}"
            );
        }
    }
}

#[test]
fn score_needs_each_gate_and_each_sd() {
    let with =
        |change: &dyn Fn(&mut Vec<Vec<u8>>), after: &dyn Fn(&mut Vec<u8>, &[Vec<u8>]), place: usize| {
            let mut run = passing();
            let (mut s, each) = run.before_reveal(0);
            let mut sent = run.reveals(&each).unwrap();
            change(&mut sent);
            let mut request = run.coordinator.revealed(&mut s, &sent).unwrap();
            after(&mut request, &sent);
            run.at(place).score(&request, &[1; 32]).err()
        };
    assert_eq!(with(&|_| {}, &|_, _| {}, 1), None);
    // A missing gate, a gate for another keeper, and the gates of the other idle signer.
    assert_eq!(with(&|s| s[3][32..64].fill(0), &|_, _| {}, 1), Some(Test));
    assert_eq!(with(&|s| s[3].rotate_left(32), &|_, _| {}, 1), Some(Test));
    assert_eq!(with(&|s| s.swap(3, 4), &|_, _| {}, 1), Some(Test));
    // A keeper takes its own sd from the request, so its covered reply does not serve.
    assert_eq!(with(&|_| {}, &|r, s| r[2 + SD..2 + 2 * SD].copy_from_slice(&s[1]), 1), Some(Test));
    assert_eq!(with(&|_| {}, &|r, _| r[2] ^= 1, 1), Some(Test));
    assert_eq!(with(&|_| {}, &|r, _| r[2..].rotate_left(SD), 1), Some(Test));
    assert_eq!(with(&|_| {}, &|r, _| r.push(0), 1), Some(Malformed));
}

fn shift(m: &mut [u8], at: usize, by: u16) {
    let x = u16::from_le_bytes([m[at], m[at + 1]]).wrapping_add(by) & 8191;
    m[at..at + 2].copy_from_slice(&x.to_le_bytes());
}

#[test]
fn prove_tests_the_call() {
    let with = |change: &dyn Fn(&mut Vec<u8>)| {
        let mut run = passing();
        let (_, _, mut request) = run.before_prove(0, 0).unwrap();
        change(&mut request);
        run.at(1).prove(&request).err()
    };
    assert_eq!(with(&|_| {}), None);
    assert_eq!(with(&|m| shift(m, 4, 1)), None);
    assert_eq!(with(&|m| shift(m, 6, 1)), Some(Refused));
    assert_eq!(with(&|m| shift(m, 4, 1400)), Some(Refused));
    assert_eq!(with(&|m| shift(m, 8, 8192 - 1400)), Some(Refused));
    assert_eq!(with(&|m| m[2] = 1), Some(Refused));
    assert_eq!(with(&|m| m[2] = 2), Some(Refused));
    assert_eq!(with(&|m| m[5] |= 0x20), Some(Malformed));
    assert_eq!(with(&|m| m.truncate(9)), Some(Malformed));
    assert_eq!(with(&|m| m.push(0)), Some(Malformed));
}

/// A pool of 5 of 7 with five active signers, so that slots 3 and 4 hold no keeper. Under lab, place 0 may hold a rotation void.
fn five(void: (usize, usize, usize)) -> Run {
    static KEYS: OnceLock<Vec<Arc<Key>>> = OnceLock::new();
    let row = params::row(5, 7, 5).unwrap();
    let keys = KEYS.get_or_init(|| common::dealt(&row, &[0, 2, 3, 5, 6], Seeds::Fixed("five")).1);
    #[cfg(feature = "lab")]
    let cheat = |p, x: &mut Pool| x.cheat(Cheat { void: (p == 0).then_some(void), ..Cheat::default() });
    #[cfg(not(feature = "lab"))]
    let cheat = |_, _: &mut Pool| assert_eq!(void.0, 9);
    common::pool(&mut Meter::new(7), keys, LAYOUT, Source::Middle(0), Seeds::Fixed("rig"), 0, &cheat).unwrap()
}

#[test]
fn each_test_reaches_the_slots_past_the_keepers() {
    const NONE: (usize, usize, usize) = (9, 9, 9);
    assert!(five(NONE).whole(0).all());
    let len = names::proof_len(&five(NONE).group.d, LAYOUT);
    for slot in [3, 4] {
        let mut run = five(NONE);
        let mut request = run.before_reveal(0).1.swap_remove(slot);
        request[2 + 64 * slot] ^= 1;
        assert_eq!(run.reveal(slot, &request, CTX, MSG).err(), Some(Refused));
        let mut run = five(NONE);
        let mut request = run.before_score(0).1;
        request[2 + SD * slot] ^= 1;
        assert!([0, slot].iter().all(|&p| run.at(p).score(&request, &[1; 32]).err() == Some(Test)));
        let mut run = five(NONE);
        let mut request = run.before_prove(0, 0).unwrap().2;
        shift(&mut request, 4 + 2 * slot, 1);
        assert_eq!(run.at(slot).prove(&request).err(), Some(Refused));
        shift(&mut request, 4 + 2 * slot, 1400);
        assert_eq!(run.at(0).prove(&request).err(), Some(Refused));
        // At place 0 the request of Answer holds the proofs of slots 1 to 4.
        let answer = |change: &dyn Fn(&mut Vec<u8>)| {
            let mut run = five(NONE);
            let mut request = run.before_answer(0).2.swap_remove(0);
            change(&mut request);
            run.at(0).answer(&request).err()
        };
        let (score, proof) = (SCORES + 2 * slot, SCORES + 10 + len * (slot - 1));
        let folding = proof + len - 32 * FOLD;
        assert_eq!(answer(&|_| {}), None);
        assert_eq!(answer(&|m| shift(m, score, 1400)), Some(Refused));
        assert_eq!(answer(&|m| m[score + 1] |= 0x20), Some(Malformed));
        assert_eq!(answer(&|m| second(&mut m[folding..folding + 32])), Some(Malformed));
        assert_eq!(answer(&|m| m[folding - 1] |= 0x80), Some(Malformed));
        for at in [0, 32, ENTRIES] {
            assert_eq!(answer(&|m| m[proof + at] ^= 1), Some(Test));
        }
        // Its own call: another attempt, commitment hash or score.
        for at in [2, 4, 3 + HASH, score] {
            let mut run = five(NONE);
            let mut request = run.before_answer(0).2.swap_remove(slot);
            request[at] ^= 1;
            assert_eq!(run.at(slot).answer(&request).err(), Some(Refused));
        }
    }
}

#[test]
fn whole_digests_each_slot_and_the_own_block_are_read() {
    const NONE: (usize, usize, usize) = (9, 9, 9);
    let len = names::proof_len(&five(NONE).group.d, LAYOUT);
    for slot in 1..5 {
        #[cfg(feature = "lab")]
        for (k, end) in [(0, Some(Test)), (1, None)] {
            let mut run = five((0, k, [0, 2, 3, 5, 6][slot]));
            let request = run.before_answer(0).2.swap_remove(0);
            assert_eq!(run.at(0).answer(&request).err(), end);
        }
        // The last byte of a cm, at its owner and at another signer.
        let mut run = five(NONE);
        let (mut s, mut each) = run.before_reveal(0);
        each[0][2 + 64 * slot + 63] ^= 1;
        let sent = run.reveals(&each).unwrap();
        let request = run.coordinator.revealed(&mut s, &sent).unwrap();
        assert_eq!(run.at(0).score(&request, &[1; 32]).err(), Some(Test));
        assert!(run.at(slot).score(&request, &[1; 32]).is_ok());
        let mut run = five(NONE);
        let mut request = run.before_reveal(0).1.swap_remove(slot);
        request[2 + 64 * slot + 63] ^= 1;
        assert_eq!(run.reveal(slot, &request, CTX, MSG).err(), Some(Refused));
        // A proof whose path leads to the root of another block.
        let mut run = five(NONE);
        let other = run.before_answer(0).1.swap_remove(slot);
        let mut request = run.before_answer(1).2.swap_remove(0);
        request[SCORES + 10 + len * (slot - 1)..][..len].copy_from_slice(&other);
        assert_eq!(run.at(0).answer(&request).err(), Some(Test));
    }
}

#[test]
fn the_window_has_two_exact_ends() {
    let (run, d) = (passing(), small()[0].group().d);
    let coin =
        common::deal_coins(small(), run.coordinator.names()[0], LAYOUT, Source::Middle(0), &[0; 32])[0];
    let onto = |m: &mut [u8], at: usize, goal: u16| {
        let sum = m[at..at + 6].chunks(2).fold(coin, |s, x| s.wrapping_add(u16::from_le_bytes([x[0], x[1]])));
        shift(m, at, goal.wrapping_sub(sum));
    };
    for (goal, end) in
        [(d.low - 1, Some(Refused)), (d.low, None), (d.high - 1, None), (d.high, Some(Refused))]
    {
        let mut run = passing();
        let mut request = run.before_prove(0, 0).unwrap().2;
        onto(&mut request, 4, goal);
        assert_eq!(run.at(1).prove(&request).err(), end);
        for place in [1, 4] {
            let mut run = passing();
            let mut request = run.before_answer(0).2.swap_remove(place);
            onto(&mut request, SCORES, goal);
            assert_eq!(run.at(place).answer(&request).err(), end);
        }
    }
}

/// Lists and replies that are short or long and steps out of order give the coordinator a refusal and no panic.
#[test]
fn the_coordinator_tests_counts_and_ends() {
    type List = Vec<Vec<u8>>;
    let changed = |list: &List, at: usize| {
        let mut out = [list.clone(), list.clone(), list.clone(), list.clone()];
        out[0].pop();
        out[1][at].push(0);
        out[2][at].pop();
        out[3].push(list[at].clone());
        out
    };
    let keys = small();
    let (mut c, request) = Coordinator::new(keys[0].group().clone(), keys[0].set(), LAYOUT).unwrap();
    let name = |p: usize| Pool::name(keys[p].clone(), &request, LAYOUT, &[p as u8; 64]).unwrap();
    let (mut pools, fresh): (Vec<_>, List) = (0..5).map(name).unzip();
    assert!(changed(&fresh, 4).iter().all(|x| c.named(x).err() == Some(Malformed)));
    let list = c.named(&fresh).unwrap();
    let pid = pools.iter_mut().map(|p| p.start_dealt(&list).unwrap()).last().unwrap();
    let masked = common::deal_coins(keys, &pid, LAYOUT, Source::Middle(0), &[0; 32]);
    let coins = || Coins { masked: masked.clone(), digest: [0; 64] };
    let roots: List = pools.iter_mut().map(|x| x.coins_dealt(coins(), &[9; 32]).unwrap()).collect();
    assert_eq!(c.rooted(&roots).err(), Some(Refused));
    assert_eq!(c.committed(0, &[]).err(), Some(Refused));
    c.coins_dealt(coins());
    assert!(changed(&roots, 3).iter().all(|x| c.rooted(x).err() == Some(Malformed)));
    let lists = c.rooted(&roots).unwrap();
    let points: List = pools.iter_mut().zip(&lists).map(|(p, m)| p.toss(m).unwrap()).collect();
    assert!(changed(&points, 4).iter().all(|x| c.tossed(x).err() == Some(Malformed)));
    assert!(c.tossed(&points).is_ok());

    let mut run = passing();
    let sent = run.commits(0);
    assert!(changed(&sent, 2).iter().all(|x| run.coordinator.committed(0, x).err() == Some(Malformed)));
    assert_eq!(run.coordinator.committed(2, &sent).err(), Some(Refused));
    let block = run.coordinator.committed(0, &sent).unwrap();
    let (mut s, each) = run.coordinator.reveal(block, CTX, MSG).unwrap();
    let sent = run.reveals(&each).unwrap();
    assert_eq!(run.coordinator.scored(&mut s, &vec![vec![0; 4]; 3]).err(), Some(Refused));
    for at in [2, 3] {
        assert!(
            changed(&sent, at).iter().all(|x| run.coordinator.revealed(&mut s, x).err() == Some(Malformed))
        );
    }
    let request = run.coordinator.revealed(&mut s, &sent).unwrap();
    let sent = run.scores(0, &request).unwrap();
    assert_eq!(run.coordinator.proved(&mut s, &vec![vec![0; proof_len()]; 3]).err(), Some(Refused));
    for x in changed(&sent, 2) {
        assert_eq!(run.coordinator.scored(&mut s, &x).err(), Some(Malformed));
        assert_eq!(run.coordinator.passing(&s, &x).err(), Some(Malformed));
    }
    let request = run.coordinator.scored(&mut s, &sent).unwrap().unwrap().1;
    let proofs = run.proofs(0, &request).unwrap();
    assert!(changed(&proofs, 2).iter().all(|x| run.coordinator.proved(&mut s, x).err() == Some(Malformed)));
    let each = run.coordinator.proved(&mut s, &proofs).unwrap();
    let sent = run.answers(&each).unwrap();
    let answered = |x: &List| {
        let mut run = passing();
        let s = run.before_answer(0).0;
        run.coordinator.answered(s, x).err()
    };
    assert_eq!(answered(&sent), None);
    for at in [2, 3] {
        assert!(changed(&sent, at).iter().all(|x| answered(x) == Some(Malformed)));
    }
    for (value, end) in [(ring::Q - 1, None), (ring::Q, Some(Malformed))] {
        let mut x = sent.clone();
        x[2][96..99].copy_from_slice(&value.to_le_bytes()[..3]);
        assert_eq!(answered(&x), end);
    }
    let mut run = passing();
    let s = run.before_score(0).0;
    assert_eq!(run.coordinator.answered(s, &sent).err(), Some(Refused));
}

/// The void rotations and the long kappa of these runs come from module lab.
#[cfg(feature = "lab")]
#[test]
fn void_rotations_and_a_long_kappa_are_refused() {
    let with = |place: usize, void| {
        let cheat = Cheat { void: Some(void), ..Cheat::default() };
        ready(1, 2, Source::Middle(0), &|p, x| {
            x.cheat(if p == place { cheat.clone() } else { Cheat::default() })
        })
    };
    // Party 2 has place 1. It sends zero for its void attempt, and refuses a call whose sum lies in the window.
    let sum = |m: &[u8]| m.chunks(2).fold(0u16, |s, x| s.wrapping_add(u16::from_le_bytes([x[0], x[1]])));
    let mut call = with(1, (9, 9, 9)).before_prove(0, 0).unwrap().2;
    let own = sum(&call[6..8]);
    shift(&mut call, 4, own);
    call[6..8].fill(0);
    let mut run = with(1, (0, 0, 2));
    let request = run.before_score(0).1;
    let sent = run.scores(0, &request).unwrap();
    assert!(sent[1][..2] == [0, 0] && sent[1][2..] != [0, 0]);
    assert_eq!(run.at(1).prove(&call).err(), Some(Refused));
    for (void, end) in [((0, 0, 2), Some(Test)), ((0, 1, 2), None), ((0, 0, 5), None)] {
        for place in [0, 4] {
            let mut run = with(place, void);
            let each = run.before_answer(0).2;
            assert_eq!(run.at(place).answer(&each[place]).err(), end);
        }
    }
    let long = |p: usize, x: &mut Pool| x.cheat(Cheat { long_kappa: p == 1, ..Cheat::default() });
    let pool =
        common::pool(&mut Meter::new(7), small(), LAYOUT, Source::Middle(0), Seeds::Fixed("rig"), 0, &long);
    assert!(matches!(pool, Err(Fail::Party("roots", 1, why)) if why == "Aborted(Own)"));
}

#[test]
fn a_block_takes_one_call() {
    let second = passing().before_prove(0, 1).unwrap().2;
    let mut run = passing();
    run.before_prove(0, 0).unwrap();
    assert!(run.at(0).prove(&second).is_ok());
    let mut run = passing();
    let (_, _, first) = run.before_prove(0, 0).unwrap();
    assert!(run.at(0).prove(&first).is_ok());
    assert_eq!(run.at(0).prove(&second).err(), Some(Refused));
}

/// The places in a request of Answer: the scores, the first proof, and within a proof its path, entries and folding.
const SCORES: usize = 4 + HASH;
const PROOFS: usize = SCORES + 6;
const ENTRIES: usize = 32 + 64;

fn proof_len() -> usize {
    names::proof_len(&small()[0].group().d, LAYOUT)
}

#[test]
fn answer_tests_its_request() {
    let with = |place: usize, change: &dyn Fn(&mut Vec<u8>)| {
        let mut run = passing();
        let mut request = run.before_answer(0).2.swap_remove(place);
        change(&mut request);
        run.at(place).answer(&request).err()
    };
    let (len, extra) = (proof_len(), small()[0].group().d.extra);
    let folding = PROOFS + len - 32 * FOLD;
    for place in [1, 4] {
        assert_eq!(with(place, &|_| {}), None);
        assert_eq!(with(place, &|m| shift(m, SCORES, 1400)), Some(Refused));
        // Of two faults, the form comes first.
        let both = |m: &mut Vec<u8>| {
            shift(m, SCORES, 1400);
            m.pop();
        };
        assert_eq!(with(place, &both), Some(Malformed));
        assert_eq!(with(place, &|m| m[2] = 2), Some(Refused));
        assert_eq!(with(place, &|m| m[SCORES + 1] |= 0x20), Some(Malformed));
        assert_eq!(with(place, &|m| m[PROOFS] ^= 1), Some(Test));
        assert_eq!(with(place, &|m| m[PROOFS + 32] ^= 1), Some(Test));
        assert_eq!(with(place, &|m| m[PROOFS + ENTRIES] ^= 1), Some(Test));
        assert_eq!(
            with(place, &|m| m[PROOFS + ENTRIES + wire::masked_len(&SIZES[..LEAF], extra) - 2] ^= 1),
            Some(Test)
        );
        assert_eq!(with(place, &|m| m[PROOFS..PROOFS + 2 * len].rotate_left(len)), Some(Test));
        assert_eq!(with(place, &|m| m.copy_within(PROOFS..PROOFS + len, PROOFS + len)), Some(Test));
        assert_eq!(with(place, &|m| m.truncate(m.len() - len)), Some(Malformed));
        assert_eq!(with(place, &|m| m.push(0)), Some(Malformed));
        assert_eq!(with(place, &|m| second(&mut m[folding..folding + 32])), Some(Malformed));
        // The bits that fill the last byte of the entries must be zero.
        assert!(SIZES.iter().map(|&m| m as u32 + extra).sum::<u32>() % 8 != 0);
        assert_eq!(with(place, &|m| m[folding - 1] |= 0x80), Some(Malformed));
    }
    // The other attempt, with the own score in place and a sum in the window.
    let other = passing().before_prove(0, 1).unwrap().2;
    let sum = |m: &[u8]| m.chunks(2).fold(0u16, |s, x| s.wrapping_add(u16::from_le_bytes([x[0], x[1]])));
    let moved = |m: &mut Vec<u8>| {
        let by = sum(&other[4..]).wrapping_sub(sum(&m[SCORES..PROOFS]));
        shift(m, SCORES, by);
        m[2] = 1;
    };
    assert_eq!((with(1, &moved), with(4, &moved)), (Some(Refused), Some(Test)));
    assert_eq!(with(1, &|m| m[4] ^= 1), Some(Refused));
    assert_eq!(with(1, &|m| shift(m, SCORES + 2, 1)), Some(Refused));
}

/// Changes that pass a signer's own tests give it another view. Then the pads do not cancel, and no lock opens.
#[test]
fn unequal_views_open_no_lock() {
    let len = proof_len();
    let cases: [(&[usize], &dyn Fn(&mut Vec<u8>)); 7] = [
        (&[4], &|m| m[4] ^= 1),
        (&[4], &|m| shift(m, SCORES, 1)),
        (&[1], &|m| shift(m, SCORES, 1)),
        (&[3], &|m| (shift(m, SCORES, 1), shift(m, SCORES + 2, 8191)).1),
        (&[3], &|m| m[PROOFS + len - 32] ^= 1),
        (&[2], &|m| m[PROOFS + len - 32 * FOLD - 9] ^= 1),
        // All but its owner get one changed proof.
        (&[1, 2, 3, 4], &|m| m[PROOFS + len - 64] ^= 1),
    ];
    for (places, change) in cases {
        let mut run = passing();
        let (s, _, mut each) = run.before_answer(0);
        places.iter().for_each(|&p| change(&mut each[p]));
        let replies = run.answers(&each).unwrap();
        assert!(run.end(0, s, &replies).none());
    }
}

/// Less its pads on the view, each part of a signer is its weight times key plus blind times one point of the check
/// value, and these points give zero.
#[test]
fn parts_read_the_view() {
    let mut run = passing();
    let (s, _, each) = run.before_answer(0);
    let (replies, weights) = (run.answers(&each).unwrap(), seeds::lagrange(5));
    let point = |j: usize, view: &[u8; 64]| {
        let (key, locks) = (&run.keys[j], run.keys[j].seeds.locks(s.view(), &[0, 1, 2]));
        let mut parts: Vec<Fe> =
            (0..3).map(|m| Reader::new(&replies[j][32 * m..]).field().unwrap()).collect();
        for l in (0..5).filter(|&l| l != j) {
            let mut pads = stream::one("pingo/pad", &key.pairs[l], key.pair(l), view);
            let mut pad = || if l > j { hash::field(&mut pads) } else { -hash::field(&mut pads) };
            parts.iter_mut().for_each(|x| *x = *x - pad());
        }
        let of = |m: usize| (parts[m] * weights[j].inverse() - locks.keys[m]) * locks.blinds[m].inverse();
        (of(0) == of(1) && of(1) == of(2)).then(|| of(0))
    };
    let sum = (0..5).map(|j| point(j, s.view()).unwrap() * weights[j]).fold(Fe::ZERO, |a, b| a + b);
    assert!(sum == Fe::ZERO && point(0, s.view()) != Some(Fe::ZERO) && point(0, s.content()).is_none());
}

/// Less its masks on the view, its lock and c times its share, a response is a short nonce.
#[test]
fn responses_read_the_view() {
    let mut run = passing();
    let (s, _, each) = run.before_answer(0);
    let (reply, key) = (run.at(1).answer(&each[1]).unwrap(), &run.keys[1]);
    let largest = |view: &[u8; 64]| {
        let values = wire::unpack(&reply[96..], 23, 1280).unwrap();
        let mut z: Vec<[u32; 256]> = values.chunks(256).map(|p| p.try_into().unwrap()).collect();
        for l in [0, 2] {
            names::shift(&mut stream::one("pingo/mask", &key.pairs[l], key.pair(l), view), l < 1, &mut z);
        }
        names::shift(&mut names::lock(s.view(), key.set()[1], &run.lock_keys(0, s.view())[1]), false, &mut z);
        let (c, share) = (names::challenge(&each[1][4..4 + HASH]).0, &key.turns[0].as_ref().unwrap().share);
        (0..5).for_each(|l| ring::sub_assign(&mut z[l], &ring::multiply(&c, &share[l])));
        ring::vector_norm(&z, 5)
    };
    assert!(largest(s.view()) < 1 << 19 && largest(s.content()) > 1 << 21);
}

#[test]
fn a_shifted_or_missing_part_keeps_its_lock_shut() {
    let with = |change: &dyn Fn(&mut Vec<Vec<u8>>)| {
        let mut run = passing();
        let (s, _, each) = run.before_answer(0);
        let mut replies = run.answers(&each).unwrap();
        change(&mut replies);
        let end = run.end(0, s, &replies);
        (end.opened, end.signature.is_some())
    };
    assert_eq!(with(&|_| {}), (vec![true; 3], true));
    assert_eq!(with(&|r| r[3][32] ^= 1), (vec![true, false, true], false));
    assert_eq!(with(&|r| r[4].fill(0)), (vec![false; 3], false));
    assert_eq!(with(&|r| r[0][..96].rotate_left(32)), (vec![false; 3], false));
    assert_eq!(with(&|r| r[1][200] ^= 0x10), (vec![true; 3], false));
}

/// With all signers active there is no gate. A signer on another message picks another challenge, and refuses to
/// answer.
#[test]
fn with_no_idle_signer_an_unequal_content_stops_at_answer() {
    let seeds = Seeds::Fixed("all active");
    let keys = common::dealt(&params::row(5, 7, 5).unwrap(), &[0, 1, 2, 3, 4], seeds).1;
    for other in [None, Some(2)] {
        let layout = Layout { blocks: 1, attempts: 1 };
        let mut run =
            common::pool(&mut Meter::new(7), &keys, layout, Source::Middle(0), seeds, 0, &|_, _| {}).unwrap();
        let (mut s, each) = run.before_reveal(0);
        let told = |p| if Some(p) == other { &b"another message"[..] } else { MSG };
        let sent = (0..5).map(|p| run.reveal(p, &each[p], CTX, told(p)).unwrap()).collect::<Vec<_>>();
        let request = run.coordinator.revealed(&mut s, &sent).unwrap();
        let sent = run.scores(0, &request).unwrap();
        let (_, request) = run.coordinator.scored(&mut s, &sent).unwrap().unwrap();
        let proofs = run.proofs(0, &request).unwrap();
        let each = run.coordinator.proved(&mut s, &proofs).unwrap();
        match run.answers(&each) {
            Ok(replies) => assert!(other.is_none() && run.end(0, s, &replies).all()),
            Err(why) => assert!(other.is_some() && why == Refused),
        }
    }
}

#[test]
fn the_coordinator_refuses_malformed_replies() {
    let mut run = passing();
    assert_eq!(run.coordinator.rooted(&vec![vec![0; 64]; 5]).err(), Some(Malformed));
    assert_eq!(run.coordinator.committed(2, &[]).err(), Some(Refused));
    let mut early = run.before_reveal(1).0;
    assert_eq!(run.coordinator.scored(&mut early, &vec![vec![0; 4]; 3]).err(), Some(Refused));
    let mut sent = run.commits(0);
    assert!(run.coordinator.committed(0, &sent[..2]).is_err());
    sent[1].pop();
    assert!(run.coordinator.committed(0, &sent).is_err());
    for case in 0..3 {
        let mut run = passing();
        let (s, _, each) = run.before_answer(1);
        let mut replies = run.answers(&each).unwrap();
        match case {
            0 => replies[1][96..99].copy_from_slice(&[0x01, 0xe0, 0x7f]),
            1 => second(&mut replies[0][..32]),
            _ => replies[0].extend([0; names::RESPONSE]),
        }
        assert_eq!(run.coordinator.answered(s, &replies).err(), Some(Malformed));
    }
}

#[test]
fn work_ahead_changes_no_message_and_a_closed_block_is_used_up() {
    let replies = |ahead: bool| {
        let mut run = passing();
        assert!(!ahead || (0..5).all(|p| run.at(p).ahead(1).is_ok()));
        let each = run.before_answer(1).2;
        run.answers(&each).unwrap()
    };
    assert_eq!(replies(false), replies(true));
    let mut run = passing();
    assert!(run.at(0).ahead(0).is_ok());
    assert_eq!([run.at(0).ahead(0), run.at(0).ahead(2)], [Err(Refused); 2]);
    let (_, _, request) = run.before_prove(0, 0).unwrap();
    run.at(0).close(0);
    assert_eq!((run.at(0).prove(&request).err(), run.at(0).ahead(0)), (Some(Refused), Err(Refused)));
    assert!(run.at(1).prove(&request).is_ok());
}
