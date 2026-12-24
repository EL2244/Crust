//! Refusals of pools and coordinators at their edges, in the three forms, each beside a twin that passes.
#![allow(clippy::type_complexity)]
#[allow(dead_code)]
mod common;
use common::bound::{Step, bind_as, ready_as, reveal};
use common::rig::{CTX, MSG, passing, small};
use common::{Fail, Run, Source, bound, keys};
use harness::Meter;
use harness::seed::Seeds;
use pingo::Abort::{self, Malformed, Refused, Test};
use pingo::bound::Form;
use pingo::coordinator::{After, Coordinator};
use pingo::engine::{Coins, Layout};
use pingo::key::{Key, Turn};
use pingo::names::{self, HASH, SD};
use pingo::params::{self, FOLD};
use pingo::session::Pool;
use pingo::stream;
use pingo::wire::Reader;
use std::sync::Arc;

const LAYOUT: Layout = Layout { blocks: 2, attempts: 2 };
const FORMS: [Form; 2] = [Form::Bound, Form::Late];
/// The prime of the field, the least string of 32 bytes that no value has.
const PRIME: [u8; 32] = {
    let mut p = [0xff; 32];
    (p[0], p[31]) = (0xed, 0x7f);
    p
};

/// Runs one step of a block in the plain form, numbered from 0 for Commit to 4 for Answer.
fn step(run: &mut Run, place: usize, which: usize, request: &[u8]) -> Result<Vec<u8>, Abort> {
    let fresh = run.seeds.get(["commit", "score"][which.min(2) / 2], run.set[place], 0);
    match which {
        0 => run.at(place).commit(request, &fresh),
        1 => run.reveal(place, request, CTX, MSG),
        2 => run.at(place).score(request, &fresh),
        3 => run.at(place).prove(request),
        _ => run.at(place).answer(request),
    }
}

/// A pool before this step of block 0, with the requests by place. An idle place has none at some steps.
fn before(which: usize) -> (Run, Vec<Vec<u8>>) {
    let mut run = passing();
    let each = match which {
        0 => vec![vec![0, 0]; 3],
        1 => run.before_reveal(0).1,
        2 => vec![run.before_score(0).1; 3],
        3 => vec![run.before_prove(0, 0).unwrap().2; 3],
        _ => run.before_answer(0).2,
    };
    (run, each)
}

/// Before Ready each step of a block is refused and changes nothing, and dealt coins must have their count.
#[test]
fn a_pool_that_is_not_ready_refuses_each_step_of_a_block() {
    let keys = small();
    let (mut c, request) = Coordinator::new(keys[0].group().clone(), keys[0].set(), LAYOUT).unwrap();
    for cut in [0, 9, 11, 13] {
        assert_eq!(Pool::name(keys[0].clone(), &request[..cut], LAYOUT, &[0; 64]).err(), Some(Malformed));
    }
    let other = [&[1, 0], &request[2..]].concat();
    assert_eq!(Pool::name(keys[1].clone(), &other, LAYOUT, &[0; 64]).err(), Some(Refused));
    let mut run = passing();
    let mut fresh = Vec::new();
    for p in 0..5 {
        let (pool, sent) = Pool::name(keys[p].clone(), &request, LAYOUT, &[p as u8; 64]).unwrap();
        *run.at(p) = pool;
        fresh.push(sent);
    }
    let requests: Vec<_> = (0..5).map(|which| before(which).1).collect();
    let refused = |run: &mut Run| {
        for which in 0..5 {
            for (place, request) in requests[which].iter().enumerate() {
                assert_eq!(step(run, place, which, request).err(), Some(Refused));
                assert_eq!(run.at(place).ahead(0), Err(Refused));
            }
        }
    };
    refused(&mut run);
    let list = c.named(&fresh).unwrap();
    let pid = (0..5).map(|p| run.at(p).start_dealt(&list).unwrap()).last().unwrap();
    let masked = common::deal_coins(keys, &pid, LAYOUT, Source::Middle(0), &[0; 32]);
    let coins = |count: usize| Coins { masked: masked[..count].to_vec(), digest: [0; 64] };
    let mut short = Pool::name(keys[0].clone(), &request, LAYOUT, &[0; 64]).unwrap().0;
    assert!(short.start_dealt(&list).is_ok());
    assert_eq!(short.coins_dealt(coins(3), &[9; 32]).err(), Some(Refused));
    c.coins_dealt(coins(4));
    let roots: Vec<_> = (0..5).map(|p| run.at(p).coins_dealt(coins(4), &[9; 32]).unwrap()).collect();
    refused(&mut run);
    let lists = c.rooted(&roots).unwrap();
    let points: Vec<_> = (0..5).map(|p| run.at(p).toss(&lists[p]).unwrap()).collect();
    refused(&mut run);
    for p in 0..3 {
        let mut other = points.clone();
        other[p] = PRIME.to_vec();
        assert_eq!(c.tossed(&other).err(), Some(Malformed));
    }
    let toss = c.tossed(&points).unwrap();
    (0..5).for_each(|p| run.at(p).ready(&toss).unwrap());
    run.coordinator = c;
    assert!(run.whole(0).all());
}

/// A number past the pool or a request with no whole number changes nothing. A request that ends later uses the block up.
#[test]
fn each_step_tests_the_number_of_its_block_and_its_end() {
    for which in 0..5 {
        let (mut run, each) = before(which);
        for (place, good) in each.iter().enumerate() {
            for number in [[2, 0], [0, 1], [255, 255]] {
                let other = [&number[..], &good[2..]].concat();
                assert_eq!(step(&mut run, place, which, &other).err(), Some(Refused));
            }
            for cut in [0, 1] {
                assert_eq!(step(&mut run, place, which, &good[..cut]).err(), Some(Malformed));
            }
            assert!(step(&mut run, place, which, good).is_ok());
        }
        for cut in [2, 3, 5, 3 + HASH, 5 + HASH, 1 + 3 * 64, 2 + 3 * 64 + 63] {
            let (mut run, each) = before(which);
            for (place, good) in each.iter().enumerate().filter(|(_, good)| cut < good.len()) {
                assert_eq!(
                    step(&mut run, place, which, &good[..cut]).err(),
                    Some(Malformed),
                    "{which} {cut}"
                );
                assert_eq!(step(&mut run, place, which, good).err(), Some(Refused));
            }
        }
    }
}

/// The same in the bound forms.
#[test]
fn each_bound_step_tests_the_number_of_its_block_and_its_end() {
    for form in FORMS {
        let mut run = ready_as(form, 2, 2, Source::Middle(0));
        assert!(run.whole(0).all());
        for (place, steps) in [(1, 5), (4, 3)] {
            for back in 1..=steps {
                let log = run.at(place).log.clone().unwrap();
                let (step, good, reply) = &log[log.len() - back];
                let mut early = run.at(place).copy_before(steps + 1);
                assert_eq!(early.step(step, good).err(), Some(Refused));
                let mut copy = run.at(place).copy_before(back);
                for number in [[2, 0], [0, 1], [255, 255]] {
                    assert_eq!(copy.step(step, &[&number[..], &good[2..]].concat()).err(), Some(Refused));
                }
                for cut in [0, 1] {
                    assert_eq!(copy.step(step, &good[..cut]).err(), Some(Malformed));
                }
                assert_eq!(copy.step(step, good).as_ref(), Ok(reply));
                // An active signer reads its salt at the end of Answer, so these cuts keep it there.
                let salt = if (place, back) == (1, 1) { &good[good.len() - 32..] } else { &[] };
                for cut in [2, 3, 5, 3 + HASH, 5 + HASH, 1 + 3 * SD, 1 + 3 * 64, 2 + 3 * 64 + 63] {
                    if cut + salt.len() < good.len() {
                        let (mut copy, tail) =
                            (run.at(place).copy_before(back), salt.len().min(32 * (cut / 4)));
                        let short = [&good[..cut], &salt[..tail]].concat();
                        assert_eq!(copy.step(step, &short).err(), Some(Malformed), "{place} {back} {cut}");
                        assert_eq!(copy.step(step, good).err(), Some(Refused));
                    }
                }
            }
        }
    }
}

/// The step, the place, the byte that changes with its mask, and the refusal: the own cm, an sd, the own score, the
/// window and the attempt at Prove, and at Answer the attempt, the hash, the own score, the window and a salt.
const FALSE: [(usize, usize, usize, u8, Abort); 13] = [
    (1, 1, 2 + 64, 1, Refused),
    (2, 1, 2, 1, Test),
    (2, 1, 2 + SD, 1, Test),
    (3, 1, 6, 1, Refused),
    (3, 1, 5, 0x10, Refused),
    (3, 1, 2, 2, Refused),
    (4, 1, 2, 1, Refused),
    (4, 1, 4, 1, Refused),
    (4, 1, 6 + HASH, 1, Refused),
    (4, 1, 5 + HASH, 0x10, Refused),
    (4, 4, 5 + HASH, 0x10, Refused),
    (4, 1, 10 + HASH, 1, Test),
    (4, 4, 10 + HASH, 1, Test),
];

/// A failed test uses the block up, so the true request is refused afterwards.
#[test]
fn a_failed_test_uses_the_block_up() {
    for (which, place, at, mask, why) in FALSE {
        let (mut run, each) = before(which);
        let mut other = each[place].clone();
        other[at] ^= mask;
        assert_eq!(step(&mut run, place, which, &other).err(), Some(why), "{which} {place} {at}");
        assert_eq!(step(&mut run, place, which, &each[place]).err(), Some(Refused), "{which} {place} {at}");
        assert!(step(&mut run, 0, which, &each[0]).is_ok());
    }
    let (mut run, each) = before(1);
    for place in [1, 4] {
        assert_eq!(run.reveal(place, &each[place], &[0; 256], MSG).err(), Some(Refused));
        assert_eq!(run.reveal(place, &each[place], CTX, MSG).err(), Some(Refused));
    }
}

/// The same in the bound forms, with the gates, the passed attempt and the own salt.
#[test]
fn a_failed_test_uses_a_bound_block_up() {
    for form in FORMS {
        let mut run = ready_as(form, 2, 2, Source::Middle(0));
        assert!(run.whole(0).all());
        let more = [(2, 1, 2 + 3 * SD, 1, Test), (3, 4, 2, 2, Refused), (4, 4, 2, 1, Refused)];
        let salt = run.at(1).log.as_ref().unwrap().last().unwrap().1.len() - 1;
        for (which, place, at, mask, why) in FALSE.into_iter().chain(more).chain([(4, 1, salt, 1, Test)]) {
            let log = run.at(place).log.clone().unwrap();
            let (step, good, reply) = &log[log.len() + which - 5];
            let mut other = good.clone();
            other[at] ^= mask;
            let mut copy = run.at(place).copy_before(5 - which);
            assert_eq!(copy.step(step, &other).err(), Some(why), "{which} {place} {at}");
            assert_eq!(copy.step(step, good).err(), Some(Refused), "{which} {place} {at}");
            assert_eq!(run.at(place).copy_before(5 - which).step(step, good).as_ref(), Ok(reply));
        }
        for (place, back) in [(1, 4), (4, 3)] {
            let log = run.at(place).log.clone().unwrap();
            let (mut copy, good) = (run.at(place).copy_before(back), &log[log.len() - back].1);
            assert_eq!(copy.step(&Step::Reveal(vec![0; 256], MSG.to_vec()), good).err(), Some(Refused));
            assert_eq!(copy.step(&reveal(), good).err(), Some(Refused));
        }
    }
}

/// A step of a pool that fails ends it, so the true message is refused afterwards and no block serves. The bound forms
/// run the plain steps inside.
#[test]
fn a_failed_step_ends_the_pool() {
    for form in FORMS {
        let mut run = ready_as(form, 2, 2, Source::Middle(0));
        let log = run.at(1).log.clone().unwrap();
        // The list, the messages of Roots and the coefficients, with one bit in each word of the lowest one.
        for (at, bytes, why) in [(0, &[32, 63][..], Refused), (2, &[], Test), (3, &[0, 8, 16, 24], Test)] {
            let (step, good, reply) = &log[at];
            let mut cases = vec![([good, &[0][..]].concat(), Malformed), (good[1..].to_vec(), Malformed)];
            for &byte in bytes {
                let mut other = good.clone();
                other[byte] ^= 1;
                cases.push((other, why));
            }
            for (other, why) in cases {
                let mut copy = run.at(1).copy_before(log.len() - at);
                assert_eq!((copy.step(step, &other).err(), copy.pool.stored()), (Some(why), 0));
                assert_eq!(copy.step(step, good).err(), Some(Refused));
                assert_eq!(copy.step(&Step::Commit, &[0, 0]).err(), Some(Refused));
            }
            assert_eq!(run.at(1).copy_before(log.len() - at).step(step, good).as_ref(), Ok(reply));
        }
    }
}

/// (C11) and (C13) in the bound forms: attempt, scores, and the encoding and path of each proof.
#[test]
fn a_bound_answer_tests_each_encoding() {
    for form in FORMS {
        let mut run = ready_as(form, 2, 2, Source::Middle(0));
        let each = run.before_answer(0).1;
        let len = names::bound::proof_len(&small()[0].group().d, LAYOUT, form == Form::Late);
        for place in [1, 4] {
            let mut with = |change: &dyn Fn(&mut Vec<u8>)| {
                let mut request = each[place].clone();
                change(&mut request);
                run.at(place).copy().step(&Step::Answer, &request).err()
            };
            assert_eq!(with(&|_| {}), None);
            for (at, value) in [(2, 2), (3, 1)] {
                assert_eq!(with(&|m| m[at] = value), Some(Refused));
            }
            for a in [0, 2] {
                assert_eq!(with(&|m| m[5 + HASH + 2 * a] |= 0x20), Some(Malformed));
            }
            for first in [10 + HASH, 10 + HASH + len] {
                let folding = first + len - 32 * FOLD;
                for at in [first, first + 32, first + 95, first + 96] {
                    assert_eq!(with(&|m| m[at] ^= 1), Some(Test));
                }
                // On this row the entries of a late proof fill their last byte.
                assert!(form == Form::Late || with(&|m| m[folding - 1] |= 0x80) == Some(Malformed));
                for at in [folding, first + len - 32] {
                    assert_eq!(with(&|m| m[at..at + 32].copy_from_slice(&PRIME)), Some(Malformed));
                }
            }
        }
    }
}

/// (C13) reads the whole root of the own block. The idle place 4 gets other roots at Toss, a polynomial through its
/// own point and, under late binding, tags under the keys of all others. Then it gets the proofs of the true run.
#[test]
fn a_path_must_give_the_whole_root_of_its_block() {
    let (key, d) = (&small()[4], &small()[4].group().d);
    let (len, kappa) = (|p| names::roots_len(d, LAYOUT, p), names::kappa_len(d));
    // Place 0 sends one kappa and one root, and place 1 two of each.
    let (one, two) = (kappa, len(0) + 2 * kappa);
    let cases: [&dyn Fn(&mut Vec<u8>); 4] =
        [&|_| {}, &|m| m[one] ^= 1, &|m| m[one + 63] ^= 1, &|m| m[two..two + 128].rotate_left(64)];
    for form in FORMS {
        let mut run = ready_as(form, 2, 2, Source::Middle(0));
        assert!(run.whole(0).all());
        let (log, pid) = (run.at(4).log.clone().unwrap(), *run.coordinator.names()[0]);
        let Step::Dealt(masked) = &log[1].0 else { panic!("the steps") };
        for (case, change) in cases.iter().enumerate() {
            let (mut copy, mut roots) = (run.at(4).copy_before(log.len() - 2), log[2].1.clone());
            change(&mut roots);
            let toss = [copy.step(&Step::Toss, &roots).unwrap(), vec![0; 64]].concat();
            copy.step(&Step::Ready, &toss).unwrap();
            if form == Form::Late {
                let mut r = Reader::new(&roots);
                let mut all: Vec<_> = (0..4).map(|p| r.take(len(p)).unwrap().to_vec()).collect();
                all.push(log[1].2.clone());
                let coins = Coins { masked: masked.clone(), digest: [0; 64] };
                let (tr, mut sum) = (names::turn(&names::list(&pid, &all), &coins, &toss), [0; 32]);
                for p in 0..4 {
                    let input = names::input(&tr, &[key.set()[p], key.set()[4]]);
                    let mut tag = stream::one("pingo/echo", &key.pairs[p], key.pair(p), &input);
                    sum.iter_mut().for_each(|x| *x ^= tag.byte());
                }
                copy.step(&Step::Echo, &sum).unwrap();
            }
            let steps = &log[log.len() - 3..];
            assert!(steps[..2].iter().all(|(step, m, _)| copy.step(step, m).is_ok()));
            assert_eq!(copy.step(&Step::Answer, &steps[2].1).err(), (case > 0).then_some(Test), "{case}");
        }
    }
}

/// (C13) holds for the own slot too. The signer whose leaf misses its root refuses, unless it leaves the test out.
#[cfg(feature = "lab")]
#[test]
fn a_signer_tests_its_own_path() {
    use pingo::lab::{Cheat, Lie};
    for no_paths in [false, true] {
        let cheat = |lie, relist| Cheat { lie, relist, no_paths, ..Cheat::default() };
        let lie = |p| if p == 1 { Lie::LateDirection } else { Lie::None };
        let odd = |p, pool: &mut Pool| pool.cheat(cheat(lie(p), false));
        let mut run = common::rig::ready(1, 1, Source::Middle(300), &odd);
        let each = run.before_answer(0).2;
        assert_eq!(run.at(1).answer(&each[1]).err(), (!no_paths).then_some(Test));
        let mut run = ready_as(Form::Late, 1, 4, Source::Middle(0));
        run.at(1).pool.cheat(cheat(Lie::Radius(3), true));
        let each = run.before_answer(0).1;
        assert_eq!(run.at(1).step(&Step::Answer, &each[1]).err(), (!no_paths).then_some(Test));
    }
}

/// At 7 of 10 one bit fills the last byte of the entries of a late proof, and it must be zero.
#[test]
fn a_late_answer_tests_the_bit_past_the_entries() {
    let (row, seeds) = (params::row(7, 10, 4).unwrap(), Seeds::Fixed("edges"));
    let keys = bind_as(&common::dealt(&row, &[0, 2, 3, 4, 6, 8, 9], seeds).1, Form::Late);
    let mut run = bound::pool(&mut Meter::new(10), &keys, LAYOUT, Source::Middle(0), seeds, 0, true).unwrap();
    let each = run.before_answer(0).1;
    let len = names::bound::proof_len(&run.group.values().d, LAYOUT, true);
    for place in [1, 6] {
        for proof in 1..4 {
            let mut request = each[place].clone();
            request[11 + HASH + proof * len - 32 * FOLD] |= 0x80;
            assert_eq!(run.at(place).copy().step(&Step::Answer, &request).err(), Some(Malformed));
        }
        assert!(run.at(place).step(&Step::Answer, &each[place]).is_ok());
    }
}

/// In the bound forms too, the last reply of the engine goes to Roots and each other one to Coins.
#[test]
fn the_bound_engine_takes_each_reply_in_turn() {
    for form in FORMS {
        let mut run = ready_as(form, 1, 2, Source::Engine);
        let log = run.at(1).log.clone().unwrap();
        let last = log.iter().position(|x| matches!(x.0, Step::Roots)).unwrap();
        // The reply before the last also has 32 bytes.
        assert_eq!(log[last - 1].1.len(), 32);
        for at in [1, last - 1, last] {
            let (step, reply, _) = &log[at];
            let other = if at == last { Step::Coins } else { Step::Roots };
            let mut copy = run.at(1).copy_before(log.len() - at);
            assert_eq!(copy.pool.roots_due(), at == last);
            assert_eq!(copy.step(&other, reply).err(), Some(Refused));
            assert_eq!(copy.step(step, reply).err(), Some(Refused));
            assert!(run.at(1).copy_before(log.len() - at).step(step, reply).is_ok());
            // The call out of turn reads nothing of its reply.
            for false_reply in [&[0; 32][..], &[]] {
                let mut copy = run.at(1).copy_before(log.len() - at);
                assert_eq!(copy.step(&other, false_reply).err(), Some(Refused));
            }
        }
        for (reply, why) in [(&log[last].1[1..], Malformed), (&[0; 32][..], Test)] {
            let mut copy = run.at(1).copy_before(log.len() - last);
            assert_eq!(copy.step(&Step::Roots, reply).err(), Some(why));
            assert_eq!(copy.step(&Step::Roots, &log[last].1).err(), Some(Refused));
        }
    }
}

/// In the plain form too, a call out of turn reads nothing of its reply.
#[test]
fn the_engine_reads_no_reply_out_of_turn() {
    let keys = small();
    let (mut c, request) = Coordinator::new(keys[0].group().clone(), keys[0].set(), LAYOUT).unwrap();
    let name = |p: usize| Pool::name(keys[p].clone(), &request, LAYOUT, &[p as u8; 64]).unwrap();
    let (mut pools, fresh): (Vec<_>, Vec<_>) = (0..5).map(name).unzip();
    let list = c.named(&fresh).unwrap();
    let mut early = name(0).0;
    assert!(early.start(&list).is_ok());
    assert_eq!(early.roots(&[], &[1; 32]).err(), Some(Refused));
    let mut sent: Vec<_> = pools.iter_mut().map(|p| p.start(&list).unwrap()).collect();
    let last = loop {
        match c.coins(&sent).unwrap() {
            After::Coins(m) => sent = pools.iter_mut().map(|p| p.coins(&m).unwrap()).collect(),
            After::Roots(each) => break each,
        }
    };
    assert_eq!([pools[0].coins(&[0; 32]).err(), pools[1].coins(&[]).err()], [Some(Refused); 2]);
    assert_eq!(pools[2].roots(&[0; 32], &[1; 32]).err(), Some(Test));
    assert!(pools[3].roots(&last[3], &[1; 32]).is_ok());
}

/// (B4). A signer that sealed zeros does not answer, also if it leaves out the test on paths, which zeros would fail.
#[cfg(feature = "lab")]
#[test]
fn a_signer_that_sealed_zeros_does_not_answer() {
    use pingo::lab::{Cheat, Lie};
    for form in FORMS {
        for (slip, end) in [(0, None), (3, Some(Test))] {
            let mut run = ready_as(form, 2, 2, Source::Middle(0));
            let lie = Lie::Slip(slip);
            run.at(1).pool.cheat(Cheat { lie, own_salt: true, no_paths: true, ..Cheat::default() });
            let (mut s, each) = run.before_prove(0);
            let mut sent = run.all(&Step::Prove, &each).unwrap();
            sent[1][64] ^= 1;
            let each = run.coordinator.proved(&mut s, &sent).unwrap().unwrap();
            assert_eq!(run.at(1).step(&Step::Answer, &each[1]).err(), end);
        }
    }
}

/// (C3) in the bound forms. The long kappa comes from module lab.
#[cfg(feature = "lab")]
#[test]
fn a_long_kappa_ends_a_bound_pool() {
    for form in FORMS {
        let mut run = ready_as(form, 2, 2, Source::Middle(0));
        let log = run.at(1).log.clone().unwrap();
        for long_kappa in [false, true] {
            let mut copy = run.at(1).copy_before(log.len() - 1);
            copy.pool.cheat(pingo::lab::Cheat { long_kappa, ..Default::default() });
            assert_eq!(copy.step(&log[1].0, &log[1].1).err(), long_kappa.then_some(Abort::Own));
            assert_eq!(copy.step(&log[2].0, &log[2].1).err(), long_kappa.then_some(Refused));
        }
    }
}

/// The keys of a set, where place 1 holds a part of B or lacks its turns. No load gives such a key.
fn keys_with(part: i64, turns: bool) -> Vec<Arc<Key>> {
    let (row, set) = (params::row(5, 7, 3).unwrap(), [0, 2, 3, 5, 6]);
    let (dealt, mut other) =
        (keys::pieces(&row, &[], &[2; 64]).unwrap(), keys::pieces(&row, &[], &[2; 64]).unwrap());
    Arc::get_mut(&mut other.group).unwrap().d.b /= part;
    let mut keys: Vec<Key> = set.iter().map(|&i| dealt.store(i).key(&set).unwrap()).collect();
    let (g, store) = (&dealt.group, dealt.store(2));
    let turn = |active: u64| {
        let both = store.shares(&[active]).ok().filter(|_| turns)?.remove(0);
        Turn::dealt(g, &both.0, &both.1).ok()
    };
    let own = (0..row.turns()).map(|t| turn(g.active(&set, t))).collect();
    keys[1] = Key::dealt(other.group, &set, 1, store.group_seeds(&set).unwrap(), own);
    keys.into_iter().map(Arc::new).collect()
}

/// A signer whose pad has no room stops at Score, and one that lacks a turn stops at Roots.
#[test]
fn a_signer_stops_on_a_key_that_does_not_serve() {
    let (seeds, source) = (Seeds::Fixed("edges"), Source::Middle(0));
    let cases = [(1, true, None), (8, true, Some(("score", "Own"))), (1, false, Some(("roots", "Refused")))];
    for (part, turns, end) in cases {
        let keys = keys_with(part, turns);
        let (mut meter, mut ends) = (Meter::new(7), Vec::new());
        let plain = common::pool(&mut meter, &keys, LAYOUT, source, seeds, 0, &|_, _| {});
        ends.push(plain.and_then(|mut run| run.block(&mut meter, CTX, MSG)));
        for form in FORMS {
            let run = bound::pool(&mut meter, &bind_as(&keys, form), LAYOUT, source, seeds, 0, false);
            ends.push(run.and_then(|mut run| run.block(&mut meter, CTX, MSG)));
        }
        for got in ends {
            match (got, end) {
                (Ok(_), None) => {}
                (Err(Fail::Party(step, 1, why)), Some(x)) if step == x.0 && why.contains(x.1) => {}
                (got, _) => panic!("{part} {turns} {:?}", got.err()),
            }
        }
    }
}

/// The coordinator refuses a long context, a false sd and a score of more than 13 bits.
#[test]
fn the_coordinator_tests_context_sd_and_scores() {
    for (len, end) in [(255, None), (256, Some(Refused))] {
        let mut run = passing();
        let sent = run.commits(0);
        let block = run.coordinator.committed(0, &sent).unwrap();
        assert_eq!(run.coordinator.reveal(block, &vec![0; len], MSG).err(), end);
    }
    let mut run = passing();
    let (mut s, each) = run.before_reveal(0);
    let sent = run.reveals(&each).unwrap();
    let request = run.coordinator.revealed(&mut s, &sent).unwrap();
    let scores = run.scores(0, &request).unwrap();
    let c = &run.coordinator;
    for a in 0..3 {
        let mut long = scores.clone();
        long[a][1] |= 0x20;
        assert_eq!([c.passing(&s, &long).err(), c.scored(&mut s, &long).err()], [Some(Malformed); 2]);
        let mut other = sent.clone();
        other[a][SD - 1] ^= 1;
        c.revealed(&mut s, &other).unwrap();
        assert_eq!(c.scored(&mut s, &scores).err(), Some(Test));
        c.revealed(&mut s, &sent).unwrap();
    }
    assert!(c.passing(&s, &scores) == Ok(2) && c.scored(&mut s, &scores).unwrap().is_some());
}

/// The same for the coordinator of the bound forms, with its counts, lengths and order of steps.
#[test]
fn the_bound_coordinator_tests_counts_order_and_values() {
    use pingo::bound::Coordinator;
    for form in FORMS {
        let mut run = ready_as(form, 2, 2, Source::Middle(0));
        let new = |set: &[usize], layout| Coordinator::new(&run.group, set, layout, &[1; 32]);
        assert_eq!(new(&run.set[1..], LAYOUT).err(), Some(Refused));
        assert_eq!(new(&run.set, Layout { blocks: 0, ..LAYOUT }).err(), Some(Refused));
        let mut fresh = new(&run.set, LAYOUT).unwrap().0;
        assert_eq!(fresh.named(&vec![vec![0; 32]; 4]).err(), Some(Malformed));
        assert_eq!(fresh.named(&vec![vec![0; 33]; 5]).err(), Some(Malformed));
        assert!(fresh.named(&vec![vec![0; 32]; 5]).is_ok());

        let (mut s, each) = run.before_reveal(0);
        assert_eq!(run.coordinator.scored_from(&mut s, &vec![vec![0; 4]; 3], 0).err(), Some(Refused));
        let sent = run.all(&reveal(), &each).unwrap();
        let each = run.coordinator.revealed(&mut s, &sent).unwrap();
        let scores = run.active(0, &Step::Score, &each).unwrap();
        let c = &run.coordinator;
        assert_eq!([c.unsealed(&s, &sent).err(), c.proved(&mut s, &sent).err()], [Some(Refused); 2]);
        assert_eq!(c.scored_from(&mut s, &scores[1..], 0).err(), Some(Malformed));
        assert_eq!(c.scored_from(&mut s, &[&scores[..], &scores[..1]].concat(), 0).err(), Some(Malformed));
        for a in 0..3 {
            let changes: [fn(&mut Vec<u8>); 3] = [|m| m.push(0), |m| m.truncate(3), |m| m[1] |= 0x20];
            for change in changes {
                let mut other = scores.clone();
                change(&mut other[a]);
                assert_eq!(c.scored_from(&mut s, &other, 0).err(), Some(Malformed));
            }
            let mut other = sent.clone();
            other[a][64] ^= 1;
            c.revealed(&mut s, &other).unwrap();
            assert_eq!(c.scored_from(&mut s, &scores, 0).err(), Some(Test));
            c.revealed(&mut s, &sent).unwrap();
        }
        assert!(c.scored_from(&mut s, &scores, 0).unwrap().is_some());
    }
}
