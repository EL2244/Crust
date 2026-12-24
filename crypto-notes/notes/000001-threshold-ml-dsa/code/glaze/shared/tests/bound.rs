//! The bound form: whole signatures, and refusals of its steps beside twins that pass.
#![allow(clippy::type_complexity)]
#[allow(dead_code)]
mod common;
use common::bound::{self, BUILD, Step, bind, passing, reveal};
use common::rig::{CTX, MSG, small};
use common::{Fail, Source, approval, keys};
use glaze::draw::Draw;
use harness::Meter;
use harness::seed::Seeds;
use pingo::Abort::{self, Malformed, Refused, Test};
use pingo::bound::{Key, Pool};
use pingo::engine::Layout;
use pingo::names::{self, HASH, SD};
use pingo::{hash, latent, params, stream};

/// Signs until the pool is used up, and gives the number of signatures.
fn signs(keys: &[Key], layout: Layout, source: Source, ahead: bool) -> usize {
    let mut meter = Meter::new(13);
    let mut run =
        bound::pool(&mut meter, keys, layout, source, Seeds::Fixed("bound"), 0, false).expect("a pool");
    run.ahead = ahead;
    for count in 0.. {
        match run.sign(&mut meter, CTX, format!("message {count}").as_bytes()) {
            Ok(_) => {}
            Err(Fail::Exhausted) => return count,
            Err(why) => panic!("{why:?}"),
        }
    }
    unreachable!()
}

fn dealt(t: usize, n: usize, active: usize, set: &[usize]) -> Vec<Key> {
    bind(&common::dealt(&params::row(t, n, active).unwrap(), set, Seeds::Fixed("bound")).1)
}

#[test]
fn rows_sign() {
    let layout = |blocks, attempts| Layout { blocks, attempts };
    assert!(signs(&dealt(5, 7, 3, &[1, 2, 4, 5, 6]), layout(15, 2), Source::Middle(0), false) >= 13);
    assert!(signs(&dealt(5, 5, 3, &[0, 1, 2, 3, 4]), layout(5, 1), Source::Middle(0), true) >= 3);
    assert!(signs(&dealt(5, 7, 5, &[0, 1, 3, 4, 6]), layout(6, 4), Source::Engine, false) >= 3);
    assert!(signs(&dealt(7, 10, 4, &[0, 2, 3, 4, 6, 8, 9]), layout(7, 6), Source::Engine, true) >= 2);
    let set = [0, 1, 2, 4, 6, 8, 9, 11, 12];
    assert!(signs(&dealt(9, 13, 7, &set), layout(3, 1), Source::Middle(0), false) >= 1);
}

#[test]
fn a_generated_key_signs() {
    let (row, set) = (params::row(5, 7, 3).unwrap(), [0, 1, 3, 5, 6]);
    let make =
        |run| keys::make_bound(&mut Meter::new(7), &row, bound::form(), Seeds::Fixed("bound"), run).ok();
    let stores = (0..4).find_map(make).expect("a key").1;
    let keys: Vec<Key> = set.iter().map(|&i| stores[i].key(&set).unwrap()).collect();
    assert!(signs(&keys, Layout { blocks: 5, attempts: 4 }, Source::Engine, false) >= 2);
}

/// The string of Name reads the own seed, the party, the build and the bytes, so known bytes do not give it.
#[test]
fn the_name_reads_seed_build_and_bytes() {
    let layout = Layout { blocks: 2, attempts: 2 };
    let request = [names::request(small()[0].set(), layout), vec![5; 32]].concat();
    let name = |place: usize, build: &[u8; 32], fresh: u8| {
        Pool::name(&Key::dealt(small()[place].clone(), bound::form(), build), &request, layout, &[fresh; 64])
            .unwrap()
            .1
    };
    let (own, party) = (&small()[1].pairs[1], hash::number(small()[1].set()[1]));
    assert_eq!(name(1, &BUILD, 1), hash::bytes::<32>("pingo/fresh", &[own, &party, &BUILD, &[1; 64]]));
    let others = [name(1, &BUILD, 2), name(1, &[8; 32], 1), name(2, &BUILD, 1)];
    assert!(others.iter().all(|x| *x != name(1, &BUILD, 1)));
    let key = &bind(small())[1];
    assert_eq!(Pool::name(key, &request, Layout { blocks: 1, ..layout }, &[1; 64]).err(), Some(Refused));
    assert_eq!(Pool::name(key, &request[1..], layout, &[1; 64]).err(), Some(Malformed));
    assert_eq!(Pool::name(key, &request[..31], layout, &[1; 64]).err(), Some(Malformed));
    assert_eq!(Pool::name(key, &request[..14], layout, &[1; 64]).err(), Some(Malformed));
}

#[test]
fn steps_of_a_pool_run_once_and_in_order() {
    let steps = [
        Step::Start,
        Step::Coins,
        Step::Roots,
        Step::Listed,
        Step::Dealt(vec![0; 4]),
        Step::Toss,
        Step::Ready,
        Step::Echo,
    ];
    for step in &steps {
        let mut run = passing();
        assert!(run.at(0).copy().step(&Step::Commit, &[0, 0]).is_ok());
        assert_eq!(run.at(0).step(step, &[0; 96]).err(), Some(Refused));
        assert_eq!(run.at(0).step(&Step::Commit, &[0, 0]).err(), Some(Refused));
        assert_eq!(run.at(0).pool.stored(), 0);
    }
    let mut early = passing().at(0).copy_before(1);
    assert_eq!(early.step(&Step::Commit, &[0, 0]).err(), Some(Refused));
}

#[test]
fn steps_of_a_block_run_once_and_in_order() {
    let mut run = passing();
    assert_eq!(run.at(0).step(&Step::Commit, &[2, 0]).err(), Some(Refused));
    assert_eq!(run.at(1).step(&Step::Commit, &[1, 0, 0]).err(), Some(Malformed));
    assert_eq!(run.at(1).step(&Step::Commit, &[1, 0]).err(), Some(Refused));
    assert_eq!(run.at(0).step(&Step::Commit, &[1, 0]).err(), Some(Refused));
    assert!(run.whole(0).all());
    let steps = [Step::Commit, reveal(), Step::Score, Step::Prove, Step::Answer];
    for (place, order) in [(1, &[0, 1, 2, 3, 4][..]), (4, &[1, 3, 4][..])] {
        let log = run.at(place).log.clone().unwrap();
        let active = run.at(1).log.clone().unwrap();
        let request = |which: usize| match order.iter().position(|&w| w == which) {
            Some(at) => log[log.len() - order.len() + at].1.clone(),
            None => active[active.len() - 5 + which].1.clone(),
        };
        for done in 0..=order.len() {
            for wrong in (0..5).filter(|w| order.get(done) != Some(w)) {
                let mut copy = run.at(place).copy_before(order.len() - done);
                assert_eq!(
                    copy.step(&steps[wrong], &request(wrong)).err(),
                    Some(Refused),
                    "{place} {done} {wrong}"
                );
                if let Some(&next) = order.get(done) {
                    assert_eq!(copy.step(&steps[next], &request(next)).err(), Some(Refused));
                }
            }
            if let Some(&next) = order.get(done) {
                let mut copy = run.at(place).copy_before(order.len() - done);
                copy.pool.close(0);
                assert_eq!(copy.step(&steps[next], &request(next)).err(), Some(Refused));
            }
        }
    }
}

#[test]
fn reveal_tests_approval_and_request() {
    let mut run = passing();
    let each = run.before_reveal(0).1;
    let cases: [(usize, fn(&mut Vec<u8>), Abort); 6] = [
        (1, |m| m[2 + 64] ^= 1, Refused),
        (1, |m| m[2 + 127] ^= 1, Refused),
        (1, |m| m.push(0), Malformed),
        (1, |m| m.truncate(m.len() - 1), Malformed),
        (3, |m| m.push(0), Malformed),
        (3, |m| m[0] = 2, Refused),
    ];
    for (place, change, why) in cases {
        let mut request = each[place].clone();
        change(&mut request);
        assert_eq!(run.at(place).copy().step(&reveal(), &request).err(), Some(why));
    }
    let long = |len| Step::Reveal(vec![0; len], MSG.to_vec());
    assert_eq!(run.at(1).copy().step(&long(256), &each[1]).err(), Some(Refused));
    assert!(run.at(1).copy().step(&long(255), &each[1]).is_ok());
    let (names, set) = ((run.group.values().did, *run.group.kid()), run.set.clone());
    let changes: [fn(&mut pingo::session::Approval); 7] = [
        |a| a.did[0] ^= 1,
        |a| a.did[63] ^= 1,
        |a| a.kid[0] ^= 1,
        |a| a.kid[63] ^= 1,
        |a| a.set[4] = 7,
        |a| a.set.truncate(4),
        |a| a.party += 1,
    ];
    for place in [0, 4] {
        for change in changes {
            let mut other = approval(&names, &set, set[place], CTX, MSG);
            change(&mut other);
            assert_eq!(run.at(place).pool.reveal_for(&each[place], &other).err(), Some(Refused));
        }
        assert!(run.at(place).step(&reveal(), &each[place]).is_ok());
    }
}

/// All five signers are active, and two of them are no keepers. One signer binds another message. Then no sd opens,
/// while in the plain form those of the two travel in the clear.
#[test]
fn no_seed_opens_on_split_contents() {
    let (set, layout) = ([0, 1, 3, 4, 6], Layout { blocks: 1, attempts: 1 });
    let plain = common::dealt(&params::row(5, 7, 5).unwrap(), &set, Seeds::Fixed("bound")).1;
    let (seeds, source) = (Seeds::Fixed("bound"), Source::Middle(0));
    for odd in 0..6 {
        let told = |p: usize| if p == odd { &b"another message"[..] } else { MSG };
        let mut run =
            bound::pool(&mut Meter::new(7), &bind(&plain), layout, source, seeds, 0, false).unwrap();
        let (mut s, each) = run.before_reveal(0);
        let step = |p: usize| Step::Reveal(CTX.to_vec(), told(p).to_vec());
        let sent: Vec<_> = (0..5).map(|p| run.at(p).step(&step(p), &each[p]).unwrap()).collect();
        let request = run.coordinator.revealed(&mut s, &sent).unwrap().swap_remove(0);
        let [pid, _, tr] = run.coordinator.names();
        let sd = |m: &[u8], a: usize| m[2 + SD * a..2 + SD * (a + 1)].try_into().unwrap();
        let opens = |a: usize| {
            names::bound::commit(pid, tr, 0, set[a], &sd(&request, a), 1).0
                == each[0][2 + 64 * a..66 + 64 * a]
        };
        assert_eq!((0..5).filter(|&a| opens(a)).count(), if odd < 5 { 0 } else { 5 });
        let mut run = common::pool(&mut Meter::new(7), &plain, layout, source, seeds, 0, &|_, _| {}).unwrap();
        let each = run.before_reveal(0).1;
        let sent: Vec<_> = (0..5).map(|p| run.reveal(p, &each[p], CTX, told(p)).unwrap()).collect();
        let name = |a: usize| names::input(run.coordinator.names()[0], &[0, set[a]]);
        let opens = |a: usize| {
            names::commit(&name(a), sent[a][..].try_into().unwrap(), 1).0 == each[0][2 + 64 * a..66 + 64 * a]
        };
        assert!(opens(3) && opens(4));
    }
}

#[test]
fn score_needs_each_gate_and_each_sd() {
    let mut run = passing();
    let (mut s, each) = run.before_reveal(0);
    let sent = run.all(&reveal(), &each).unwrap();
    let good = run.coordinator.revealed(&mut s, &sent).unwrap().swap_remove(1);
    let mut with = |change: &dyn Fn(&mut Vec<u8>)| {
        let mut request = good.clone();
        change(&mut request);
        run.at(1).copy().step(&Step::Score, &request).err()
    };
    assert_eq!(with(&|_| {}), None);
    let end = 2 + 3 * SD;
    // The sum lacks the gate of one signer, active or idle, or one bit of it is changed.
    for (from, at) in [(0, 0), (2, 32), (3, 32), (4, 32)] {
        assert_eq!(with(&|m| (0..32).for_each(|i| m[end + i] ^= sent[from][at + i])), Some(Test));
    }
    for at in [end, end + 17, end + 31, 2, 2 + SD, 1 + 2 * SD, end - 1] {
        assert_eq!(with(&|m| m[at] ^= 0x80), Some(Test));
    }
    // The own sd comes from the request, so the covered reply does not serve.
    assert_eq!(with(&|m| m[2 + SD..2 + 2 * SD].copy_from_slice(&sent[1][64..])), Some(Test));
    assert_eq!(with(&|m| m.push(0)), Some(Malformed));
    assert_eq!(with(&|m| m.truncate(end + 31)), Some(Malformed));
    for p in 0..5 {
        let mut long = sent.clone();
        long[p].push(0);
        assert_eq!(run.coordinator.revealed(&mut s, &long).err(), Some(Malformed));
    }
    assert_eq!(run.coordinator.revealed(&mut s, &sent[1..]).err(), Some(Malformed));
    assert_eq!(run.coordinator.revealed(&mut s, &[&sent[..], &sent[4..]].concat()).err(), Some(Malformed));
}

fn shift(m: &mut [u8], at: usize, by: u16) {
    let x = u16::from_le_bytes([m[at], m[at + 1]]).wrapping_add(by) & 8191;
    m[at..at + 2].copy_from_slice(&x.to_le_bytes());
}

/// A signer that refuses the call sends no pass.
#[test]
fn prove_tests_the_call() {
    let mut run = passing();
    let each = run.before_prove(0).1;
    let mut with = |place: usize, change: &dyn Fn(&mut Vec<u8>)| {
        let mut request = each[place].clone();
        change(&mut request);
        run.at(place).copy().step(&Step::Prove, &request).err()
    };
    assert!(with(1, &|_| {}).is_none() && with(4, &|_| {}).is_none() && with(4, &|m| m[2] = 1).is_none());
    assert!(with(1, &|m| shift(m, 4, 1)).is_none());
    assert_eq!(with(1, &|m| shift(m, 6, 1)), Some(Refused));
    assert_eq!(with(1, &|m| shift(m, 4, 4096)), Some(Refused));
    for place in [1, 4] {
        assert_eq!(with(place, &|m| m[2] = 2), Some(Refused));
        assert_eq!(with(place, &|m| m.push(0)), Some(Malformed));
        assert_eq!(with(place, &|m| m.truncate(m.len() - 1)), Some(Malformed));
    }
}

/// The seed of a pad reads the own seed, the names of pool, block and party, tr and the bytes of Commit. A pass reads
/// the pair key, the content, the attempt and both ends in order.
#[test]
fn draws_and_passes_read_their_names() {
    let mut run = passing();
    let (mut s, scores) = run.scored(1);
    let (key, [pid, _, tr]) = (&small()[2], run.coordinator.names().map(|x| *x));
    let party = key.set()[2];
    let view = [&tr[..], &Seeds::Fixed("rig").get::<32>("commit", party, 1)].concat();
    let parts: [&[u8]; 6] = [&key.pairs[2], &pid, &[1, 0], &hash::number(party), &[5], &view];
    let request = run.at(2).log.as_ref().unwrap().last().unwrap().1.clone();
    assert_eq!(request[2 + SD..2 + 2 * SD], hash::bytes::<SD>("pingo/draw", &parts));
    let each = run.coordinator.scored_from(&mut s, &scores, 1).unwrap().unwrap().1;
    let sent = run.all(&Step::Prove, &each).unwrap();
    let (input, mut pass) = (names::input(s.content(), &[1, party, key.set()[3]]), [0; 32]);
    stream::one("pingo/pass", &key.pairs[3], key.pair(3), &input).squeeze(&mut pass);
    assert_eq!(sent[2][32..64], pass);
}

/// A false pass spoils the proof that it seals, and the signers refuse it.
#[test]
fn each_pass_enters_the_seal() {
    let mut run = passing();
    let (mut s, each) = run.before_prove(0);
    let sent = run.all(&Step::Prove, &each).unwrap();
    let good = run.coordinator.unsealed(&s, &sent).unwrap();
    for (from, at) in [(0, 0), (2, 32), (3, 32), (4, 63)] {
        let mut other = sent.clone();
        other[from][at] ^= 1;
        let got = run.coordinator.unsealed(&s, &other).unwrap();
        assert!(got[0] == good[0] && got[2] == good[2] && got[1][..32] != good[1][..32]);
        let each = run.coordinator.proved(&mut s, &other).unwrap().unwrap();
        assert!((0..5).all(|p| run.at(p).copy().step(&Step::Answer, &each[p]).is_err()));
    }
    assert!((0..3).all(|a| sent[a][64..96] != good[a][..32]));
    for p in 0..5 {
        let mut short = sent.clone();
        short[p].pop();
        assert_eq!(run.coordinator.proved(&mut s, &short).err(), Some(Malformed));
    }
}

#[test]
fn answer_needs_the_passed_attempt_and_the_own_salt() {
    let mut run = passing();
    let (mut s, scores) = run.scored(0);
    let mut copies = passing();
    copies.scored(0);
    let each = run.coordinator.scored_from(&mut s, &scores, 0).unwrap().unwrap().1;
    run.all(&Step::Prove, &each).unwrap();
    // Copies of all signers give the true request of Answer for the other attempt.
    let each = run.coordinator.scored_from(&mut s, &scores, 1).unwrap().unwrap().1;
    let sent = copies.all(&Step::Prove, &each).unwrap();
    let other = run.coordinator.proved(&mut s, &sent).unwrap().unwrap();
    for place in 0..5 {
        assert!(copies.at(place).copy().step(&Step::Answer, &other[place]).is_ok());
        let why = if place < 3 { Test } else { Refused };
        assert_eq!(run.at(place).copy().step(&Step::Answer, &other[place]).err(), Some(why));
    }
    let mut with = |place: usize, change: &dyn Fn(&mut Vec<u8>)| {
        let mut request = other[place].clone();
        change(&mut request);
        copies.at(place).copy().step(&Step::Answer, &request).err()
    };
    for back in [1, 32] {
        assert_eq!(with(1, &|m| *m.iter_mut().rev().nth(back - 1).unwrap() ^= 1), Some(Test));
    }
    assert_eq!(with(1, &|m| m.truncate(31)), Some(Malformed));
    assert_eq!(with(1, &|m| m.insert(80, 0)), Some(Malformed));
    assert_eq!(with(4, &|m| m.push(0)), Some(Malformed));
    // The tests of the plain form stay: the attempt, the commitment hash, the own score and the paths.
    // The other attempt comes with the own score in place and a sum in the window.
    let sum = |k: usize| {
        scores.iter().fold(0u16, |s, x| s.wrapping_add(u16::from_le_bytes([x[2 * k], x[2 * k + 1]])))
    };
    let moved = |m: &mut Vec<u8>| {
        shift(m, 4 + HASH, sum(0).wrapping_sub(sum(1)));
        m[2] = 0;
    };
    assert_eq!(with(1, &moved), Some(Refused));
    assert_eq!(with(1, &|m| m[4] ^= 1), Some(Refused));
    assert_eq!(with(1, &|m| shift(m, 4 + HASH + 2, 1)), Some(Refused));
    assert_eq!(with(4, &|m| m[4 + HASH + 6] ^= 1), Some(Test));
}

/// The one loop for a radius keeps a try with chance 1/32 in each shell, so its count does not show the shell.
#[test]
fn one_loop_has_one_rate_in_all_shells() {
    let t = latent::twist(&[3; 64], 1, 2, 3);
    let mut f = latent::fix(&mut Draw::new("pingo/test", &[b"rate"]));
    for l in [0, 1, 10, 13, 15] {
        f.u = (params::TAILS[l] - 1).wrapping_sub(t.shift) & 0xffff_ffff;
        let mut tries = 0;
        for i in 0..400u16 {
            let new = || Draw::new("pingo/test", &[b"tries", &i.to_le_bytes()]);
            let (mut used, mut bytes) = (new(), vec![0; 31 * 1000 + 32]);
            assert_eq!(latent::draw(&mut used, &f, &t).shell, l);
            new().fill(&mut bytes);
            // A try reads 31 bytes, so the next bytes of the stream give the count.
            let next = used.key();
            tries += (1..=1000).find(|n| bytes[31 * n..31 * n + 32] == next).unwrap();
        }
        assert!((tries as f64 / 400.0 - 32.0).abs() < 7.0, "shell {l}: {tries}");
    }
}
