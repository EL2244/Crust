//! Hostile bytes at holders, in searches and before the judge: no panic, and no honest holder is named.
mod common;

use common::dead::{At, Cheat, End, Group, More, Play, play};
use common::firm::{Batch, Moves, crews, some, terms};
use common::moves::SEEDS;
use common::ran::{self, Role, World, flip, sheet};
use common::{KID, dealt};
use mldsa::keccak::Stream;
use seed_engine::firm::account::{self, Record};
use seed_engine::firm::certificate::{self, judge};
use seed_engine::firm::claims::{SIGNATURE_BYTES, Tag};
use seed_engine::firm::dispute::key_point;
use seed_engine::firm::spot::{Class, Signed, Spot};
use seed_engine::firm::tally::Birth;
use seed_engine::firm::{Data, Fault};
use seed_engine::hash;
use seed_engine::program::members;
use seed_engine::run::Run;

/// One of seven changes, among the first top bytes.
fn change(b: &[u8], top: usize, s: &mut Stream) -> Vec<u8> {
    let (mut out, [kind, at, x]) = (b.to_vec(), [0; 3].map(|_| hash::below_q(s) as usize));
    let at = at % top.min(b.len()).max(1);
    match kind % 7 {
        _ if b.is_empty() => out.push(x as u8),
        0 => out[at] ^= 1 << (x % 8),
        1 => out[at] = x as u8,
        2 => out.truncate(at),
        3 => out.extend(vec![x as u8; 1 + x % 70]),
        4 => out[at..].iter_mut().take(1 + x % 40).for_each(|y| *y = 255),
        5 => out[at..].iter_mut().take(1 + x % 40).for_each(|y| *y = 0),
        _ => out.rotate_left(at),
    }
    out
}

/// A corrupt prover signs any tail. Holders refuse, or their values name nobody else.
#[test]
fn signed_tails_of_any_form() {
    for (f, online) in [(1, 0b1111), (1, 0b1101), (2, 0b1101111)] {
        let p = ran::Play::new(f, online, 1, true, 2);
        let (mut w, s, mut answered) = (World::new(&p.t), &mut hash::oracle("hostile/tails", &[]), 0);
        let run = ran::run(&w.keys, &p, 0, &flip(2, 2)).unwrap();
        let at = |keys, role| sheet(keys, &[(&p, &run)], None, 0, role, 0).unwrap();
        let (own, shadow) = (at(&w.keys, Role::Holder(0)), at(&w.keys, Role::Own));
        let message = account::prove(&mut w.signers[0], &w.keys[0], &ran::KID, b"c", own, shadow).unwrap();
        let held = account::summarize(&w.roster, &ran::KID, b"c", at(&w.keys, Role::Kept), &message).unwrap();
        let len = held.tail.len() - SIGNATURE_BYTES;
        for _ in 0..60 {
            let mut tail = change(&held.tail[..len], len, s);
            let summary = hash::digest("seed-engine/firm-summary", &[&ran::KID, &[1, 0, 0, 0], b"c", &tail]);
            tail.extend(w.signers[0].sign(&ran::KID, Tag::Summary, &summary, &[]));
            let _ = account::rings(&tail);
            let ask = |l: usize| {
                account::answer(&w.roster, &w.keys[l], &ran::KID, b"c", &tail, at(&w.keys, Role::Holder(l)))
            };
            let all: Vec<_> = (1..p.t.n).map(|l| (l, ask(l))).collect();
            assert!(all.iter().all(|x| x.1.is_ok() == all[0].1.is_ok()));
            if all[0].1.is_ok() {
                let list: Vec<_> = all.iter().map(|(l, x)| (*l, x.clone().unwrap())).collect();
                assert_eq!(account::decide(&p.t, &held, &list).named & !1, 0);
                answered += 1;
            }
            let bent = change(&message, message.len(), s);
            let end = account::summarize(&w.roster, &ran::KID, b"c", at(&w.keys, Role::Kept), &bent).err();
            assert!(bent == message || matches!(end, Some(Fault::Late(1) | Fault::Named(1))));
        }
        let record = Record::of_relay(&run.relay, 2).unwrap().encode();
        (0..2000).for_each(|_| _ = Record::decode(&change(&record, 8, s)));
        assert!(answered > 5);
    }
}

#[test]
fn answers_of_any_form_in_a_search() {
    for (f, m) in [(1, 3), (1, 4), (2, 6), (2, 7)] {
        let t = terms(f);
        let (mut g, p) = (Group::new(dealt(&t, SEEDS)), some(&t, m));
        for program in [Play::First(Batch::new(&t, p, 300)), Play::Second(More::new(&t, p))] {
            let (wires, s) = (program.plan().all_wires(), &mut hash::oracle("hostile/answers", &[]));
            for case in 0..40 {
                let (mut all, list, [a, b]) =
                    (crews(&g.keys, p), members(p), [0; 2].map(|_| hash::below_q(s)));
                let (i, (w, _, _, ready), mut asked) = (case % m, wires[a as usize % wires.len()], 0);
                let who = 1 << list[i] | 1 << list[(i + f - 1) % m];
                if case % 3 == 0 {
                    all[i].spoil(list[i], case);
                }
                let alter = &mut |step, _, run: &mut Run| match run.points_mut(w) {
                    Data::Words(x) if step == ready + 2 => x[0] ^= 1,
                    Data::Residues(x) if step == ready + 2 => x[0] = (x[0] + 1) % 1021,
                    _ => {}
                };
                let answer = &mut |_, _: &[u8], _: &mut Run, x: Vec<u8>| {
                    asked += 1;
                    Some(if asked > b % 9 { change(&x, x.len(), s) } else { x })
                };
                let sent = &mut |_, _, _: &mut Run, _: &mut Vec<u8>| {};
                let cheat = Cheat { who, rules: 0, carried: 0, points: 0, alter, sent, answer };
                match play(&mut g, &all, &program, cheat).end {
                    End::Ready => {}
                    End::Out(Fault::Named(x) | Fault::Late(x)) | End::Accounts(_, x) => {
                        assert!(x != 0 && x & !who == 0)
                    }
                    other => panic!("{other:?}"),
                }
            }
        }
    }
}

/// Holder 1 has a false key with holder 0. Changed requests open no other key, and changed certificates name no other.
#[test]
fn requests_and_certificates_of_any_form() {
    let t = terms(1);
    let (mut g, b) = (Group::new(dealt(&t, SEEDS)), Batch::new(&t, 15, 100));
    let (mut all, coin, program) =
        (crews(&g.keys, 15), b.plan.coins()[1], Play::First(Batch::new(&t, 15, 100)));
    assert_eq!(all[1].spoil(1, 0), 3);
    let moves = Moves { rules: 0, alter: &mut |_, _, _| {}, sent: &mut |_, _, _| {}, lie: &mut |_, _, _| {} };
    let mut runs = common::firm::batch(&g.keys, &all, &b, 0, moves).runs;
    let n = [coin.number() as u32, 0, 3, 0, 0];
    let q: Vec<_> = [8, 0].into_iter().chain(n.iter().flat_map(|x| x.to_le_bytes())).collect();
    let split = |by, x: Vec<u8>| Signed { by, values: x[..32].to_vec(), signature: x[32..].to_vec() };
    let claims = [0, 1].map(|j| {
        runs[j].open_batch().unwrap();
        split(j, runs[j].claim(&g.keys[j], (&mut g.signers[j], &KID), &At(&program, j, 0), &q).unwrap())
    });
    let (rid, round, setup) = (runs[0].rid(), b.plan.round(coin), g.keys[0].name);
    let view = runs[0].views()[round - 1];
    let spot = Spot { rid, set: 3, class: Class::Bits, round, view, first: 0, count: 256, step: 1 };
    let (request, s) = (spot.request(&claims), &mut hash::oracle("hostile/judge", &[]));
    let mut sign = |j: usize| certificate::sign_point(&mut g.signers[j], &g.keys[j], &g.roster, &request);
    let points: Vec<_> = [0, 2, 3].map(|j| split(j, sign(j).unwrap())).into();
    let good = certificate::of_key(&spot, &claims[1], &points);
    assert_eq!(judge(&t, &setup, &g.roster, &good), Ok(2));
    assert!(judge(&t, &setup, &g.roster, &certificate::of_key(&spot, &claims[0], &points)).is_err());
    let point = key_point(&g.keys[2], &g.roster, &request).unwrap();
    for case in 0..1500 {
        let top = if case % 2 == 0 { 200 } else { usize::MAX };
        let other = key_point(&g.keys[2], &g.roster, &change(&request, top, s));
        assert!(other.is_err() || other.as_ref() == Ok(&point));
        assert!(matches!(judge(&t, &setup, &g.roster, &change(&good, top, s)), Err(_) | Ok(2)));
        let mut account = change(&good, top, s);
        account.insert(0, 0);
        assert!(judge(&t, &setup, &g.roster, &account).is_err());
        let _ = Birth::decode(&KID, &setup, &change(&request[..200], 200, s));
    }
    // Cheaters sign the farthest values that a spot admits, and a judge still ends.
    let far = Spot { class: Class::Long, first: (1 << 22) - 1, count: 1, ..spot };
    assert!(Spot::decode(&t, &far.encode()).is_ok());
    assert!(Spot::decode(&t, &Spot { first: 1 << 22, ..far }.encode()).is_err());
    let wide = |first| Spot::decode(&t, &Spot { class: Class::Wide, first, ..far }.encode()).is_ok();
    assert!(wide((1 << 22) - 1) && !wide(1 << 22));
    let list: Vec<_> = points.iter().map(|x| x.values.clone()).collect();
    assert_eq!(far.named((&t, &setup), &claims[1..], 0b1101, &list), Some(2));
}
