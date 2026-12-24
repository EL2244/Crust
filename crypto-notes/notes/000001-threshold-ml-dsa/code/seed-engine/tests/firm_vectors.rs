//! Firm batches, runs, accounts, an audit and a search on fixed seeds.
mod common;

use common::dead::{Cheat, Group, More, Play, play};
use common::dealt;
use common::firm::{Attempt, Batch, Moves, batch, crews, run, some, terms};
use common::ran::{self, Role, World, audited, flip, none, sheet};
use common::rings_firm::{self, Star, Wide};
use harness::Vectors;
use harness::seed::Seeds;
use seed_engine::firm::Data;
use seed_engine::firm::account;
use seed_engine::keys::{Long, Terms};
use seed_engine::program::members;
use seed_engine::run::Run;

#[test]
fn firm() {
    let head =
        "The programs in tests/common/firm.rs, ran.rs and dead.rs on dealt keys. Long values are digests.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/firm.txt"), head);
    for (f, m, long) in [(1, 3, Long::Aes), (1, 4, Long::Keccak), (2, 6, Long::Aes), (4, 13, Long::Aes)] {
        let (t, name) = (Terms { long, ..terms(f) }, format!("{m} of {}, {long:?}", 3 * f + 1));
        let (keys, p) = (dealt(&t, Seeds::Fixed("vectors")), some(&t, m));
        let (mut sent, mut replies) = (Vec::new(), Vec::new());
        for kind in ["batch", "run"] {
            let up = &mut |_, x: &mut [Vec<u8>], _: &mut [Run]| sent.extend(x.concat());
            let down = &mut |_, _: &[Vec<u8>], x: &mut [Vec<u8>]| replies.extend(x.concat());
            let moves = Moves { rules: 0, alter: &mut |_, _, _| {}, sent: up, lie: down };
            let last = match kind {
                "batch" => batch(&keys, &crews(&keys, p), &Batch::new(&t, p, 300), 0, moves).relay.digest(),
                _ => run(&keys, &Attempt::new(&t, t.slots, 0), p, 0, moves).1.relay.digest(),
            };
            v.bytes(&format!("{name}, {kind}, last digest"), &last);
            v.digest(&format!("{name}, {kind}, messages"), &std::mem::take(&mut sent));
            v.digest(&format!("{name}, {kind}, replies"), &std::mem::take(&mut replies));
        }
    }
    for (f, online) in [(1, 0b1111), (2, 0b1011011)] {
        let plays = [ran::Play::new(f, online, 1, true, 1), ran::Play::new(f, online, 1, false, 2)];
        let (mut w, c) = (World::new(&plays[0].t), members(online)[1]);
        let failed = ran::run(&w.keys, &plays[0], 0, &flip(2, c)).unwrap();
        let (closed, audit) = audited(&w, &plays[1..], &[&flip(plays[1].plan.rounds(), c)], &none, None);
        v.bytes(&format!("{online:b}, audit, last digest"), &audit.1.relay.digest());
        for (kind, runs, audit) in
            [("check", (&plays[0], &failed), None), ("audit", (&plays[1], &closed[0]), Some(&audit))]
        {
            let at = |role| sheet(&w.keys, &[runs], audit, 0, role, 0).unwrap();
            let (own, shadow) = (at(Role::Holder(0)), at(Role::Own));
            let message =
                account::prove(&mut w.signers[0], &w.keys[0], &ran::KID, b"c", own, shadow).unwrap();
            let held = account::summarize(&w.roster, &ran::KID, b"c", at(Role::Kept), &message).unwrap();
            let value =
                account::answer(&w.roster, &w.keys[2], &ran::KID, b"c", &held.tail, at(Role::Holder(2)))
                    .unwrap();
            v.digest(&format!("{online:b}, account after the {kind}, message of 0"), &message);
            v.bytes(&format!("{online:b}, account after the {kind}, summary"), &held.summary);
            v.bytes(&format!("{online:b}, account after the {kind}, value of 2"), &value);
        }
    }
    for (f, m) in [(1, 4), (2, 5)] {
        let t = terms(f);
        let (mut g, p) = (Group::new(dealt(&t, Seeds::Fixed("vectors"))), some(&t, m));
        for (number, program) in
            [Play::First(Batch::new(&t, p, 300)), Play::Second(More::new(&t, p))].iter().enumerate()
        {
            let (mut all, c, mut log) = (crews(&g.keys, p), members(p)[1], Vec::new());
            all[1].spoil(c, 3 * number);
            let answer = &mut |_, q: &[u8], _: &mut Run, x: Vec<u8>| {
                log.extend([q, &x].concat());
                Some(x)
            };
            let (alter, sent) = (&mut |_, _, _: &mut Run| {}, &mut |_, _, _: &mut Run, _: &mut Vec<u8>| {});
            let r = play(
                &mut g,
                &all,
                program,
                Cheat { who: 1 << c, rules: 0, carried: 0, points: 0, alter, sent, answer },
            );
            v.text(&format!("{m} preparers, program {number}, search"), &format!("{:?} {:?}", r.path, r.end));
            v.digest(&format!("{m} preparers, program {number}, questions and claims of {c}"), &log);
        }
    }
    let play = ran::Play::new(1, 0b1111, 2, true, 3);
    let mut w = World::new(&play.t);
    let failed = ran::run(&w.keys, &play, 0, &flip(2, 1)).unwrap();
    let at = |role| sheet(&w.keys, &[(&play, &failed)], None, 0, role, 0).unwrap();
    let (own, shadow) = (at(Role::Holder(0)), at(Role::Own));
    let message = account::prove(&mut w.signers[0], &w.keys[0], &ran::KID, b"c", own, shadow).unwrap();
    let held = account::summarize(&w.roster, &ran::KID, b"c", at(Role::Kept), &message).unwrap();
    v.digest("two attempts, account after the check, message of 0", &message);
    v.bytes("two attempts, account after the check, summary", &held.summary);
    // A false point of a left and of a right factor leads to a cut of X and of Y.
    let t = terms(1);
    let (mut g, p) = (Group::new(dealt(&t, Seeds::Fixed("vectors"))), some(&t, 3));
    let (program, all) = (Play::First(Batch::new(&t, p, 300)), crews(&g.keys, p));
    let Play::First(b) = &program else { unreachable!() };
    for (side, w) in [b.dots[0].0, b.dots[0].1].into_iter().enumerate() {
        let (mut log, mut cuts) = (Vec::new(), Vec::new());
        let alter = &mut |step, j, run: &mut Run| {
            if let (2, true, Data::Words(x)) = (step, j == members(p)[1], run.points_mut(w)) {
                x[0] ^= 1;
            }
        };
        let answer = &mut |_, q: &[u8], _: &mut Run, x: Vec<u8>| {
            cuts.extend((q[0] == 2).then_some(q[2]));
            log.extend([q, &x].concat());
            Some(x)
        };
        let sent = &mut |_, _, _: &mut Run, _: &mut Vec<u8>| {};
        let cheat = Cheat { who: p, rules: 0, carried: 0, points: 0, alter, sent, answer };
        let r = common::dead::play(&mut g, &all, &program, cheat);
        assert_eq!(cuts.first(), Some(&(side as u8)));
        v.text(&format!("3 preparers, factor {side}, search"), &format!("{:?} {:?}", r.path, r.end));
        v.digest(&format!("3 preparers, factor {side}, questions and claims"), &log);
    }
    v.finish();
}

#[test]
fn rings() {
    let head = "The programs in tests/common/rings_firm.rs on dealt keys. Long values are digests.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/firm-rings.txt"), head);
    for (f, m, long) in [(1, 3, Long::Aes), (1, 4, Long::Keccak), (2, 6, Long::Aes), (4, 13, Long::Aes)] {
        let (t, name) = (Terms { long, ..terms(f) }, format!("{m} of {}, {long:?}", 3 * f + 1));
        let (keys, p) = (dealt(&t, Seeds::Fixed("vectors")), some(&t, m));
        for kind in ["batch", "run"] {
            let mut sent = Vec::new();
            let up = &mut |_, x: &mut [Vec<u8>], _: &mut [Run]| sent.extend(x.concat());
            let moves = Moves { rules: 0, alter: &mut |_, _, _| {}, sent: up, lie: &mut |_, _, _| {} };
            let end = match kind {
                "batch" => rings_firm::batch(&keys, &crews(&keys, p), &Wide::new(&t, p, 300), 0, moves),
                _ => Star::new(&keys, p, 2, 2).run(&keys, 0, moves),
            };
            v.bytes(&format!("{name}, {kind}, last digest"), &end.relay.digest());
            v.digest(&format!("{name}, {kind}, messages"), &sent);
        }
    }
    v.finish();
}
