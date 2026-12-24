//! Firm batches, runs, accounts, audits and searches for
//! CT_EXAMPLE=firm CT_FEATURES=firm,lab ct.sh seed-engine.
#[path = "../tests/common/mod.rs"]
mod common;

use common::dead::{Cheat, Group, More, Play, play};
use common::dealt;
use common::firm::{Attempt, Batch, Moves, batch, crews, run, some, terms};
use common::ran::{self, Way, World, accounts, audited, flip, none};
use common::rings_firm::{self, Star, Wide};
use harness::seed::Seeds;
use seed_engine::keys::{Long, Terms};
use seed_engine::program::members;
use seed_engine::run::Run;

fn main() {
    for (f, m, long) in [(1, 3, Long::Keccak), (1, 4, Long::Aes), (2, 6, Long::Aes), (4, 13, Long::Aes)] {
        let t = Terms { long, ..terms(f) };
        let (keys, p) = (dealt(&t, Seeds::Fixed("ct")), some(&t, m));
        for kind in 0..4 {
            let (alter, sent, lie) = (
                &mut |_, _, _: &mut Run| {},
                &mut |_, _: &mut _, _: &mut _| {},
                &mut |_, _: &_, _: &mut _| {},
            );
            let moves = Moves { rules: 0, alter, sent, lie };
            let end = match kind {
                0 => batch(
                    &keys,
                    &crews(&keys, p),
                    &Batch::new(&t, p, if f == 2 { 40_000 } else { 300 }),
                    0,
                    moves,
                ),
                2 => rings_firm::batch(&keys, &crews(&keys, p), &Wide::new(&t, p, 270), 0, moves),
                3 => Star::new(&keys, p, 1, 1).run(&keys, 0, moves),
                _ => run(&keys, &Attempt::new(&t, t.slots, 0), p, 0, moves).1,
            };
            assert!(end.fault.is_none() && end.stops.iter().all(Option::is_none));
        }
    }
    for (f, online) in [(1, 0b1111), (2, 0b1101111), (2, 0b1011011)] {
        let plays = [1, 2, 3].map(|seed| ran::Play::new(f, online, 1, seed == 1, seed));
        let (mut w, c, count) = (World::new(&plays[0].t), members(online)[1], f);
        let failed = ran::run(&w.keys, &plays[0], 0, &flip(2, c)).unwrap();
        assert_eq!(accounts(&mut w, &[(&plays[0], &failed)], None, c, Way::True, 0).1, 1 << c);
        let last = flip(plays[1].plan.rounds(), c);
        let (closed, audit) = audited(&w, &plays[1..1 + count], &[&last, &none], &none, None);
        let runs: Vec<_> = plays[1..].iter().zip(&closed).collect();
        assert_eq!(accounts(&mut w, &runs, Some(&audit), c, Way::True, 0).1, 1 << c);
    }
    for (f, m) in [(1, 4), (2, 5), (2, 6)] {
        let t = terms(f);
        let (mut g, p) = (Group::new(dealt(&t, Seeds::Fixed("ct"))), some(&t, m));
        for program in [Play::First(Batch::new(&t, p, 300)), Play::Second(More::new(&t, p))] {
            let (mut all, who) = (crews(&g.keys, p), 1 << members(p)[1]);
            all[1].spoil(members(p)[1], m);
            let (alter, sent) = (&mut |_, _, _: &mut Run| {}, &mut |_, _, _: &mut Run, _: &mut Vec<u8>| {});
            let answer = &mut |_, _: &[u8], _: &mut Run, x| Some(x);
            println!(
                "{:?}",
                play(
                    &mut g,
                    &all,
                    &program,
                    Cheat { who, rules: 0, carried: 0, points: 0, alter, sent, answer }
                )
                .path
            );
        }
    }
}
