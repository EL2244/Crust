//! The tests of prepare::tests on a plain batch, and the erasures that only the crate can see.
use std::collections::BTreeSet;

use moulin_core::field::weigh;

use super::*;
use crate::deal::tests::as_specified;
use crate::deal::{Both, Deal};
use crate::extension::K;
use crate::fold;
use crate::prepare::Program;
use crate::prepare::tests::*;
use crate::suite::{D, DQ};

struct Watched(Plain);

/// The first of the check's own values, the counts of pieces, and the counts of plain values and of kept values.
fn sizes(k: usize) -> (usize, [usize; 2], usize, [usize; 2]) {
    let (own, [k1, k2]) = (66_697 * k, fold::pieces(72_329 * k));
    (own, [k1, k2], own + D * (4 + 2 * k1 + 2 * k2), [6_130 * k + COORDINATES + D, 2 * COORDINATES * k + DQ])
}

/// The move of plain value n: a mask of the program or of the check, or else the pair and the blind.
fn plain_move(moves: Moves, k: usize, n: usize) -> Fp {
    let (own, [k1, _], all, _) = sizes(k);
    let blinds = n >= own + D * (2 * k1 + 1) && n < own + D * (2 * k1 + 3) || n >= all - D;
    let masks = n >= 62_716 * k && (n < own || n >= own + 3 * D) && !blinds;
    if moves == Moves::Masks && masks || moves == Moves::Blinds && blinds { moved(0, n, 0) } else { Fp::ZERO }
}

impl Program for Watched {
    fn new(task: &Task) -> Self {
        Self(Plain::new(task))
    }

    fn step(&mut self, e: &Early, landed: &Landed) -> Result<Option<Message>, Abort> {
        let (round, k, me, engine) = (e.ch.round, e.task.attempts, e.ch.me, &mut self.0.engine);
        let (moves, plant, turned) = RUN.with_borrow(|run| (run.moves, run.plant, run.turned.clone()));
        let (_, _, all, kept) = sizes(k);
        if round == 3 && e.ch.is_party() {
            let deals = [Deal { kept: false, counts: [all, DQ] }, Deal { kept: true, counts: kept }];
            let [a, b] = [0, 1].map(|n| as_specified(&e.ch, deals[n], landed, n));
            note("plain", me, &a.0);
            note("plain q", me, &a.1);
            note("kept", me, &b.0);
            note("kept q", me, &b.1);
        } else if (round == 4 || round > 4 && moves == Moves::Nothing) && round < 17 && e.ch.is_party() {
            still("plain", me, &engine.work.plain);
            still("kept", me, &engine.kept.0);
            still("kept q", me, &engine.kept.1);
        }
        if round == 4 && engine.deals_in() {
            let plain = &mut engine.work.plain;
            turned.iter().for_each(|&(n, _, _)| plain[n] = -plain[n]);
            (0..all).for_each(|n| plain[n] = plain[n] + plain_move(moves, k, n));
            note("plain", me, plain);
        }
        // Kept values move after the audit of the rounding. The mask of the key, which opens nothing here, stays.
        for n in 0..if round == 5 && e.ch.is_party() { kept[0] } else { 0 } {
            let blind = n >= kept[0] - D;
            if moves == Moves::Masks && !blind && n / COORDINATES != 2 * k || moves == Moves::Blinds && blind
            {
                engine.kept.0[n] = engine.kept.0[n] + moved(1, n, 0);
            }
        }
        for n in
            kept[1] - DQ..if round == 5 && moves == Moves::Blinds && e.ch.is_party() { kept[1] } else { 0 }
        {
            engine.kept.1[n] = engine.kept.1[n] + moved(1, n, 0);
        }
        if round == 5 && engine.deals_in() && plant == 1 {
            engine.work.plain[engine.work.next + 5] = engine.work.plain[engine.work.next + 9];
            note("plain", me, &engine.work.plain);
        } else if round == 5 && engine.deals_in() && plant == 2 {
            self.0.signs[7] = -self.0.signs[7];
        }
        // The live candidates move while the audit is answered.
        let live =
            if round == 4 && moves == Moves::Blinds && e.ch.is_party() { &e.audit.live[..] } else { &[] };
        let places = || live.iter().flat_map(|c| COORDINATES * c..COORDINATES * (c + 1));
        let shift = |kept: &mut Both, x| {
            places().for_each(|n| {
                (kept.0[n], kept.1[n]) = (kept.0[n] + Fp::from_i64(x), kept.1[n] + Fq::from_i64(x))
            })
        };
        shift(&mut self.0.engine.kept, 1);
        let message = self.0.step(e, landed)?;
        shift(&mut self.0.engine.kept, -1);
        if let Some(message) = message.as_ref().filter(|_| round == 4 && e.ch.is_party()) {
            note_audit(e, message);
        }
        for (i, made) in self.0.outputs.attempts.iter().enumerate().filter(|_| round == 11 && e.ch.is_party())
        {
            let all = made.as_ref().map(|m| [&m.nonce[..], &m.coin, &m.correlation].concat());
            note(&format!("attempt {i}"), me, &all.unwrap_or_default());
        }
        Ok(message)
    }

    fn outputs(self) -> Outputs {
        self.0.outputs()
    }
}

fn audit(t: usize, n: usize, k: usize, plant: usize) -> Result<(), &'static str> {
    in_parts(t, n, k, plant, true)
}

/// The same, where the runs in which values move may be left out.
fn in_parts(t: usize, n: usize, k: usize, plant: usize, all_runs: bool) -> Result<(), &'static str> {
    let (world, task) = keyed(t, n, k, 0);
    let (own, [k1, k2], all, kept) = sizes(k);
    let p = |log: &Log, name: &str| read(log, name, &task.group.old, task.group.f + 1, &[Fp::ZERO]);
    let q = |log: &Log, name: &str| read(log, name, &task.group.old, task.group.f + 1, &[Fq::ZERO]);
    let (dealt, place) = (p(&batch::<Watched>(&world, &task, Run::default(), 2).0, "plain"), |i, j| {
        61_952 * k + COIN_BITS * i + j
    });
    let turned = forced().map(|(i, j, due)| (place(i, j), due)).filter(|&(n, due)| bit(dealt[n]) != due);
    let turned = Vec::from_iter(turned.map(|(n, _)| (n, 0, dealt[n])));
    let play = |moves, last| {
        batch::<Watched>(&world, &task, Run { moves, plant, turned: turned.clone(), ..Run::default() }, last)
    };
    let ((base, ready), f) = (play(Moves::Nothing, 19), task.group.f);
    let ([plain, held], held_q) = (["plain", "kept"].map(|name| p(&base, name)), q(&base, "kept q"));
    ensure(plant > 0 || distinct(&[&plain[..], &held].concat()), "a dealt value repeats")?;
    let (sign, coin) = (|b, e, g| bit(plain[BLOCK * (RUNS * b + e) + g]), |i, j| bit(plain[place(i, j)]));
    let (shown, at) = (sum::<Fp>(&base, "10 0 0"), 2 * COORDINATES * k);
    let clear = program(k, sign, coin, |i, c| shown[2 * i + c])?;
    let (candidates, mask) = (held[..at].to_vec(), held[at..at + COORDINATES].to_vec());
    signs(
        &world,
        &task,
        (&base, ready),
        &Kept { candidates, candidates_q: held_q[..at].to_vec(), mask },
        &clear,
    )?;
    if !all_runs {
        return Ok(());
    }
    let masks = play(Moves::Masks, 16).0;
    // Squares and bits do not move, and each other sum moves by the number of a mask that no other takes. Audited
    // candidates mask nothing.
    let serves = |n: &usize| *n >= at || base[&("live".into(), 0)].contains(&((n / COORDINATES) as u64));
    let each = (0..kept[0]).filter(serves).map(|n| moved(1, n, 0));
    let each = (0..all).map(|n| plain_move(Moves::Masks, k, n)).chain(each);
    let (mut unused, opened) =
        (BTreeSet::from_iter(each.map(Fp::value)), |log: &Log, n: usize| sum::<Fp>(log, &format!("{n} 0 0")));
    unused.remove(&0);
    for n in (3..11).chain([12, 14]) {
        for (j, x) in less(&opened(&base, n), &opened(&masks, n)).into_iter().enumerate() {
            let own = if n == 3 || n == 10 && j < 2 * k { x == Fp::ZERO } else { unused.remove(&x.value()) };
            ensure(own, "an opened value has no mask of its own")?;
        }
    }
    let moves = |i| p(&base, &format!("attempt {i}")) != p(&masks, &format!("attempt {i}"));
    ensure(!(0..k).any(moves), "an output moves with a mask")?;
    let blinds = turning(f, move |_| 2 * f + 1, || play(Moves::Blinds, 16).0);
    (3..11).chain([12]).try_for_each(|n| padded([&base, &blinds], &format!("{n} 0 0"), n, 2 * f + 1))?;
    audited([&base, &blinds], f)?;
    // The coins are values of their own, and the last lists move with their blinds.
    let coins = [11, 13, 15].map(|n| p(&base, &format!("{n} 0 0"))).concat();
    ensure(
        coins == plain[own..own + 3 * D] && q(&base, "11 0 1") == q(&base, "plain q"),
        "another coin opens",
    )?;
    let by = |name: &str| less(&p(&blinds, name), &p(&base, name));
    let moves = Vec::from_iter((0..all).map(|n| plain_move(Moves::Blinds, k, n)));
    let fit = K::at(&moves[all - D..], 0) + weigh(K::at(&coins, 0), &moves[..all - D], &[]);
    let (pair, mut first) = (&moves[own + D * (2 * k1 + 1)..], vec![K::ZERO; k2 + 1]);
    first[0] = K::ONE;
    let weight = fold::second_fold(K::at(&coins, 2), &first);
    let due = [(weight * K::at(pair, 0)).0, (weight * K::at(pair, 1)).0].concat();
    ensure(
        by("16 0 3") == fit.0 && by("16 0 2")[..2 * D] == due && weight != K::ZERO,
        "a blind hides nothing",
    )?;
    let by_q = less(&q(&blinds, "16 0 1"), &q(&base, "16 0 1"));
    ensure((kept[0] - D..kept[0]).map(|n| moved::<Fp>(1, n, 0)).eq(by("16 0 0")), "a blind hides nothing")?;
    ensure((kept[1] - DQ..kept[1]).map(|n| moved::<Fq>(1, n, 0)).eq(by_q), "a blind hides nothing")
}

#[test]
fn each_value_has_one_role_from_the_deal_to_the_signatures() {
    assert_eq!(audit(3, 3, 8, 0), Ok(()));
}

#[test]
fn each_value_has_one_role_at_higher_degrees() {
    assert_eq!(audit(5, 6, 4, 0), Ok(()));
    if std::env::var_os("FULL").is_some() {
        assert_eq!([audit(3, 4, 32, 0), audit(17, 25, 4, 0), audit(35, 35, 4, 0)], [Ok(()); 3]);
    }
}

#[test]
fn each_value_has_one_role_under_the_sealed_layer() {
    assert_eq!(sealed(|| audit(3, 4, 8, 0)), Ok(()));
}

#[test]
fn each_source_has_one_role_in_five_blocks() {
    assert_eq!(in_parts(3, 3, 20, 0, false), Ok(()));
}

#[test]
fn the_audit_sees_planted_faults() {
    assert!(audit(3, 3, 4, 1).is_err() && audit(3, 3, 4, 2).is_err());
}

#[test]
fn key_generation_and_resharing_erase_their_session_keys() {
    use crate::coordinator::{Keying, Turn};
    use crate::{Step, keygen::KeyGen, reshare::Reshare};
    let mut world = crate::run::World::unsealed(6, harness::seed::Seeds::Fixed("erasure"));
    let (old, new) = (world.committee(3, 0, 3), world.committee(3, 3, 3));
    let on = world.keygen(&mut harness::Meter::new(6), &old, 0).ok().unwrap();
    let (kem, seeds) =
        (|i: usize| world.nodes[i].kem[..].try_into().unwrap(), |i: usize| [[i as u8; 64], [9; 64]]);
    fn sent<T>(step: Result<Step<T>, Abort>) -> Option<Vec<u8>> {
        if let Ok(Step::Send(message)) = step { Some(message) } else { None }
    }
    // The keys go with message 23 of key generation.
    let (mut desk, task) = Keying::keygen(&new);
    let start = |i: usize| {
        KeyGen::start(&new, kem(i), &task, &seeds(i)).map(|(party, message)| (party, Some(message)))
    };
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = (3..6).flat_map(start).unzip();
    for round in 2..24 {
        let Ok(Turn::Reply(reply)) = desk.round(&messages) else { panic!("an honest round passes") };
        messages = (0..3).map(|i| sent(parties[i].round(&reply.to(i), &[0; 64]))).collect();
        assert!(
            parties.iter().all(|party| party.ch.session_keys().is_empty() == (round == 23)),
            "round {round}"
        );
    }
    // They go with message 3 of resharing.
    let (mut desk, task) = Keying::reshare(&on, &[1, 2, 3], &new).unwrap();
    let start = |i: usize| match &world.nodes[i].share {
        Some(share) => Reshare::give(share, &new, kem(i), &task, &seeds(i)),
        None => Reshare::take(&on, &new, kem(i), &task, &seeds(i)),
    };
    let (mut parties, mut messages): (Vec<_>, Vec<_>) =
        (0..6).flat_map(start).map(|(p, m)| (p, Some(m))).unzip();
    for round in 2..4 {
        let Ok(Turn::Reply(reply)) = desk.round(&messages) else { panic!("an honest round passes") };
        messages = (0..6).map(|i| sent(parties[i].round(&reply.to(i)))).collect();
        assert!(
            parties.iter().all(|party| party.ch.session_keys().is_empty() == (round == 3)),
            "round {round}"
        );
    }
}
