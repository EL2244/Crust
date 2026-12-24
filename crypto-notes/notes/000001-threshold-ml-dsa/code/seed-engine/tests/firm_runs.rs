//! Firm runs with each number of online parties, against the clear and against lies.
mod common;

use common::dealt;
use common::firm::{Attempt, End, Moves, Script, coins, name, others, run, some, terms};
use common::moves::SEEDS;
use seed_engine::firm::{Fault, rule};
use seed_engine::keys::Keys;
use seed_engine::program::{Dot, Form, Program, Ring, View, Wire, members};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::run::firm::Phase;
use seed_engine::{Abort, Set};

fn honest<'a>(keys: &[Keys], a: &'a Attempt, online: Set) -> (Script<'a>, End) {
    run(
        keys,
        a,
        online,
        0,
        Moves { rules: 0, alter: &mut |_, _, _| {}, sent: &mut |_, _, _| {}, lie: &mut |_, _, _| {} },
    )
}

#[test]
fn honest_runs_open_true_values() {
    for f in 1..4 {
        let t = terms(f);
        let keys = dealt(&t, SEEDS);
        for (online, slots) in (2 * f + 1..3 * f + 2).flat_map(|o| (1..f + 2).map(move |s| (o, s))) {
            let a = Attempt::new(&t, slots, 1);
            let (script, end) = honest(&keys, &a, some(&t, online));
            assert!(end.stops.iter().all(Option::is_none) && end.fault.is_none(), "{f} {online} {slots}");
            assert_eq!(script.wrong(&end.relay), 0);
            assert!(end.runs.iter().all(|r| script.checks.iter().all(|&c| r.has_passed(c))));
            assert!(online <= 3 * f || end.steps == 8);
        }
    }
}

/// A changed bit in any vector before the last check names its sender, or closes the run at all parties.
#[test]
fn a_false_message_names_its_sender_or_fails_a_tally() {
    for (f, online) in [(1, 3), (1, 4), (2, 5), (2, 6), (2, 7)] {
        let t = terms(f);
        let (keys, a, set) = (dealt(&t, SEEDS), Attempt::new(&t, f + 1, 2), some(&t, online));
        let (plan, i) = (honest(&keys, &a, set).1.relay.plan().clone(), online - 1);
        let (j, mut failed) = (members(set)[i], 0);
        for (r, place) in (1..plan.rounds()).flat_map(|r| plan.places_in(r).into_iter().map(move |p| (r, p)))
        {
            let at = plan.carried_at(place, j);
            let flip = |round: usize, sent: &mut [Vec<u8>], _: &mut [Run]| {
                if round == r {
                    sent[i][at.start] ^= 1;
                }
            };
            let moves =
                Moves { rules: 0, alter: &mut |_, _, _| {}, sent: &mut { flip }, lie: &mut |_, _, _| {} };
            let end = run(&keys, &a, set, 0, moves).1;
            assert!(end.steps < plan.rounds() && end.fault.is_none_or(|x| x == Fault::Named(1 << j)));
            if end.fault.is_none() {
                assert!(
                    end.phases().iter().all(|p| *p == Phase::Closed) && end.relay.passed() == Some(false)
                );
                failed += 1;
            }
        }
        assert!(failed >= 3 * f + 4);
    }
}

#[test]
fn a_false_reply_to_one_party_stops_the_run_before_release() {
    for (f, online) in [(1, 3), (1, 4), (2, 6)] {
        let t = terms(f);
        let (keys, a, set) = (dealt(&t, SEEDS), Attempt::new(&t, f + 1, 3), some(&t, online));
        let rounds = honest(&keys, &a, set).1.steps;
        for r in 1..rounds {
            let lie =
                |round: usize, _: &[Vec<u8>], replies: &mut [Vec<u8>]| replies[0][0] ^= (round == r) as u8;
            let moves =
                Moves { rules: 0, alter: &mut |_, _, _| {}, sent: &mut |_, _, _| {}, lie: &mut { lie } };
            let end = run(&keys, &a, set, 0, moves).1;
            assert!(end.steps < rounds, "{f} {online} {r}");
        }
    }
}

/// An entry with a set padding bit in F or P26 names its sender. A coordinator may pass the lists on all the same.
#[test]
fn a_malformed_entry_under_a_true_commit_closes_the_run_at_all() {
    for (f, online) in [(1, 3), (1, 4), (2, 5), (2, 6), (2, 7)] {
        let (t, (g, item)) = (terms(f), name(7));
        let (keys, set) = (dealt(&t, SEEDS), some(&t, online));
        let mut p = Program::firm_run(&t, set);
        let wires = [Ring::Bit, Ring::Residue, Ring::Short].map(|ring| p.given(ring, 9, 0, 0));
        wires.iter().for_each(|&w| _ = p.open(Form::linear(w), set, 0));
        let check = p.tally(1, 0);
        let (plan, ids) = (p.grow().unwrap(), members(set));
        let rounds = plan.rounds();
        assert_eq!(plan.last_tally(), (rounds - 1, vec![Ring::K, Ring::F, Ring::P26]));
        for (i, at, by) in (0..online).flat_map(|i| [(i, 63, 0x80), (i, 96, 0x80), (i, 96, 0)]) {
            let open = |&j: &usize| {
                let mut run = Run::open_firm(&keys[j], &g, &[item], plan.clone(), &coins(j, 0)).unwrap();
                run.give_bits(wires[0], vec![0; t.small().m]);
                wires[1..].iter().for_each(|&w| run.give_residues(w, vec![5; 9]));
                run
            };
            let (mut runs, mut relay): (Vec<_>, _) =
                (ids.iter().map(open).collect(), Relay::open(plan.clone(), &g));
            for round in 1..=rounds {
                let mut sent: Vec<_> =
                    runs.iter_mut().zip(&ids).map(|(r, &j)| r.send(&keys[j]).unwrap()).collect();
                if round == rounds - 1 {
                    sent[i] = runs[i].bend_entry(at, by).to_vec();
                }
                let (replies, fails) = (relay.round_firm(&sent), round == rounds && by != 0);
                assert_eq!(replies.as_ref().err(), fails.then_some(&Fault::Named(1 << ids[i])));
                let replies = if round == rounds { others(&sent) } else { replies.unwrap() };
                for ((run, &j), reply) in runs.iter_mut().zip(&ids).zip(&replies) {
                    let want = fails.then_some(Abort::Test);
                    assert_eq!(run.take(&keys[j], reply).err(), want, "{f} {online} {i} {at} {j}");
                }
            }
            // The control: with no change of the entry the same lists pass.
            let phase = if by == 0 { Phase::Working } else { Phase::Closed };
            assert!(runs.iter().all(|r| r.phase() == phase && r.has_passed(check) == (by == 0)));
        }
    }
}

/// The messages of round 1 under a name.
fn first<'a>(
    keys: &[Keys],
    a: &'a Attempt,
    online: Set,
    number: u8,
    rules: u64,
) -> (Script<'a>, Vec<Vec<u8>>) {
    let mut out = Vec::new();
    let mut keep = |round: usize, sent: &mut [Vec<u8>], _: &mut [Run]| {
        if round == 1 {
            out = sent.to_vec();
        }
    };
    let moves = Moves { rules, alter: &mut |_, _, _| {}, sent: &mut keep, lie: &mut |_, _, _| {} };
    let script = run(keys, a, online, number, moves).0;
    (script, out)
}

#[test]
fn top_does_not_open_on_two_requests() {
    let t = terms(1);
    let (keys, a) = (dealt(&t, SEEDS), Attempt::new(&t, 2, 4));
    for rules in [0, rule::WORD_VIEW] {
        let ((script, one), (_, two)) = (first(&keys, &a, 15, 0, rules), first(&keys, &a, 15, 1, rules));
        let mut relay = Relay::open(Script::new(&a, 15, 0).stage(0), &name(0).0);
        relay.round_firm(&[&one[..2], &two[2..]].concat()).unwrap();
        let shown =
            (0..70).all(|l| common::bit(relay.public_bits(script.top[0]), l) == a.parts[0][0].values[l]);
        assert_eq!(shown, rules != 0);
    }
}

/// On too many slots the message of an honest party does not read the seed that the cheater lacks.
#[test]
fn top_is_hidden_on_as_many_slots_as_the_online_parties_pass_2f() {
    let t = terms(1);
    let (keys, a) = (dealt(&t, SEEDS), Attempt::new(&t, 2, 5));
    let moved = |k: &Keys| {
        let (mut bytes, seed) = (k.encode().to_vec(), k.seed(1).unwrap_or([0; 32]));
        if let Some(at) = bytes.windows(32).position(|w| w == seed) {
            bytes[at] ^= 1;
        }
        Keys::forged(&bytes)
    };
    let other: Vec<_> = keys.iter().map(moved).collect();
    for rules in [0, rule::SPAN] {
        assert_eq!(first(&keys, &a, 7, 0, rules).1[1] == first(&other, &a, 7, 0, rules).1[1], rules != 0);
    }
}

#[test]
fn an_audit_ends_with_its_reveal() {
    let t = terms(1);
    let (keys, (g, item)) = (dealt(&t, SEEDS), name(7));
    let mut p = Program::firm_audit(&t, 15);
    let w = p.given(Ring::Short, 9, 0, 0);
    p.open(Form::linear(w), 15, 0);
    p.tally(9, 0);
    let plan = p.grow().unwrap();
    let twice = |mut p: Program| {
        let w = p.given(Ring::Short, 9, 0, 0);
        p.open(Form::linear(w), 15, 0);
        p.tally(1, 0);
        p.named(1, 0);
        p.open(Form::linear(w), 15, 0);
        p.tally(1, 3);
        p.grow().is_ok()
    };
    assert!(twice(Program::firm_run(&t, 15)) && !twice(Program::firm_audit(&t, 15)));
    let open = |k: &Keys| Run::open_firm(k, &g, &[item], plan.clone(), &coins(k.me, 0)).unwrap();
    let (mut runs, mut relay): (Vec<_>, _) = (keys.iter().map(open).collect(), Relay::open(plan.clone(), &g));
    runs.iter_mut().for_each(|r| r.give_residues(w, vec![5; 9]));
    for round in 1..4 {
        let sent: Vec<_> = runs.iter_mut().zip(&keys).map(|(r, k)| r.send(k).unwrap()).collect();
        let replies = relay.round_firm(&sent).unwrap();
        for (j, r) in runs.iter_mut().enumerate() {
            assert_eq!(r.take(&keys[j], &replies[j]), if round < 3 { Ok(()) } else { Err(Abort::Order) });
        }
    }
    assert!(relay.passed() == Some(true) && runs.iter().all(|r| r.phase() == Phase::Closed));
}

#[test]
fn programs_that_break_a_rule_are_refused() {
    type More<'a> = &'a dyn Fn(&mut Program, Wire, Wire);
    let built = |online: Set, more: More| {
        let mut p = Program::firm_run(&terms(1), online);
        let (bits, residues) = (p.given(Ring::Bit, 8, 0, 0), p.given(Ring::Residue, 8, 0, 0));
        p.open(Form::linear(bits), online, 0);
        more(&mut p, bits, residues);
        p.grow().is_ok()
    };
    let dot = |w| {
        let side = View { wire: w, start: 0, row: 0, step: 1 };
        Dot { left: side, right: side, outer: 8, rows: 1, cols: 1, inner: 1 }
    };
    let bare = |gap: usize, kept: usize, panel: Set| {
        move |p: &mut Program, b: Wire, r: Wire| {
            let c = p.tally(1, 0);
            if kept > 0 {
                p.keep_dot(dot(b), 15, kept - 1);
            }
            p.bare(r, panel, p.reveal(c) + gap);
        }
    };
    let packed = |round: usize| {
        move |p: &mut Program, b: Wire, _: Wire| {
            p.pack(true);
            p.open(Form::linear(b), 15, round - 1);
        }
    };
    let twice = |after: usize| {
        move |p: &mut Program, _: Wire, r: Wire| {
            p.tally(1, 0);
            p.named(1, 0);
            p.open(Form::linear(r), 15, 0);
            p.tally(1, after);
        }
    };
    let good: [More; 5] =
        [&|_, _, _| {}, &bare(0, 0, 3), &packed(1), &twice(3), &|p, b, _| _ = p.keep_dot(dot(b), 15, 0)];
    let bad: [More; 12] = [
        &bare(1, 0, 3),
        &bare(0, 2, 3),
        &bare(0, 3, 3),
        &bare(0, 0, 1),
        &packed(2),
        &twice(2),
        &|p, _, r| _ = p.bare(r, 3, 0),
        &|p, b, _| _ = p.open(Form::linear(b), 7, 0),
        &|p, b, _| _ = p.keep(Form::product(b, b, None), 15, 0),
        &|p, _, _| _ = p.check(0),
        &|p, _, _| _ = p.tally(0, 0),
        &|p, b, _| bare(0, 0, 3)(p, b, b),
    ];
    assert!(good.iter().all(|more| built(15, more)) && built(7, good[0]) && !built(3, good[0]));
    bad.iter().enumerate().for_each(|(i, more)| assert!(!built(15, more), "{i}"));
    let (keys, (g, item)) = (dealt(&terms(1), SEEDS), name(0));
    let plan = Script::new(&Attempt::new(&terms(1), 1, 0), 7, 0).stage(0);
    assert!(Run::open(&keys[0], &g, &[item], plan.clone()).is_err());
    assert!(Run::open_firm(&keys[3], &g, &[item], plan.clone(), &coins(0, 0)).is_err());
    assert_eq!(Relay::open(plan, &g).round(&[vec![], vec![], vec![]]), Err(Abort::Order));
}

#[test]
fn changed_messages_and_replies_end_without_a_panic() {
    let s = &mut seed_engine::hash::oracle("test/changes", &[]);
    let (mut next, t) = (|m: usize| seed_engine::hash::below_q(s) as usize % m, terms(2));
    let (keys, a) = (dealt(&t, SEEDS), Attempt::new(&t, 3, 6));
    for case in 0..600 {
        let online = 5 + case % 3;
        let (step, i, how, at) = (1 + next(13), next(online), next(4), next(1 << 20));
        let change = |m: &mut Vec<u8>| match (how, m.len()) {
            (0, _) | (_, 0) => m.push(7),
            (1, len) => m.truncate(at % len),
            (2, len) => m[at % len] = 0xff,
            (_, len) => m[at % len..].fill(0),
        };
        let (mut sent, mut lie) = (
            |now: usize, m: &mut [Vec<u8>], _: &mut [Run]| {
                _ = (now == step && case % 2 == 0).then(|| change(&mut m[i]))
            },
            |now: usize, _: &[Vec<u8>], m: &mut [Vec<u8>]| {
                _ = (now == step && case % 2 == 1).then(|| change(&mut m[i]))
            },
        );
        let moves = Moves { rules: 0, alter: &mut |_, _, _| {}, sent: &mut sent, lie: &mut lie };
        let end = run(&keys, &a, some(&t, online), 0, moves).1;
        assert!(case % 2 == 1 || end.fault.is_none_or(|x| x == Fault::Named(1 << end.ids[i])));
    }
}

#[test]
fn a_passed_check_stays_passed() {
    let (t, (g, item)) = (terms(1), name(7));
    let keys = dealt(&t, SEEDS);
    let mut p = Program::firm_run(&t, 15);
    let a = p.given(Ring::Short, 9, 0, 0);
    p.open(Form::linear(a), 15, 0);
    let late = p.tally(1, 6);
    p.named(1, 0);
    let b = p.given(Ring::Short, 9, 0, 0);
    p.open(Form::linear(b), 15, 0);
    let early = p.tally(1, 1);
    let (plan, other) = (p.grow().unwrap(), seed_engine::name::item(&[9; 64], 1));
    let open = |k: &Keys| Run::open_firm(k, &g, &[item, other], plan.clone(), &coins(k.me, 0)).unwrap();
    let (mut runs, mut relay): (Vec<_>, _) = (keys.iter().map(open).collect(), Relay::open(plan.clone(), &g));
    runs.iter_mut().for_each(|r| [a, b].iter().for_each(|&w| r.give_residues(w, vec![5; 9])));
    for _ in 0..plan.rounds() {
        assert!(!runs[0].has_passed(late));
        let sent: Vec<_> = runs.iter_mut().zip(&keys).map(|(r, k)| r.send(k).unwrap()).collect();
        let replies = relay.round_firm(&sent).unwrap();
        runs.iter_mut().enumerate().for_each(|(j, r)| r.take(&keys[j], &replies[j]).unwrap());
    }
    assert!(runs[0].has_passed(early) && runs[0].has_passed(late));
}

#[test]
fn a_missing_mask_at_any_kept_place_is_order() {
    let (t, (g, item)) = (terms(1), name(7));
    let keys = dealt(&t, SEEDS);
    let mut p = Program::firm_run(&t, 15);
    let a = p.given(Ring::Short, 9, 0, 0);
    let kept = [0; 2].map(|_| p.keep(Form::linear(a), 15, 0));
    let plan = p.grow().unwrap();
    for lost in [None, Some(0), Some(1)] {
        let mut run = Run::open_firm(&keys[0], &g, &[item], plan.clone(), &coins(0, 0)).unwrap();
        run.give_residues(a, vec![5; 9]);
        if let Some(i) = lost {
            *run.points_mut(plan.parts_of(plan.place_of(kept[i])).0.unwrap()) = seed_engine::lab::Data::None;
        }
        assert_eq!(run.send(&keys[0]).err(), lost.map(|_| Abort::Order));
    }
}
