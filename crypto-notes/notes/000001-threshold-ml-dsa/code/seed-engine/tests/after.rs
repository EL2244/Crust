//! Runs after the message: a small signer's program in both schedules, against the clear and against lies.
mod common;

use common::moves::{SEEDS, xor};
use common::signer::*;
use common::{dealt, plane};
use seed_engine::hash::{self, Digest};
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::lab::Data;
use seed_engine::name::{Request, Salt};
use seed_engine::program::{Cut, Dot, Family, Form, Parties, Plan, Program, Ring, Wire, members};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::{Abort, Set, fp, rule};

#[test]
fn honest_runs_show_the_true_values() {
    for (n, f, slots, online, flat) in SETTINGS {
        let t = terms(n, f, slots);
        let (keys, a) = (dealt(&t, SEEDS), Attempt::new(&t, 1));
        let end = play(&keys, &a, (online, flat), names(0, 0), 0, &mut |_| {});
        assert!(end.stops.iter().all(Option::is_none));
        let (s, run) = (&end.script, &end.runs[0]);
        for k in 0..slots {
            assert_eq!(run.public_bits(s.top[k]), plane(&a.parts[k].w.values, 0));
            assert_eq!(run.public_residues(s.shift[k]), a.shifted(k));
            let weigh = |(i, &j): (usize, &usize)| {
                let l = fp::lagrange_at(online, j, k);
                end.runs[i].residues(s.fetch[k]).iter().map(|&x| fp::mul(x, l)).collect::<Vec<_>>()
            };
            let parts: Vec<_> = members(online).iter().enumerate().map(weigh).collect();
            let sums: Vec<_> = (0..H * J).map(|i| parts.iter().map(|p| p[i]).sum::<u32>() % P).collect();
            assert_eq!(sums, a.fetched(k));
        }
        assert_eq!(run.public_bits(s.others[0]), plane(&a.marks(), 0));
        assert_eq!(end.relay.public_residues(s.others[1]), a.low());
        assert_eq!(end.relay.public_residues(s.others[2]), a.z.values);
        let rounds = [s.program.verdict(s.checks[0]), s.program.verdict(s.checks[1]), run.done()];
        assert_eq!(rounds, if flat { [5, 7, 8] } else { [8, 10, 11] });
        assert_eq!(end.relay.digest(), run.digest());
    }
}

#[test]
fn each_ring_takes_its_weights_just_before_its_first_level() {
    let t = terms(3, 1, 1);
    let a = Attempt::new(&t, 1);
    let mut s = Script::new(&a, 0b111, false, 0);
    let plan = s.stage(0);
    let (short, bits) = (plan.levels_of(s.checks[0], Ring::P26), plan.levels_of(s.checks[0], Ring::K));
    assert_eq!((short.0, short.2, bits.0, bits.2), (3, vec![3, 3, 3], 4, vec![4, 4]));
    assert_eq!([short.3, bits.3].map(|last| plan.round(last.unwrap().1)), [7, 7]);
    assert_eq!(s.stage(1).levels_of(s.checks[1], Ring::F).0, 9);
}

/// Flips the lowest bit of the first byte of a place in these replies.
fn shift(turn: &mut Turn, place: usize, ranks: &[usize]) {
    let (s, plan) = (turn.script, turn.plan);
    let last = s.top.len() - 1;
    let p = match place {
        0 => plan.place_of_public(s.top[last]),
        1 => plan.place_of(s.fetch[last]),
        2 => plan.place_of_public(s.shift[last]),
        _ if place - 3 < s.others.len() => plan.place_of_public(s.others[place - 3]),
        _ => return,
    };
    for &v in ranks.iter().filter(|_| plan.round(p) == turn.round) {
        let at = plan.reply_at(p, members(s.online)[v]).start;
        turn.replies[v][at] ^= 1;
    }
}

#[test]
fn a_false_reply_fails_its_check_and_passes_without_its_row_or_check() {
    for (n, f, slots, online, flat) in SETTINGS {
        let t = terms(n, f, slots);
        let (keys, a, all) = (dealt(&t, SEEDS), Attempt::new(&t, 2), online.count_ones() as usize);
        let ranks: Vec<_> = (0..all).collect();
        for place in 0..5 {
            let go = |rules| {
                play(&keys, &a, (online, flat), names(0, 0), rules, &mut |mut turn| {
                    shift(&mut turn, place, &ranks)
                })
            };
            let end = go(0);
            let verdict = end.script.program.verdict(end.script.checks[place / 4]);
            assert_eq!(end.stops, vec![Some((verdict, Abort::Test)); all], "{n} {place}");
            // A false Fetch also breaks the row of a Shift that came first.
            let rows = TAGS[place] | if flat && place == 1 { rule::EARLY_ROWS } else { 0 };
            for rules in [rows, TAGS[6 + place / 4], rule::CHECKS] {
                assert_eq!(go(rules).stops, vec![None; all], "{n} {place}");
            }
            let other = go(TAGS[(place + 2) % 5] | TAGS[7 - place / 4]);
            assert_eq!(other.stops, end.stops);
        }
    }
}

#[test]
fn false_levels_openings_and_sums_fail() {
    let t = terms(5, 2, 1);
    let (keys, a) = (dealt(&t, SEEDS), Attempt::new(&t, 3));
    for (ring, step) in [Ring::K, Ring::P26].into_iter().flat_map(|r| (0..3).map(move |s| (r, s))) {
        let end = play(&keys, &a, (0b11111, false), names(0, 0), 0, &mut |turn| {
            let (_, levels, _, last) = turn.plan.levels_of(turn.script.checks[0], ring);
            let p = if step < 2 { levels[step] } else { last.unwrap().1 };
            for v in (0..5).filter(|_| turn.plan.round(p) == turn.round) {
                turn.replies[v][turn.plan.reply_at(p, v).start] ^= 2;
            }
        });
        assert_eq!(end.stops, vec![Some((8, Abort::Test)); 5]);
    }
    for (round, from_end) in [(8, 1), (8, 34), (10, 32)] {
        let end = play(&keys, &a, (0b11111, false), names(0, 0), 0, &mut |turn| {
            if turn.round == round {
                let at = turn.plan.verdict_at(round, 3).end - from_end;
                turn.replies[3][at] ^= 1;
            }
        });
        assert_eq!(end.stops, [None, None, None, Some((round, Abort::Test)), None]);
    }
    let end = play(&keys, &a, (0b11111, false), names(0, 0), 0, &mut |turn| {
        if turn.round == 8 {
            turn.replies[0].pop();
            turn.replies[1].push(0);
            *turn.replies[2].last_mut().unwrap() |= 0x80;
        }
    });
    let malformed = Some((8, Abort::Malformed));
    assert_eq!(end.stops, [malformed, malformed, malformed, None, None]);
}

#[test]
fn split_replies_close_all_later_sums() {
    for (n, f, slots, online, flat) in SETTINGS {
        let t = terms(n, f, slots);
        let (keys, a) = (dealt(&t, SEEDS), Attempt::new(&t, 4));
        let go =
            |rules| play(&keys, &a, (online, flat), names(0, 0), rules, &mut |mut t| shift(&mut t, 0, &[0]));
        let end = go(0);
        assert!(end.stops.iter().all(|s| matches!(s, Some((_, Abort::Test)))));
        assert_ne!(end.relay.public_residues(end.script.shift[0]), a.shifted(0));
        let end = go(rule::ROUND_VIEW);
        assert_eq!(end.relay.public_residues(end.script.shift[0]), a.shifted(0));
    }
}

#[test]
fn changed_messages_stop_the_run_before_its_last_round() {
    for (n, f, slots, online, flat) in [SETTINGS[0], SETTINGS[3], SETTINGS[6]] {
        let t = terms(n, f, slots);
        let (keys, a, last) = (dealt(&t, SEEDS), Attempt::new(&t, 9), if flat { 8usize } else { 11 });
        for case in 0..60 * (last - 1) {
            let s = &mut hash::oracle("test/changes", &[&case.to_le_bytes()]);
            let (to, at, how) = (below(s, n as u32, 1)[0] as usize, hash::below_q(s) as usize, case / 2 % 6);
            let mut changed = false;
            let mut change = |round: usize, list: &mut [Vec<u8>]| {
                let (len, m) = (list[to].len(), &mut list[to]);
                if round == 1 + case / 60 && (len > 0 || how == 0) {
                    match how {
                        0 => m.push(0),
                        1 => m.truncate(at % len),
                        _ => m[at % len] ^= 1 << (at % 8),
                    }
                    changed = true;
                }
            };
            let end = if case % 2 == 0 {
                altered(&keys, &a, (online, flat), names(0, 0), 0, &mut change, &mut |_| {})
            } else {
                play(&keys, &a, (online, flat), names(0, 0), 0, &mut |t| change(t.round, t.replies))
            };
            assert_eq!(end.stops.iter().any(Option::is_some), changed, "{n} {case}");
        }
    }
}

/// Two attempts in one run. The check of the second is added once both places have run, and covers its rows only.
#[test]
fn a_check_covers_the_rows_of_its_attempt() {
    let t = terms(3, 1, 1);
    let (keys, both) = (dealt(&t, SEEDS), [Attempt::new(&t, 10), Attempt::new(&t, 11)]);
    for (false_at, first) in [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)] {
        let mut p = Program::run(&t, 0b111, true, true);
        let (mut given, mut kept) = (Vec::new(), Vec::new());
        for (k, a) in both.iter().enumerate() {
            p.named(k, 0);
            let [x, y] = [0; 2].map(|_| p.given(Ring::Bit, 3 * J, 0, 0));
            kept.push(p.keep(Form::product(x, y, None), 0b111, 1));
            given.extend([(x, &a.left), (y, &a.right)]);
        }
        let (mut plan, items) = (p.grow().unwrap(), [names(0, 0).1, names(0, 1).1]);
        let mut runs: Vec<_> =
            keys.iter().map(|k| Run::open(k, &[1; 64], &items, plan.clone()).unwrap()).collect();
        let (mut relay, mut verdicts, mut stop) = (Relay::open(plan.clone(), &[1; 64]), Vec::new(), None);
        (0..3).for_each(|j| given.iter().for_each(|(w, d)| d.give(&t, &mut runs[j], *w, j)));
        for round in 1.. {
            if round > plan.rounds() && verdicts.len() == 2 {
                break;
            }
            if round > plan.rounds() {
                p.named(first ^ verdicts.len(), 1);
                let check = p.check(round - 1);
                verdicts.push(p.verdict(check));
                plan = p.grow().unwrap();
                relay.grow(plan.clone()).unwrap();
                (0..3).for_each(|j| runs[j].grow(&keys[j], plan.clone()).unwrap());
            }
            let sent: Vec<_> = (0..3).map(|j| runs[j].send(&keys[j]).unwrap()).collect();
            let mut replies = relay.round(&sent).unwrap();
            for v in (0..3).filter(|_| round == 2 && false_at < 2) {
                replies[v][plan.reply_at(plan.place_of(kept[false_at]), v).start] ^= 1;
            }
            let ends: Vec<_> = (0..3).map(|j| runs[j].take(&keys[j], &replies[j])).collect();
            if ends[0].is_err() {
                assert_eq!(ends, [Err(Abort::Test); 3]);
                stop = Some(round);
                break;
            }
        }
        assert_eq!(stop, verdicts.get(false_at ^ first).copied());
    }
}

/// One form is kept five times, under three pairs of name and position and across a growth.
#[test]
fn each_mask_has_its_own_blocks() {
    let t = terms(3, 1, 1);
    let (keys, mut p, mut shown) = (dealt(&t, SEEDS), Program::run(&t, 0b111, true, true), Vec::new());
    let w = p.given(Ring::Short, 40, 0, 0);
    let keep = |p: &mut Program, pairs: &[(usize, usize)], after| {
        for &(name, position) in pairs {
            p.named(name, position);
            p.keep(Form::linear(w), 0b111, after);
        }
        p.grow().unwrap()
    };
    let (plan, items) = (keep(&mut p, &[(0, 0), (0, 1), (0, 0), (1, 0)], 1), [names(0, 0).1, names(0, 1).1]);
    let mut runs: Vec<_> =
        keys.iter().map(|k| Run::open(k, &[1; 64], &items, plan.clone()).unwrap()).collect();
    let mut relay = Relay::open(plan, &[1; 64]);
    runs.iter_mut().for_each(|run| run.give_residues(w, vec![5; 40]));
    for round in 1..4 {
        if round == 3 {
            let plan = keep(&mut p, &[(0, 0)], 2);
            (0..3).for_each(|j| runs[j].grow(&keys[j], plan.clone()).unwrap());
            relay.grow(plan).unwrap();
        }
        let sent: Vec<_> = (0..3).map(|j| runs[j].send(&keys[j]).unwrap()).collect();
        let replies = relay.round(&sent).unwrap();
        (0..3).for_each(|j| runs[j].take(&keys[j], &replies[j]).unwrap());
        shown.extend(replies[0].chunks(50).map(|b| fp::take(b, 40).unwrap()));
    }
    let runs_of = |v: &Vec<u32>| v.windows(4).map(<[u32]>::to_vec).collect::<Vec<_>>();
    let all: Vec<_> = shown.iter().flat_map(runs_of).collect();
    assert_eq!((shown.len(), all.iter().collect::<std::collections::BTreeSet<_>>().len()), (5, 5 * 37));
}

/// The reply to Fetch in a run on an attempt.
fn fetched(keys: &[Keys], a: &Attempt, names: (Digest, Digest)) -> Vec<u32> {
    let mut out = Vec::new();
    play(keys, a, (0b111, false), names, 0, &mut |turn| {
        let at = turn.plan.reply_at(turn.plan.place_of(turn.script.fetch[0]), 0);
        if turn.round == 2 {
            out = fp::take(&turn.replies[0][at], H * J).unwrap();
        }
    });
    out
}

#[test]
fn masks_read_the_attempt_and_not_the_request() {
    let t = terms(3, 1, 1);
    let (keys, a, b) = (dealt(&t, SEEDS), Attempt::new(&t, 5), Attempt::new(&t, 6));
    let gap = |x: Vec<u32>, y: Vec<u32>| x.iter().zip(y).map(|(&x, y)| fp::sub(x, y)).collect::<Vec<_>>();
    let (first, clear) = (fetched(&keys, &a, names(0, 0)), gap(a.fetched(0), b.fetched(0)));
    assert_eq!(first, fetched(&keys, &a, names(1, 0)));
    assert_eq!(gap(first.clone(), fetched(&keys, &b, names(1, 0))), clear);
    assert_ne!(gap(first, fetched(&keys, &b, names(1, 1))), clear);
}

/// Holder 0 cheats, and holder 3 runs elsewhere, so its messages here are missing. The sum of the other two at Open.
#[test]
fn open_needs_all_online_parties() {
    let t = terms(4, 1, 1);
    let (keys, a) = (dealt(&t, SEEDS), Attempt::new(&t, 7));
    for rules in [0, rule::OPEN_FROM_ALL] {
        let mut opens = false;
        play(&keys, &a, (0b1101, false), names(0, 0), rules, &mut |turn| {
            let open = turn.plan.levels_of(turn.script.checks[0], Ring::K).3.unwrap().1;
            if turn.round == turn.plan.round(open) {
                let part = |rank: usize, j| &turn.sent[rank][turn.plan.sent_at(open, j)];
                let sum: Vec<_> = part(0, 0).iter().zip(part(1, 2)).map(|(x, y)| x ^ y).collect();
                opens = sum == turn.replies[0][turn.plan.reply_at(open, 0)];
            }
        });
        assert_eq!(opens, rules != 0);
    }
}

/// A run among four with one open place in round 1, and further calls.
fn built(
    fixed: bool,
    folds: bool,
    online: Set,
    more: &dyn Fn(&mut Program, Wire, Wire),
) -> Result<Plan, Abort> {
    let mut p = Program::run(&terms(4, 1, 1), online, fixed, folds);
    let (bits, residues) = (p.given(Ring::Bit, 8, 0, 0), p.given(Ring::Residue, 8, 0, 0));
    p.open(Form::linear(bits), online, 0);
    more(&mut p, bits, residues);
    p.grow()
}

#[test]
fn programs_that_break_a_rule_are_refused() {
    type More<'a> = &'a dyn Fn(&mut Program, Wire, Wire);
    let cut = Cut { group: 8, bits: 4, kept: 4, offset: 0 };
    let after = |gap: usize, form: fn(Wire) -> Form, kept: bool| {
        move |p: &mut Program, b: Wire, _: Wire| {
            let c = p.check(0);
            let (round, panel) = (p.verdict(c) + gap, 0b111);
            if kept {
                p.keep(form(b), panel, round);
            } else {
                p.open(form(b), panel, round);
            }
        }
    };
    let square = |w| Form::product(w, w, None);
    let good: [More; 6] = [
        &|_, _, _| {},
        &|p, _, r| made(p.open(Form::linear(r), 0b11, 0)),
        &|p, b, _| made(p.keep(Form::product(b, b, None), 0b1111, 1)),
        &after(0, Form::linear, false),
        &|p, _, r| {
            p.check(0);
            p.named(1, 0);
            p.open(Form::linear(r), 0b1111, 0);
            p.check(2);
        },
        &|p, _, _| made(p.zeros(3)),
    ];
    let bad: [More; 17] = [
        &|p, b, _| made(p.keep(Form::linear(b), 0b1111, 0)),
        &|p, b, _| made(p.open(Form::product(b, b, None), 0b1111, 0)),
        &|p, _, r| made(p.open(Form::linear(r), 0b11, 1)),
        &|p, b, _| made(p.keep(Form::product(b, b, None), 0b111, 1)),
        &after(1, Form::linear, false),
        &after(0, Form::linear, true),
        &after(0, square, false),
        &|p, _, r| {
            p.check(0);
            p.named(1, 0);
            p.open(Form::linear(r), 0b1111, 0);
            p.check(0);
        },
        &|p, _, _| {
            p.check(0);
            p.check(5);
        },
        &|p, _, _| made(p.input(0, Ring::Bit, 8, 2)),
        &|p, _, _| made(p.note(0, 8, 2)),
        &|p, _, _| made(p.sum(0b1111, 8, 2)),
        &|p, _, _| made(p.cut(0b1111, 8, cut, 2)),
        &|p, _, _| made(p.loose(Ring::K, 1, 0, 0b1111, 2)),
        &|p, _, _| made(p.source(Family::All, Ring::Bit, 8)),
        &|p, _, _| made(p.of_set(1, 8, 0)),
        &|p, _, r| made(p.tie(r)),
    ];
    assert!(good.iter().all(|more| built(true, true, 0b1111, more).is_ok()));
    for (i, more) in bad.iter().enumerate() {
        assert_eq!(built(true, true, 0b1111, more).err(), Some(Abort::Order), "{i}");
    }
    let (zero, known): (More, More) = (
        &|p, _, _| {
            let z = p.zeros(8);
            p.claim(Form::linear(z))
        },
        &|p, _, _| made(p.given(Ring::Bit, 8, 0, 1)),
    );
    assert!(built(true, true, 0b1111, zero).is_err() && built(true, true, 0b1111, known).is_err());
    assert!(built(false, true, 0b1111, good[1]).is_err() && built(false, true, 0b1111, good[0]).is_ok());
    assert!(built(true, false, 0b111, good[0]).is_err() && built(true, false, 0b1111, good[0]).is_ok());
    assert!(built(true, true, 0b11, good[0]).is_err() && built(true, true, 0b111, good[0]).is_ok());
    let early = |twice: bool, other: usize, round: usize| {
        move |p: &mut Program, _: Wire, _: Wire| {
            let w = p.given(Ring::Short, 2, 1, 0);
            let inner = Dot { left: view(w, 1), right: view(w, 1), outer: 1, rows: 1, cols: 2, inner: 1 };
            let place = p.early(view(w, 0), inner, w, round).0;
            p.named(other, 0);
            for _ in 0..1 + twice as usize {
                p.late(place, 0);
            }
        }
    };
    assert!(built(true, false, 0b1111, &early(false, 0, 2)).is_ok());
    assert!(built(true, true, 0b1111, &early(false, 0, 2)).is_err());
    for (twice, other, round) in [(true, 0, 2), (false, 1, 2), (false, 0, 1)] {
        assert!(built(true, false, 0b1111, &early(twice, other, round)).is_err());
    }
    let parties = Parties { preparers: 15, outsiders: 0, wide: 15, narrow: 15, folds: true };
    assert!(Program::new(&terms(4, 1, 1), parties).grow().is_err());
    let mut p = Program::run(&terms(4, 1, 1), 15, true, true);
    let w = p.given(Ring::Bit, 8, 0, 0);
    p.open(Form::linear(w), 15, 0);
    assert!(p.finish().is_err());
}

#[test]
fn a_run_takes_no_plan_that_changes_the_past() {
    type More<'a> = &'a dyn Fn(&mut Program, Wire);
    let t = terms(3, 1, 1);
    let (keys, (g, item)) = (dealt(&t, SEEDS), names(0, 0));
    let grown = |more: More| {
        let mut p = Program::run(&t, 0b111, true, true);
        let w = p.given(Ring::Bit, 8, 0, 0);
        p.open(Form::linear(w), 0b111, 0);
        p.open(Form::linear(w), 0b111, 1);
        let plan = p.grow().unwrap();
        let mut runs: Vec<_> =
            keys.iter().map(|k| Run::open(k, &g, &[item], plan.clone()).unwrap()).collect();
        let mut relay = Relay::open(plan, &g);
        runs.iter_mut().for_each(|run| run.give_bits(w, vec![0; 2]));
        for _ in 0..2 {
            let sent: Vec<_> = runs.iter_mut().zip(&keys).map(|(run, k)| run.send(k).unwrap()).collect();
            let replies = relay.round(&sent).unwrap();
            (0..3).for_each(|j| runs[j].take(&keys[j], &replies[j]).unwrap());
        }
        assert!(runs[2].send(&keys[2]) == Err(Abort::Order));
        more(&mut p, w);
        let plan = p.grow().unwrap();
        assert!(
            runs[2].grow(&keys[2], plan.clone()).is_err() && runs[1].grow(&keys[0], plan.clone()).is_err()
        );
        (runs[0].grow(&keys[0], plan.clone()), relay.grow(plan))
    };
    let good: [More; 3] = [
        &|p, w| made(p.open(Form::linear(w), 0b111, 2)),
        &|p, _| made(p.given(Ring::Bit, 8, 2, 0)),
        &|p, _| made(p.check(0)),
    ];
    let bad: [More; 4] = [
        &|p, w| made(p.open(Form::linear(w), 0b111, 1)),
        &|p, _| made(p.given(Ring::Bit, 8, 1, 0)),
        &|p, _| made(p.picks(8, 1)),
        &|p, w| {
            p.named(0, 1);
            p.open(Form::linear(w), 0b111, 0);
            p.check(0);
        },
    ];
    assert!(good.iter().all(|more| grown(more) == (Ok(()), Ok(()))));
    assert!(bad.iter().all(|more| grown(more) == (Err(Abort::Order), Err(Abort::Order))));
    let unnamed: More = &|p, w| {
        p.named(1, 0);
        p.keep(Form::product(w, w, None), 0b111, 2);
    };
    assert_eq!(grown(unnamed), (Err(Abort::Order), Ok(())));
    let plan = built(true, true, 0b111, &|_, _, _| {}).unwrap();
    let four = dealt(&terms(4, 1, 1), SEEDS);
    assert!(Run::open(&four[2], &g, &[item], plan.clone()).is_ok());
    assert!(
        Run::open(&four[3], &g, &[item], plan.clone()).is_err()
            && Run::open(&keys[0], &g, &[item], plan).is_err()
    );
}

#[test]
fn places_that_run_early_keep_to_their_rounds() {
    // A packed open place, and a panel after a Verdict with a kept place beside it.
    let packed = |kept: bool, round: usize| {
        let mut p = Program::run(&terms(4, 1, 2), 15, true, false);
        let w = p.given(Ring::Bit, 8, 0, 0);
        p.pack(true);
        p.open(Form::linear(w), 15, 0);
        p.check(0);
        if kept {
            p.keep(Form::product(w, w, None), 15, 1);
        }
        p.open(Form::linear(w), 15, round);
        p.grow().is_ok()
    };
    assert!(packed(false, 2) && !packed(false, 1) && !packed(false, 3) && !packed(true, 2));
    // The kept place comes in a later growth.
    for (grown, round) in [(false, 2), (true, 2), (false, 1), (true, 1)] {
        let mut p = Program::run(&terms(4, 1, 1), 15, true, false);
        let w = p.given(Ring::Bit, 8, 0, 0);
        p.open(Form::linear(w), 15, 0);
        p.check(2);
        p.open(Form::linear(w), 3, 3);
        if grown {
            p.grow().unwrap();
        }
        p.keep(Form::product(w, w, None), 15, round);
        assert_eq!(p.grow().is_ok(), round == 1);
    }
}

/// Mark is false at all parties. Holder 3 cheats, and its own test shows the blind times the error.
#[test]
fn each_target_has_its_own_blind() {
    let t = terms(4, 1, 1);
    let (keys, a) = (dealt(&t, SEEDS), Attempt::new(&t, 12));
    for rules in [0, rule::BLIND_TARGET, rule::BLINDS] {
        let end = play(&keys, &a, (15, true), names(0, 0), rules, &mut |mut turn| {
            shift(&mut turn, 3, &[0, 1, 2, 3]);
            if turn.round == 5 {
                let at = turn.plan.verdict_at(5, 0).start;
                let mut seen = turn.replies[3][at..at + 32].to_vec();
                xor(&mut seen, turn.runs[3].kept());
                turn.replies.iter_mut().for_each(|r| xor(&mut r[at..at + 32], &seen));
            }
        });
        assert_eq!(end.stops[..3], [if rules == 0 { Some((5, Abort::Test)) } else { None }; 3]);
    }
}

#[test]
fn pads_of_a_verdict_name_the_target_and_the_view() {
    let t = terms(4, 1, 1);
    let (keys, a) = (dealt(&t, SEEDS), Attempt::new(&t, 13));
    // With one blind for all, only the pads tell a party's messages toward two targets apart.
    for rules in [0, rule::VERDICT_TARGET] {
        let mut same = false;
        play(&keys, &a, (15, true), names(0, 0), rules | rule::BLIND_TARGET, &mut |turn| {
            same |= turn.round == 5 && turn.sent[0][..65] == turn.sent[0][65..130];
        });
        assert_eq!(same, rules != 0);
    }
    // With all blinds at one, a message less the weighted tested point is the pad. Two views give two pads.
    let pad = |rules, false_mark: bool| {
        let mut out = K::ZERO;
        play(&keys, &a, (15, true), names(0, 0), rules | rule::BLINDS, &mut |mut turn| {
            shift(&mut turn, 3, if false_mark { &[0, 1, 2, 3] } else { &[] });
            if turn.round == 5 {
                let weight = K::embed(t.small(), t.small().lagrange(15, 0));
                out = K::decode(&turn.sent[0]).plus(&weight.times(&turn.runs[0].tested_points()[0].k()[0]));
            }
        });
        out
    };
    assert!(pad(0, false) != pad(0, true) && pad(rule::VERDICT_VIEW, false) == pad(rule::VERDICT_VIEW, true));
}

#[test]
fn weights_wires_and_places_of_the_past_stand() {
    let t = terms(3, 1, 1);
    let (keys, g, items) = (dealt(&t, SEEDS), names(0, 0).0, [names(0, 0).1, names(0, 1).1]);
    let start = |ready: usize, panel: Set| {
        let mut p = Program::run(&t, 7, true, true);
        let w = p.given(Ring::Bit, 8, 0, 0);
        p.given(Ring::Bit, 8, ready, 0);
        p.named(1, 0);
        p.open(Form::linear(w), panel, 0);
        p.named(0, 0);
        p.open(Form::linear(w), 7, 1);
        (p, w)
    };
    let grows = |ready, panel, after| {
        let (mut p, w) = start(5, 3);
        let plan = p.grow().unwrap();
        let mut runs: Vec<_> = keys.iter().map(|k| Run::open(k, &g, &items, plan.clone()).unwrap()).collect();
        let mut relay = Relay::open(plan, &g);
        runs.iter_mut().for_each(|run| run.give_bits(w, vec![0; 2]));
        for _ in 0..2 {
            let sent: Vec<_> = runs.iter_mut().zip(&keys).map(|(run, k)| run.send(k).unwrap()).collect();
            let replies = relay.round(&sent).unwrap();
            (0..3).for_each(|j| runs[j].take(&keys[j], &replies[j]).unwrap());
        }
        let mut p = start(ready, panel).0;
        p.named(1, 1);
        p.check(after);
        let plan = p.grow().unwrap();
        (runs[0].grow(&keys[0], plan.clone()).is_ok(), relay.grow(plan).is_ok())
    };
    assert_eq!(grows(5, 3, 2), (true, true));
    assert_eq!([grows(5, 3, 1), grows(6, 3, 2), grows(5, 6, 2)], [(false, false); 3]);
}

#[test]
fn publics_lines_and_checks_of_the_past_stand_and_rounds_are_bounded() {
    let t = terms(3, 1, 1);
    let (keys, g, items) = (dealt(&t, SEEDS), names(0, 0).0, [names(0, 0).1, names(0, 1).1]);
    let plan = |ready: usize, name: usize, after: usize, last: usize| {
        let mut p = Program::run(&t, 7, true, true);
        let w = p.given(Ring::Bit, 8, 0, 0);
        p.given_public(8, ready);
        p.open(Form::linear(w), 7, 0);
        p.check(after);
        p.named(name, 1);
        p.open(Form::linear(w), 7, last);
        p.grow()
    };
    let grows = |ready, name, after| {
        let (old, new) = (plan(1, 0, 3, 1).unwrap(), plan(ready, name, after, 1).unwrap());
        let mut run = Run::open(&keys[0], &g, &items, old.clone()).unwrap();
        (run.grow(&keys[0], new.clone()).is_ok(), Relay::open(old, &g).grow(new).is_ok())
    };
    assert_eq!(grows(1, 0, 3), (true, true));
    assert_eq!([grows(2, 0, 3), grows(1, 1, 3), grows(1, 0, 2), grows(1, 0, 4)], [(false, false); 4]);
    assert!(plan(1, 0, 3, 254).is_ok() && plan(1, 0, 3, 255).is_err() && plan(1, 0, 3, 1 << 45).is_err());
}

#[test]
fn lines_and_rings_before_the_last_count() {
    let t = terms(3, 1, 1);
    let (keys, g, items) = (dealt(&t, SEEDS), names(0, 0).0, [names(0, 0).1, names(0, 1).1]);
    let plan = |name: usize| {
        let mut p = Program::run(&t, 7, true, true);
        let (bits, residues) = (p.given(Ring::Bit, 8, 0, 0), p.given(Ring::Residue, 8, 0, 0));
        p.named(name, 0);
        p.open(Form::linear(bits), 7, 0);
        p.named(0, 0);
        p.open(Form::linear(bits), 7, 4);
        p.open(Form::linear(residues), 7, 1);
        (p.grow().unwrap(), p)
    };
    let grows =
        |name| Run::open(&keys[0], &g, &items, plan(0).0).unwrap().grow(&keys[0], plan(name).0).is_ok();
    assert!(grows(0) && !grows(1));
    // The first ring stands latest.
    let mut p = plan(0).1;
    let check = p.check(0);
    assert_eq!(p.verdict(check), 6);
}

#[test]
fn a_check_before_the_last_stands() {
    let plan = |after: usize| {
        let mut p = Program::run(&terms(3, 1, 1), 7, true, true);
        let w = p.given(Ring::Bit, 8, 0, 0);
        for (name, after) in [(0, after), (1, 6)] {
            p.named(name, 0);
            p.open(Form::linear(w), 7, name);
            p.check(after);
        }
        p.grow().unwrap()
    };
    let grows = |after| Relay::open(plan(3), &[1; 64]).grow(plan(after)).is_ok();
    assert!(grows(3) && !grows(2));
}

#[test]
fn the_coordinator_refuses_a_value_of_p_or_more() {
    for slots in [1, 2] {
        let mut p = Program::run(&terms(4, 1, slots), 15, true, false);
        let w = p.given(Ring::Short, 4, 0, 0);
        p.pack(slots > 1);
        p.open(Form::linear(w), 15, 0);
        let plan = p.grow().unwrap();
        for value in [1020u32, 1021] {
            let mut sent = vec![vec![0; 5]; 4];
            sent[2][..2].copy_from_slice(&value.to_le_bytes()[..2]);
            let end = Relay::open(plan.clone(), &[1; 64]).round(&sent).err();
            assert_eq!(end, (value > 1020).then_some(Abort::Malformed));
        }
    }
}

#[test]
fn masks_serve_once_whatever_the_caller_does() {
    let t = terms(4, 1, 2);
    let (keys, (g, item)) = (dealt(&t, SEEDS), names(0, 0));
    // A plan that was built anew, whose new mask joins an old region or takes its blocks.
    let build = |position: usize, grown: bool, more: bool| {
        let mut p = Program::run(&t, 15, true, false);
        let w = p.given(Ring::Short, 8, 0, 0);
        p.named(0, position);
        p.keep(Form::linear(w), 15, 1);
        if grown {
            p.grow().unwrap();
        }
        if more {
            p.named(0, 0);
            p.keep(Form::linear(w), 15, 2);
        }
        p.grow().unwrap()
    };
    let grows =
        |plan: Plan| Run::open(&keys[0], &g, &[item], build(0, false, false)).unwrap().grow(&keys[0], plan);
    assert_eq!(grows(build(0, true, true)), Ok(()));
    assert!(grows(build(0, false, true)).is_err() && grows(build(1, true, true)).is_err());
    let open = |names: &[Digest], rules| {
        Run::open_without(&keys[0], &g, names, build(0, false, false), rules).is_ok()
    };
    assert!(open(&[item, names(0, 1).1], 0) && !open(&[item, item], 0) && open(&[item, item], rule::NAMES));
    assert!(!open(&[item, item, names(0, 1).1], 0) && !open(&[item, names(0, 1).1, item], 0));
    // A packed place whose mask is gone.
    let mut p = Program::run(&t, 15, true, false);
    let w = p.given(Ring::Short, 8, 0, 0);
    p.pack(true);
    let kept = p.keep(Form::linear(w), 15, 1);
    let plan = p.grow().unwrap();
    for lost in [false, true] {
        let mut run = Run::open(&keys[0], &g, &[item], plan.clone()).unwrap();
        run.give_residues(w, vec![5; 8]);
        if lost {
            *run.points_mut(plan.parts_of(plan.place_of(kept)).0.unwrap()) = Data::None;
        }
        run.send(&keys[0]).unwrap();
        run.take(&keys[0], &[]).unwrap();
        assert_eq!(run.send(&keys[0]).is_err(), lost);
    }
}

#[test]
fn a_batch_takes_no_plan_of_a_run_and_picks_stay_inside() {
    let t = terms(3, 1, 1);
    let (keys, (g, item)) = (dealt(&t, SEEDS), names(0, 0));
    let mut p = Program::run(&t, 7, true, true);
    let (w, by) = (p.given(Ring::Bit, 8, 0, 0), p.picks(3, 0));
    let picked = p.pick(&[w], by);
    p.open(Form::linear(picked), 7, 0);
    let plan = p.grow().unwrap();
    let mut run = Run::open(&keys[0], &g, &[item], plan.clone()).unwrap();
    run.give_bits(w, vec![0xff; 2]);
    run.give_picks(by, vec![8, 7, u32::MAX]);
    run.send(&keys[0]).unwrap();
    assert_eq!(run.bits(picked), [2, 2]);
    let mut salts: Vec<_> = keys.iter().map(|k| Salt::draw(k, &[7; 64], &[k.me as u8 + 1; 64])).collect();
    let (setup, listed) = (keys[0].name, salts.iter().map(Salt::bytes).collect());
    let request = Request { kid: [7; 64], setup, preparers: 7, outsiders: 0, body: vec![], salts: listed };
    assert_eq!(Run::start(&keys[0], salts.remove(0), &request, b"", plan).err(), Some(Abort::Order));
}

#[test]
fn a_verdict_costs_one_element_of_each_ring_toward_each_other_party() {
    let t = terms(7, 2, 3);
    let (keys, a) = (dealt(&t, SEEDS), Attempt::new(&t, 8));
    let end = play(&keys, &a, (0b1111111, true), names(0, 0), 0, &mut |turn| {
        let size = [0, 0, 0, 0, 0, 65, 0, 32, 0][turn.round];
        assert!(size == 0 || (turn.sent[0].len(), turn.replies[0].len()) == (6 * size, size));
    });
    // Top 12, Shift 3 x 7, Mark 1, Fetch 25, two Verdicts, and Low and Release at the last three.
    assert_eq!((end.sent[0], end.sent[6]), (59 + 6 * 97, 59 + 6 * 97 + 2 * 87));
}

#[test]
fn a_given_wire_over_the_check_ring_opens() {
    let t = terms(3, 1, 1);
    let (keys, mut p, x) = (dealt(&t, SEEDS), Program::run(&t, 7, true, true), fp::P([7; 26]));
    let w = p.given(Ring::P26, 1, 0, 0);
    p.open(Form::linear(w), 7, 0);
    let plan = p.grow().unwrap();
    let send = |k| {
        let mut run = Run::open(k, &[1; 64], &[[2; 64]], plan.clone()).unwrap();
        run.give_p(w, vec![x]);
        run.send(k).unwrap()
    };
    let replies =
        Relay::open(plan.clone(), &[1; 64]).round(&keys.iter().map(send).collect::<Vec<_>>()).unwrap();
    assert_eq!(fp::take(&replies[0], 26).unwrap(), x.0);
}
