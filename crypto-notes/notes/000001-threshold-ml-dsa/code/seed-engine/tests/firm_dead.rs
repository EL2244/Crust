//! The search in a dead batch: a cheater is named or late, and nobody else.
mod common;

use common::dead::{At, Cheat, End, Group, More, Play, Record, batch, play};
use common::dealt;
use common::firm::{Batch, Moves, crews, some, terms};
use common::moves::SEEDS;
use seed_engine::firm::dispute::{Basic, MOST_QUESTIONS, Next, Search, key_point};
use seed_engine::firm::rule;
use seed_engine::firm::spot::{Class, Signed, Spot};
use seed_engine::firm::{Data, Fault};
use seed_engine::fq::F;
use seed_engine::hash;
use seed_engine::program::{Factors, Family, Program, Ring, members};
use seed_engine::run::Run;
use seed_engine::run::firm::Phase;
use seed_engine::{Abort, wire};
use seed_engine::{Set, fp};
use std::collections::{BTreeMap, BTreeSet};

fn bump(x: &mut Data, lane: usize) {
    match x {
        Data::Words(x) => x[lane / 64] ^= 1 << (lane % 64),
        Data::Residues(x) => x[lane] = (x[lane] + 1) % fp::MOD,
        Data::K(x) => x[lane].0[0] ^= 1,
        Data::F(x) => x[lane].0[0] = (x[lane].0[0] + 1) % fp::MOD,
        Data::P(x) => x[lane].0[0] = (x[lane].0[0] + 1) % fp::MOD,
        _ => {}
    }
}

fn judged(r: &Record, who: Set, what: &str) {
    let out = match r.end {
        End::Ready => return,
        End::Out(Fault::Named(x) | Fault::Late(x)) | End::Accounts(_, x) => x,
        _ => 0,
    };
    assert!(out != 0 && out & !who == 0, "{what}: {:?} after {:?}", r.end, r.path);
}

/// All sizes of batches for f = 1 and 2, in both programs.
fn each(mut body: impl FnMut(&mut Group, Set, &Play)) {
    for f in 1..3 {
        let t = terms(f);
        let mut g = Group::new(dealt(&t, SEEDS));
        for m in 2 * f + 1..=3 * f + 1 {
            let p = some(&t, m);
            body(&mut g, p, &Play::First(Batch::new(&t, p, 600)));
            body(&mut g, p, &Play::Second(More::new(&t, p)));
        }
    }
}

fn plain<'a>(who: Set) -> Cheat<'a> {
    let (alter, sent) = (
        Box::leak(Box::new(|_, _, _: &mut Run| {})),
        Box::leak(Box::new(|_, _, _: &mut Run, _: &mut Vec<u8>| {})),
    );
    Cheat {
        who,
        rules: 0,
        carried: 0,
        points: 0,
        alter,
        sent,
        answer: Box::leak(Box::new(|_, _: &[u8], _: &mut Run, x| Some(x))),
    }
}

#[test]
fn false_messages_with_true_answers() {
    let mut paths = BTreeMap::new();
    each(|g, p, program| {
        let (all, s) = (crews(&g.keys, p), &mut hash::oracle("dead/messages", &[]));
        assert_eq!(play(g, &all, program, plain(0)).end, End::Ready);
        for case in 0..2 * (program.plan().rounds() + 3) {
            let (j, at) = (members(p)[case % members(p).len()], hash::below_q(s) as usize);
            let sent = &mut |step, _, _: &mut Run, m: &mut Vec<u8>| {
                if step == case / 2 && !m.is_empty() {
                    let len = m.len();
                    m[at % len] ^= 1 << (at % 2);
                }
            };
            let r = play(g, &all, program, Cheat { sent, ..plain(1 << j) });
            judged(&r, 1 << j, &format!("step {}", case / 2));
            *paths.entry(r.path).or_insert(0) += 1;
        }
    });
    println!("{paths:?}");
}

#[test]
fn false_points_that_a_cheater_keeps() {
    let (mut paths, mut cuts) = (BTreeMap::new(), BTreeSet::new());
    each(|g, p, program| {
        let (all, wires) = (crews(&g.keys, p), program.plan().all_wires());
        for (case, &(w, _, count, ready)) in wires.iter().enumerate() {
            let j = members(p)[case % members(p).len()];
            let alter = &mut |step, _, run: &mut Run| {
                if step == ready + 2 {
                    bump(run.points_mut(w), case % count);
                }
            };
            let answer = &mut |_, q: &[u8], _: &mut Run, out| {
                cuts.extend((q[0] == 2).then_some(q[2]));
                Some(out)
            };
            let r = play(g, &all, program, Cheat { alter, answer, ..plain(1 << j) });
            judged(&r, 1 << j, &format!("wire {case}"));
            *paths.entry(r.path).or_insert(0) += 1;
        }
        let j = members(p)[1];
        judged(&play(g, &all, program, Cheat { carried: 1, ..plain(1 << j) }), 1 << j, "carried");
    });
    // A part of another place in a bundle, X before its Open, and ties each lead to a name.
    assert!(
        [&[5, 4][..], &[1, 2], &[6, 2]].iter().all(|w| paths.keys().any(|p| p.windows(2).any(|x| x == *w)))
    );
    // X, Y, Z, a lane, the gap and mu are each cut.
    assert_eq!(cuts.len(), 6, "{cuts:?}");
}

/// With 66000 lanes the groups in K wait for two levels.
#[test]
fn false_points_under_groups_that_wait() {
    let t = terms(1);
    let (mut g, p) = (Group::new(dealt(&t, SEEDS)), some(&t, 3));
    let program = Play::First(Batch::new(&t, p, 66000));
    let (all, wires) = (crews(&g.keys, p), program.plan().all_wires());
    let Play::First(b) = &program else { unreachable!() };
    let (c, mut searched) = (&b.cells[0], 0);
    for (case, w) in
        [c.sources[0], c.sources[1], c.sources[2], c.z[0], b.dots[0].0, b.dots[0].1].iter().enumerate()
    {
        let (_, _, count, ready) = wires[w.number()];
        let (j, lane) = (members(p)[case % 3], (case * 31013 + 40000) % count);
        for late in [2, 4] {
            let alter = &mut |step, _, run: &mut Run| {
                if step == ready + late && !run.points_mut(*w).words().is_empty() {
                    bump(run.points_mut(*w), lane);
                }
            };
            let r = play(&mut g, &all, &program, Cheat { alter, ..plain(1 << j) });
            judged(&r, 1 << j, &format!("case {case}"));
            searched += r.path.contains(&1) as usize;
        }
    }
    assert!(searched > 0);
}

#[test]
fn false_keys() {
    let mut paths = BTreeMap::new();
    each(|g, p, program| {
        for case in 0..9 {
            let (i, mut all) = (case % members(p).len(), crews(&g.keys, p));
            all[i].spoil(members(p)[i], 5 * case);
            let cheat = Cheat { points: case as u8 % 4, ..plain(1 << members(p)[i]) };
            let r = play(g, &all, program, cheat);
            judged(&r, 1 << members(p)[i], &format!("key {case}"));
            *paths.entry((case % 4, r.path)).or_insert(0) += 1;
        }
    });
    println!("{paths:?}");
    assert!((0..4).all(|way| paths.keys().any(|x| x.0 == way && x.1.contains(&9))));
}

/// Adds or subtracts one at whole value number k of an answer.
fn shift(ring: Ring, answer: &mut [u8], k: usize, add: bool) {
    let (len, mut out) = (ring.bytes(1), Vec::new());
    let b = &mut answer[len * k..len * (k + 1)];
    match ring {
        Ring::K => return b[0] ^= 1,
        Ring::F => {
            let (x, one) = (wire::take_f(b).unwrap(), F::embed(1));
            wire::put_f(&mut out, &if add { x.plus(&one) } else { x.minus(&one) });
        }
        _ => {
            let mut x = fp::take(b, 26).unwrap();
            x[0] = if add { fp::add(x[0], 1) } else { fp::sub(x[0], 1) };
            wire::put_values(&mut out, &x, 10);
        }
    }
    b.copy_from_slice(&out);
}

/// The range of a cut, if the question is one on whole parts.
fn range(q: &[u8]) -> Option<(usize, usize)> {
    let n = |i: usize| u32::from_le_bytes(q[2 + 4 * i..6 + 4 * i].try_into().unwrap()) as usize;
    let (from, to) = match q[0] {
        2 => (n(3), n(4)),
        3 => (n(0), n(1)),
        7 => (n(1), n(2)),
        _ => return None,
    };
    (q[0] == 3 || to - from > 81).then_some((from, to))
}

/// Moves one between two parts of each cut, and keeps what it owes on the part that the search follows.
fn mover(rings: Vec<Ring>, seed: usize) -> impl FnMut(usize, &[u8], &mut Run, Vec<u8>) -> Option<Vec<u8>> {
    let mut all = vec![Vec::<(u8, usize, usize, bool)>::new(); 32];
    let mut s = hash::oracle("dead/mover", &[&seed.to_le_bytes()]);
    move |j, q, _, mut out| {
        let owed = &mut all[j];
        if let Some((from, to)) = range(q) {
            let (ring, count) = (rings[q[1] as usize], (to - from).min(81));
            let mut moves: Vec<_> =
                owed.iter().filter(|o| (o.0, o.1, o.2) == (q[0], from, to)).map(|o| o.3).collect();
            moves.extend([true, false]);
            owed.clear();
            for add in moves {
                let k = hash::below_q(&mut s) as usize % count;
                shift(ring, &mut out, k, add);
                owed.push((q[0], from + (to - from) * k / count, from + (to - from) * (k + 1) / count, add));
            }
        }
        Some(out)
    }
}

#[test]
fn answers_that_move_the_gap() {
    let mut paths = BTreeMap::new();
    each(|g, p, program| {
        let (all, wires) = (crews(&g.keys, p), program.plan().all_wires());
        for (case, &(w, _, count, ready)) in wires.iter().enumerate().step_by(3) {
            let (ids, f) = (members(p), program.plan().terms().f);
            let who: Set = (0..f).map(|i| 1 << ids[(case + i) % ids.len()]).sum();
            let alter = &mut |step, j, run: &mut Run| {
                if step == ready + 2 && j == ids[case % ids.len()] {
                    bump(run.points_mut(w), case % count);
                }
            };
            let answer = &mut mover(program.plan().last_tally().1, case);
            let r = play(g, &all, program, Cheat { alter, answer, ..plain(who) });
            judged(&r, who, &format!("wire {case}"));
            *paths.entry(r.path).or_insert(0) += 1;
        }
    });
    println!("{paths:?}");
}

#[test]
fn changed_missing_and_late_answers() {
    each(|g, p, program| {
        let (all, wires, s) =
            (crews(&g.keys, p), program.plan().all_wires(), &mut hash::oracle("dead/any", &[]));
        for case in 0..60 {
            let [a, b, c] = [0; 3].map(|_| hash::below_q(s) as usize);
            let (j, (w, _, count, ready), mut asked) =
                (members(p)[case % members(p).len()], wires[a % wires.len()], 0);
            let alter = &mut |step, _, run: &mut Run| {
                if step == ready + 2 {
                    bump(run.points_mut(w), b % count);
                }
            };
            let answer = &mut |_, _: &[u8], run: &mut Run, mut out: Vec<u8>| {
                asked += 1;
                let (len, (other, _, count, _)) = (out.len(), wires[c % wires.len()]);
                match case % 4 {
                    _ if asked != 1 + c % 5 => {}
                    0 => return None,
                    1 => out[b % len] ^= 1,
                    2 if b % 2 == 0 => out.push(0),
                    2 => out.truncate(b % len),
                    _ if run.points_mut(other).is_some() => bump(run.points_mut(other), c % count),
                    _ => {}
                }
                Some(out)
            };
            judged(
                &play(g, &all, program, Cheat { alter, answer, ..plain(1 << j) }),
                1 << j,
                &format!("case {case}"),
            );
        }
    });
}

#[test]
fn false_entries_of_tallies() {
    each(|g, p, program| {
        let (all, (commit, rings)) = (crews(&g.keys, p), program.plan().last_tally());
        for case in 0..12 {
            let (j, join, ring) = (members(p)[case % members(p).len()], case == 0, case % rings.len());
            let sent = &mut |step, _, run: &mut Run, m: &mut Vec<u8>| {
                if step == if join { 0 } else { commit + 1 } {
                    let from = m.len() - 64;
                    m[from..].copy_from_slice(&run.bend_entry(if join { 0 } else { 32 * ring }, 1));
                }
            };
            // The lie moves to the word, to a term, or nowhere.
            let answer = &mut |_, q: &[u8], _: &mut Run, mut out: Vec<u8>| {
                if q[0] == 0 && case % 3 < 2 {
                    out[rings[ring].bytes(1) * (case % 3)] ^= 1;
                }
                Some(out)
            };
            let r = play(g, &all, program, Cheat { sent, answer, ..plain(1 << j) });
            judged(&r, 1 << j, &format!("case {case}"));
            assert!(r.end != End::Ready && (!join || r.end == End::Accounts(Basic::Join, 1 << j)));
            assert!(
                rings[ring] != Ring::K
                    || case % 3 > 0
                    || join
                    || r.end == End::Accounts(Basic::Word(Ring::K), 1 << j)
            );
        }
    });
}

/// a - b on the bytes of whole values.
fn less(ring: Ring, a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    match ring {
        Ring::K => out.extend(a.iter().zip(b).map(|(x, y)| x ^ y)),
        Ring::F => wire::put_f(&mut out, &wire::take_f(a).unwrap().minus(&wire::take_f(b).unwrap())),
        _ => {
            let (a, b) = (fp::take(a, 26).unwrap(), fp::take(b, 26).unwrap());
            wire::put_values(
                &mut out,
                &a.iter().zip(&b).map(|(&x, &y)| fp::sub(x, y)).collect::<Vec<_>>(),
                10,
            );
        }
    }
    out
}

/// On one slot the cheater takes a term out of its entry, and claims zero for it and for a blind or a part.
#[test]
fn terms_that_a_cheater_drops() {
    let mut ends = BTreeSet::new();
    each(|g, p, program| {
        let (plan, all, j) = (program.plan(), crews(&g.keys, p), members(p)[1]);
        let ((commit, rings), last) = (plan.last_tally(), plan.rounds());
        for ring in (0..rings.len()).filter(|_| members(p).len() == 2 * plan.terms().f + 1) {
            let (len, mut entry, mut claims) = (rings[ring].bytes(1), Vec::new(), Vec::new());
            let mut run = |by: &[u8], zero: [usize; 2], entry: &mut Vec<u8>, claims: &mut Vec<u8>| {
                let sent = &mut |step, _, run: &mut Run, m: &mut Vec<u8>| {
                    for (at, &x) in by.iter().enumerate().filter(|_| step == commit + 1) {
                        let from = m.len() - 64;
                        m[from..].copy_from_slice(&run.bend_entry(32 * ring + at, x));
                    }
                    if step == last + 1 {
                        *entry = m[m.len() - plan.tail_bytes(last).0 + 32 * ring..][..len].to_vec();
                    }
                };
                let answer = &mut |_, q: &[u8], _: &mut Run, mut out: Vec<u8>| {
                    if q[0] == 0 {
                        *claims = out.clone();
                        zero.iter().filter(|&&k| k > 0).for_each(|k| out[len * k..][..len].fill(0));
                    }
                    Some(out)
                };
                play(g, &all, program, Cheat { sent, answer, ..plain(1 << j) })
            };
            run(&[1], [0; 2], &mut entry, &mut claims);
            entry[0] ^= 1;
            for (term, other) in (1..4).flat_map(|i| (i..claims.len() / len).map(move |k| (i, k))) {
                let bent = less(rings[ring], &entry, &claims[len * term..][..len]);
                let by: Vec<_> = entry.iter().zip(&bent).map(|(x, y)| x ^ y).collect();
                let r = run(&by, [term, other], &mut Vec::new(), &mut Vec::new());
                judged(&r, 1 << j, &format!("ring {ring}, claims {term} and {other}"));
                assert!(r.end != End::Ready);
                ends.insert((r.path, matches!(r.end, End::Accounts(..))));
            }
        }
    });
    // A blind that does not fit, and parts that do not follow from the levels or from the ties.
    assert!(
        [(vec![0], true), (vec![0, 1], false), (vec![0, 6], false)].iter().all(|x| ends.contains(x)),
        "{ends:?}"
    );
}

/// After a changed bit in a bundle the cheater changes a part, so that its parts give its message.
#[test]
fn parts_that_fit_a_false_bundle() {
    let mut ends = BTreeSet::new();
    each(|g, p, program| {
        let (all, j, small) = (crews(&g.keys, p), members(p)[1], g.keys.len() == 4);
        for case in (0..3 * program.plan().rounds()).filter(|_| small) {
            let mut run = |part: usize, by: u8| {
                let sent = &mut |step, _, _: &mut Run, m: &mut Vec<u8>| {
                    if step == 2 + case / 3 && m.len() > 64 {
                        m[5 * (case % 3)] ^= 1;
                    }
                };
                let answer = &mut |_, q: &[u8], _: &mut Run, mut out: Vec<u8>| {
                    if q[..2] == [5, 0] && part < out.len() {
                        out[part] ^= by;
                    }
                    Some(out)
                };
                play(g, &all, program, Cheat { sent, answer, ..plain(1 << j) })
            };
            if run(0, 0).path.last() == Some(&5) {
                for (part, by) in (0..4).flat_map(|k| (1..8).map(move |x| (k, x))) {
                    let r = run(part, by);
                    judged(&r, 1 << j, &format!("case {case}, part {part}, {by}"));
                    ends.insert(r.path[r.path.len() - 2..].to_vec());
                }
            }
        }
    });
    assert!(ends.contains(&vec![5, 4]), "{ends:?}");
}

/// One byte after the end of an answer names its sender at once, and so does a signed value that is not repeated.
#[test]
fn answers_end_where_they_should() {
    let mut kinds = BTreeSet::new();
    each(|g, p, program| {
        let (wires, last) = (program.plan().all_wires(), program.plan().rounds() + 1);
        for case in 0..10 + wires.len() / 4 {
            let (i, mut all) = (case % members(p).len(), crews(&g.keys, p));
            // Case 9 takes a false key for pads at a sum place.
            let j = match program {
                Play::First(b) if case == 9 => b.gate.owners[0].0,
                _ => members(p)[i],
            };
            if case < 9 {
                all[i].spoil(j, 5 * case);
            }
            let mut run = |kind: u8, turn: bool| {
                let (w, _, count, ready) = wires[4 * case % wires.len()];
                let alter = &mut |step, _, run: &mut Run| {
                    if case > 9 && step == ready + 2 {
                        bump(run.points_mut(w), case % count);
                    }
                    if case == 9 && [2, 3, last].contains(&step) {
                        run.spoil_key(0);
                    }
                };
                let answer = &mut |_, q: &[u8], _: &mut Run, mut out: Vec<u8>| {
                    out[0] ^= (q[0] == kind && turn) as u8;
                    out.extend((q[0] == kind && !turn).then_some(0));
                    Some(out)
                };
                play(g, &all, program, Cheat { alter, answer, ..plain(1 << j) })
            };
            let path = run(9, false).path;
            for at in 0..path.len().saturating_sub(1) {
                if path[at] < 9 && !path[..at].contains(&path[at]) && kinds.insert(path[at]) {
                    for r in [run(path[at], false), run(path[at], path[at] == 8)] {
                        let named = r.end == End::Out(Fault::Named(1 << j));
                        assert!(r.path == path[..=at] && named, "{path:?} {at}");
                    }
                }
            }
        }
    });
    assert_eq!(kinds.len(), 9, "{kinds:?}");
}

#[test]
fn dealers_that_lie() {
    let mut paths = BTreeMap::new();
    each(|g, p, program| {
        let (Play::First(b), all) = (program, crews(&g.keys, p)) else { return };
        let dealers = b.plan.dealers();
        for case in 0..6 + 2 * dealers.len() {
            let d = &dealers[case % dealers.len()];
            let j = [b.dealt.0, b.own.0, b.gate.owners[1].0, b.gate.owners[0].0][case.min(3)];
            let j = if case < 6 { j } else { d.owner };
            let alter = &mut |step, _, run: &mut Run| match case {
                0 if step == 2 => bump(run.values_mut(b.dealt.2[3]), 4),
                1 if step == 2 => bump(run.values_mut(b.own.1[2]), 4),
                2 if step == 2 => bump(run.handed_mut(b.gate.place), 4),
                3..6 if step == 2 || step == 3 || step == b.plan.rounds() + 1 => run.spoil_key(0),
                6.. if step == 2 && case % 2 == 0 => run.lie_in_tree(case % 4 == 0),
                6.. if step == b.plan.round(d.gaps) + 1 => bump(run.handed_mut(d.gaps), 1),
                _ => {}
            };
            let answer = &mut mover(b.plan.last_tally().1, case);
            let cheat = Cheat { alter, ..plain(1 << j) };
            let r = play(g, &all, program, if case % 2 == 0 { Cheat { answer, ..cheat } } else { cheat });
            judged(&r, 1 << j, &format!("case {case}"));
            assert!(r.end != End::Ready, "{case}");
            *paths.entry(r.path).or_insert(0) += 1;
        }
    });
    println!("{paths:?}");
}

#[test]
fn a_batch_opens_between_join_and_lock_only() {
    let t = terms(1);
    let (g, p) = (Group::new(dealt(&t, SEEDS)), some(&t, 4));
    let (all, program) = (crews(&g.keys, p), Play::First(Batch::new(&t, p, 100)));
    let mut seen = Vec::new();
    let sent = &mut |step, _, run: &mut Run, _: &mut Vec<u8>| {
        let phase = run.phase();
        if phase != Phase::Working {
            seen.push((phase, run.open_batch()));
        }
        if step == 5 {
            assert_eq!(
                run.basic(&g.keys[2], &At(&program, 2, 0), Basic::Word(Ring::K)).err(),
                Some(Abort::Order)
            );
        }
    };
    let (mut runs, relay, end) = batch(&g, &all, &program, &mut Cheat { sent, ..plain(1 << 2) });
    assert!(end == Some(End::Ready) && runs[0].open_batch().is_err());
    assert!(seen.len() == 3 && seen.iter().all(|x| x.1 == Err(Abort::Order)));
    assert!(matches!(
        Search::new(relay, &g.keys[0].name).1,
        seed_engine::firm::dispute::Next::End(Fault::Order)
    ));
    // An opener sends nothing more, so nobody becomes ready.
    let sent = &mut |step, _, run: &mut Run, _: &mut Vec<u8>| {
        if step == 4 {
            run.open_batch().unwrap();
            assert!(run.send(&g.keys[2]).is_err() && run.phase() == Phase::Dead);
        }
    };
    let end = batch(&g, &all, &program, &mut Cheat { sent, ..plain(1 << 2) }).2;
    assert_eq!(end, Some(End::Out(Fault::Named(1 << 2))));
}

#[test]
fn any_question_is_answered_or_refused() {
    each(|g, p, program| {
        let (all, j, s) = (crews(&g.keys, p), members(p)[0], &mut hash::oracle("dead/questions", &[]));
        let sent = &mut |step, _, _: &mut Run, m: &mut Vec<u8>| {
            if step == 3 {
                m[0] ^= 1;
            }
        };
        let mut runs = batch(g, &all, program, &mut Cheat { sent, ..plain(1 << j) }).0;
        let (run, k, mut answered) = (&mut runs[1], members(p)[1], 0);
        let mut ask = |run: &mut Run, q: &[u8]| {
            run.claim(&g.keys[k], (&mut g.signers[k], &common::KID), &At(program, k, 0), q)
        };
        // Before the opening it claims and signs nothing.
        for kind in 0..9 {
            for place in 0..40u8 {
                let q = [&[kind, 0, place][..], &[0; 7], &(p & 3).to_le_bytes(), &[0; 8]].concat();
                assert_eq!(ask(run, &q), Err(Abort::Order));
            }
        }
        assert_eq!(ask(run, &[0; 22]), Err(Abort::Order));
        run.open_batch().unwrap();
        assert!(ask(run, &[0; 22]).is_ok() && ask(run, &[0; 21]) == Err(Abort::Malformed));
        for case in 0..3000 {
            let mut q = vec![(case % 10) as u8, (hash::below_q(s) % 4) as u8];
            for _ in 0..5 {
                let x = hash::below_q(s);
                q.extend(
                    [x % 3, x % 7, x % 7, x % 40, x % 140, x % 700, u32::MAX - x % 3][(x >> 12) as usize % 7]
                        .to_le_bytes(),
                );
            }
            run.ask_again();
            answered += ask(run, &q).is_ok() as usize;
        }
        run.ask_again();
        let ends: Vec<_> =
            (0..=MOST_QUESTIONS).map(|i| ask(run, &question(9 * (i == 1) as u8, [0; 5])).is_ok()).collect();
        assert!((0..=MOST_QUESTIONS).all(|i| ends[i] == (i != 1 && i < MOST_QUESTIONS)));
        run.ask_again();
        run.stop();
        assert!(answered > 100 && ask(run, &[0; 22]) == Err(Abort::Order));
    });
}

#[test]
fn a_missing_public_vector_stops_both_sides() {
    let t = terms(1);
    let (mut g, p) = (Group::new(dealt(&t, SEEDS)), some(&t, 4));
    for gap in [false, true] {
        let program = Play::Second(if gap { More::with_a_gap(&t, p) } else { More::new(&t, p) });
        let sent = &mut |step, _, _: &mut Run, m: &mut Vec<u8>| {
            if step == 3 {
                m[0] ^= 1;
            }
        };
        let mut cheat = Cheat { sent, ..plain(1 << members(p)[0]) };
        let (mut runs, relay, end) = batch(&g, &crews(&g.keys, p), &program, &mut cheat);
        let (next, k) = (Search::new(relay, &g.keys[0].name).1, members(p)[1]);
        assert!(end.is_none() && matches!(next, Next::End(Fault::Order)) == gap);
        runs[1].open_batch().unwrap();
        let out = runs[1].claim(&g.keys[k], (&mut g.signers[k], &common::KID), &At(&program, k, 0), &[0; 22]);
        assert_eq!(out.err(), gap.then_some(Abort::Order));
    }
}

fn question(kind: u8, n: [usize; 5]) -> Vec<u8> {
    [kind, 0].into_iter().chain(n.iter().flat_map(|&x| (x as u32).to_le_bytes())).collect()
}

/// A lying coordinator splits two honest members of a pair. Their values differ, and so do their disputes.
#[test]
fn no_key_of_honest_members_opens() {
    let t = terms(1);
    let (mut g, p) = (Group::new(dealt(&t, SEEDS)), 0b1111);
    let (all, b, program) = (crews(&g.keys, p), Batch::new(&t, p, 100), Play::First(Batch::new(&t, p, 100)));
    let coin = b.plan.coins()[1];
    let lie = &mut |step, _: &[Vec<u8>], replies: &mut [Vec<u8>]| {
        if step == 3 {
            replies[0][0] ^= 1;
        }
    };
    let moves = Moves { rules: 0, alter: &mut |_, _, _| {}, sent: &mut |_, _, _| {}, lie };
    let mut runs = common::firm::batch(&g.keys, &all, &b, 0, moves).runs;
    let mut claims = Vec::new();
    for (place, j) in [(coin, 0), (coin, 1), (b.gate.place, 0), (b.gate.place, 1)] {
        let _ = runs[j].open_batch();
        let q = question(8, [place.number(), 0, 0b11, 0, 0]);
        let out =
            runs[j].claim(&g.keys[j], (&mut g.signers[j], &common::KID), &At(&program, j, 0), &q).unwrap();
        let len = out.len() - 4627;
        claims.push(Signed { by: j, values: out[..len].to_vec(), signature: out[len..].to_vec() });
    }
    assert!(claims[0].values != claims[1].values && claims[2].values == claims[3].values);
    let (rid, round) = (runs[0].rid(), b.plan.round(coin));
    for j in 0..2 {
        let view = runs[j].views()[round - 1];
        let spot = Spot { rid, set: 0b11, class: Class::Bits, round, view, first: 0, count: 256, step: 1 };
        assert!(spot.holds(&g.roster, &g.keys[0].name, &claims[j]));
        let request = spot.request(&[claims[0].clone(), claims[1].clone()]);
        assert_eq!(key_point(&g.keys[3], &g.roster, &request), Err(Abort::Test));
    }
    let q = question(8, [coin.number(), 0, 0b110, 0, 0]);
    assert!(runs[1].claim(&g.keys[1], (&mut g.signers[1], &common::KID), &At(&program, 1, 0), &q).is_err());
}

/// Without the lock a party shows its point of an output that the others hold as ready.
#[test]
fn a_locked_batch_stays_shut() {
    let t = terms(1);
    let (mut g, p) = (Group::new(dealt(&t, SEEDS)), 0b1111);
    let (all, b, program) = (crews(&g.keys, p), Batch::new(&t, p, 100), Play::First(Batch::new(&t, p, 100)));
    for rules in [0, rule::LOCK] {
        let lie = &mut |step, _: &[Vec<u8>], replies: &mut [Vec<u8>]| {
            if step == b.plan.rounds() + 2 {
                replies[0].clear();
            }
        };
        let moves = Moves { rules, alter: &mut |_, _, _| {}, sent: &mut |_, _, _| {}, lie };
        let mut end = common::firm::batch(&g.keys, &all, &b, 0, moves);
        assert_eq!(end.phases(), [Phase::Locked, Phase::Ready, Phase::Ready, Phase::Ready]);
        let opened = end.runs[0].open_batch().is_ok();
        let at = At(&program, 0, 0);
        let shown =
            end.runs[0].claim(&g.keys[0], (&mut g.signers[0], &common::KID), &at, &question(0, [0; 5]));
        assert_eq!((opened, shown.is_ok()), (rules != 0, rules != 0));
    }
}

#[test]
fn programs_that_a_search_cannot_cut_are_refused() {
    let t = terms(1);
    let built = |case: usize| {
        let mut p = Program::firm(&t, 0b1111);
        let side = p.source(Family::All, Ring::Residue, 4);
        let tie = p.tie(side);
        for owner in 0..1 + (case == 1) as usize {
            let bits = p.source(Family::Known(owner, 0), Ring::Bit, 4);
            p.numbers(owner, &[(bits, 1)], Factors::Direct(tie, 1));
        }
        if case == 2 {
            p.sum(0b11, 4, 1);
        }
        if case == 3 {
            p.given(Ring::K, 1, 0, 0);
        }
        p.given(Ring::Bit, 1, 0, (case == 4) as u32);
        p.finish().is_ok()
    };
    assert!(built(0) && !built(1) && !built(2) && !built(3) && !built(4));
}
