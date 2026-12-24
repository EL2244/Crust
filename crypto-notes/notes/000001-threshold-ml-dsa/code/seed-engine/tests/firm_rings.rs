//! Firm batches and runs on values modulo 2^n.
mod common;

use common::KID;
use common::dead::Group;
use common::firm::{End, Moves, crews, some, terms};
use common::rings_firm::Seen;
use common::rings_firm::{Star, Wide, batch};
use seed_engine::firm::dispute::{Basic, Held, MOST_QUESTIONS, Next, Outer, Read, Search};
use seed_engine::firm::{Data, Fault, spot};
use seed_engine::keys::{Keys, deal};
use seed_engine::program::{Family, Form, Program, Ring, Wire, members};
use seed_engine::relay::Relay;
use seed_engine::rule;
use seed_engine::run::Run;
use seed_engine::run::firm::Phase;
use seed_engine::{Set, gr, hash, wire};
use std::collections::{BTreeMap, BTreeSet};

fn dealt(f: usize) -> Vec<Keys> {
    deal(&terms(f), &[5; 64], &[1; 64]).unwrap()
}

fn sizes() -> impl Iterator<Item = (usize, usize)> {
    (1..4).flat_map(|f| (2 * f + 1..3 * f + 2).map(move |m| (f, m)))
}

#[test]
fn honest_batches_and_runs_give_true_values() {
    for (f, m) in sizes() {
        let (keys, t) = (dealt(f), terms(f));
        let set = some(&t, m);
        let play = Wide::new(&t, set, 300);
        let moves =
            Moves { rules: 0, alter: &mut |_, _, _| {}, sent: &mut |_, _, _| {}, lie: &mut |_, _, _| {} };
        let end = batch(&keys, &crews(&keys, set), &play, 1, moves);
        assert!(end.phases().iter().all(|&p| p == Phase::Ready) && play.wrong(&end) == 0, "{f} {m}");
        let star = Star::new(&keys, set, 2, 2);
        let moves =
            Moves { rules: 0, alter: &mut |_, _, _| {}, sent: &mut |_, _, _| {}, lie: &mut |_, _, _| {} };
        let end = star.run(&keys, 2, moves);
        assert!(end.stops.iter().all(Option::is_none) && end.fault.is_none() && star.wrong(&t, &end) == 0);
        assert!(end.runs.iter().all(|r| r.appended() == b"set" && r.has_passed(star.check)));
    }
}

/// A bit of a message changes in each round. The tally fails, and with the check left out a false value passes.
#[test]
fn false_terms_fail_the_tally() {
    for (f, m) in [(1, 3), (1, 4), (2, 6), (2, 7)] {
        let (keys, t) = (dealt(f), terms(f));
        let set = some(&t, m);
        let (play, star, crews) = (Wide::new(&t, set, 70), Star::new(&keys, set, 1, 1), crews(&keys, set));
        let (mut slipped, rounds) = (0, play.plan.rounds());
        for (step, at, rules) in (2..rounds).flat_map(|s| [(s, 3, 0), (s, 1, 0), (s, 2, rule::CHECKS)]) {
            let mut sent = |now: usize, m: &mut [Vec<u8>], _: &mut [_]| {
                let len = m[0].len();
                if now == step && len > 0 {
                    m[0][len * at / 4] ^= 2;
                }
            };
            let moves = Moves { rules, alter: &mut |_, _, _| {}, sent: &mut sent, lie: &mut |_, _, _| {} };
            let end = batch(&keys, &crews, &play, 3, moves);
            let ready = end.phases().iter().all(|&p| p == Phase::Ready || p == Phase::Locked);
            assert!(rules != 0 || !ready || play.wrong(&end) == 0, "{f} {m} {step}");
            slipped += (rules != 0 && ready && play.wrong(&end) > 0) as usize;
        }
        assert!(slipped > 0);
        for (step, rules) in (0..star.plan.rounds() - 2).map(|s| (s, 0)).chain([(0, rule::CHECKS)]) {
            let mut sent = |now: usize, m: &mut [Vec<u8>], _: &mut [_]| m[1][0] ^= (now == step) as u8;
            let moves = Moves { rules, alter: &mut |_, _, _| {}, sent: &mut sent, lie: &mut |_, _, _| {} };
            let end = star.run(&keys, 4, moves);
            assert_eq!(end.runs.iter().any(|r| r.has_passed(star.check)), rules != 0, "{f} {m} {step}");
        }
    }
}

/// Two holders take other bytes after the places of round 1, so their views differ and nobody passes.
#[test]
fn appended_bytes_enter_the_chain() {
    let (keys, t) = (dealt(1), terms(1));
    let star = Star::new(&keys, some(&t, 4), 1, 1);
    let mut lie =
        |now: usize, _: &[Vec<u8>], r: &mut [Vec<u8>]| *r[0].last_mut().unwrap() ^= (now == 0) as u8;
    let moves = Moves { rules: 0, alter: &mut |_, _, _| {}, sent: &mut |_, _, _| {}, lie: &mut lie };
    assert!(star.run(&keys, 5, moves).runs.iter().all(|r| !r.has_passed(star.check)));
}

/// A false term makes squares odd. The run goes on past them, and the tally fails.
#[test]
fn a_false_term_with_odd_squares_fails_at_the_tally() {
    let (keys, t) = (dealt(1), terms(1));
    let set = some(&t, 4);
    let play = Wide::new(&t, set, 70);
    let (place, mut odd) = (play.plan.place_of_public(play.cells[0].free.1), 0);
    for (i, rules) in (0..4).flat_map(|i| [(i, 0), (i, rule::CHECKS)]) {
        let at = play.plan.carried_at(place, i).start;
        let mut sent = |now: usize, m: &mut [Vec<u8>], _: &mut [Run]| {
            if now == 2 {
                m[i][at] ^= 1;
            }
        };
        let moves = Moves { rules, alter: &mut |_, _, _| {}, sent: &mut sent, lie: &mut |_, _, _| {} };
        let end = batch(&keys, &crews(&keys, set), &play, 6, moves);
        let squares = play.cells.iter().flat_map(|c| end.relay.public_wide(c.free.1).to_vec());
        odd += squares.filter(|x| x & 1 == 1).count();
        // With the check left out the parties pass and lock, while the relay keeps its rules.
        assert_eq!(end.phases(), [if rules == 0 { Phase::Closed } else { Phase::Locked }; 4]);
    }
    assert!(odd > 0);
}

/// Raises the square of one lane in slot 0 by 1, and no other reply, through one message for each slot from rank first
/// on. On one slot the relay adds the terms. Else bundles move by the points of the polynomial with the value 1 at slot
/// 0 and zeros at all other slots and senders.
fn raise(play: &Wide, first: usize, lane: usize, m: &mut [Vec<u8>]) {
    let (t, ids, slots) = (&play.terms, members(play.plan.parties().preparers), play.cells.len());
    let (e, place) = (t.small(), play.plan.place_of_public(play.cells[0].free.1));
    let moved = |i: usize| (i + ids.len() - first) % ids.len() < slots;
    let still = (0..ids.len()).filter(|&i| !moved(i)).map(|i| ids[i] + 1);
    let zeros = still.chain((1..slots).map(|s| t.slot(s) as usize)).fold(0, |set, x| set | 1 << (x - 1));
    for i in (0..ids.len()).filter(|&i| moved(i)) {
        let at = play.plan.carried_at(place, ids[i]);
        let (planes, by) =
            if slots == 1 { (1, gr::ONE) } else { (e.m, gr::phi(e, zeros, ids[i] as u8 + 1, 0)) };
        let points = 8 * at.len() / 22 / planes;
        let mut x = wire::take_wide(&m[i][at.clone()], planes * points, 22).unwrap();
        for (c, by) in gr::columns(e, &by)[lane / points][..planes].iter().enumerate() {
            x[c * points + lane % points] = x[c * points + lane % points].wrapping_add(*by);
        }
        let mut bytes = Vec::new();
        wire::put_wide(&mut bytes, &x, 22);
        m[i][at].copy_from_slice(&bytes);
    }
}

/// One square is 1 too large. All parties read the true even number, so all later values are true, and only the row,
/// which keeps the reply as it came, fails the tally. On one slot the search names the sender.
#[test]
fn a_square_that_moves_by_one_fails_at_the_tally() {
    for (f, m) in [(1, 3), (1, 4), (2, 5), (2, 6), (2, 7)] {
        let (mut g, set) = (Group::new(dealt(f)), some(&terms(f), m));
        let play = Wide::new(&terms(f), set, 70);
        let wide = |end: &End, p| end.relay.public_wide(p).to_vec();
        let bits = |end: &End, p| end.relay.public(p).words().to_vec();
        let replies = |end: &End| Seen::new(&play, &|p| wide(end, p), &|p| bits(end, p)).1;
        let run = |keys: &[Keys], rules, sent: Sent| {
            let moves = Moves { rules, alter: &mut |_, _, _| {}, sent, lie: &mut |_, _, _| {} };
            batch(keys, &crews(keys, set), &play, 7, moves)
        };
        let honest = run(&g.keys, 0, &mut |_, _, _| {});
        assert_eq!((honest.phases(), play.wrong(&honest)), (vec![Phase::Ready; m], 0));
        for (first, lane) in [(0, 0), (m - 1, 69)] {
            let mut sent = |now: usize, x: &mut [Vec<u8>], _: &mut [Run]| {
                if now == 2 {
                    raise(&play, first, lane, x);
                }
            };
            let mut want = replies(&honest);
            want[0][0][lane] += 1;
            let (kept, bare) = (run(&g.keys, 0, &mut sent), run(&g.keys, rule::CHECKS, &mut sent));
            assert!(replies(&kept) == want && replies(&bare) == want, "{f} {m} {lane}");
            assert_eq!(kept.phases(), vec![Phase::Closed; m], "{f} {m} {lane}");
            assert_eq!((bare.phases(), play.wrong(&bare)), (vec![Phase::Locked; m], 0), "{f} {m} {lane}");
            if m == 2 * f + 1 {
                let (j, moves) = (
                    members(set)[first],
                    Moves { rules: 0, alter: &mut |_, _, _| {}, sent: &mut sent, lie: &mut |_, _, _| {} },
                );
                let named = searched(&mut g, &play, j, moves, &mut |_, _| {});
                assert_eq!(named.map(|x| x.0), Some(1 << j), "{f} {m} {lane}");
            }
        }
    }
}

type Sent<'a> = &'a mut dyn FnMut(usize, &mut [Vec<u8>], &mut [Run]);
type Answer<'a> = &'a mut dyn FnMut(&[u8], &mut Vec<u8>);

/// A batch with one cheater, and the search if it fails. It gives the holders that are named or whose accounts would
/// fail, and the kinds of the questions.
fn searched(g: &mut Group, play: &Wide, j: usize, moves: Moves, answer: Answer) -> Option<(Set, Vec<u8>)> {
    let set = play.plan.parties().preparers;
    let mut end = batch(&g.keys, &crews(&g.keys, set), play, 7, moves);
    if end.relay.passed() != Some(false) {
        return end.fault.map(|why| (if let Fault::Named(x) = why { x } else { 0 }, Vec::new()));
    }
    let seen =
        Seen::new(play, &|p| end.relay.public(p).wide().to_vec(), &|p| end.relay.public(p).words().to_vec());
    let ((mut search, mut next), mut path) = (Search::new(end.relay, &g.keys[0].name), Vec::new());
    end.runs.iter_mut().for_each(|run| assert!(run.open_batch().is_ok() || run.phase() == Phase::Apart));
    loop {
        let mut answers = Vec::new();
        let from = match next {
            Next::End(Fault::Named(x) | Fault::Late(x)) => return Some((x, path)),
            Next::End(_) => return Some((0, path)),
            Next::Accounts(row, claims) => {
                let held = match row {
                    Basic::Lane(w, _) => play.plan.all_wires()[w.number()].1,
                    _ => Ring::K,
                };
                let mask = gr::mask(if let Ring::Z(n) = held { play.plan.held(n) } else { 22 });
                let flat = |x: &Data| {
                    x.wide()
                        .iter()
                        .chain(x.l().iter().flat_map(|x| &x.0))
                        .map(|x| x & mask)
                        .collect::<Vec<_>>()
                };
                let same =
                    |a: &Data, b: &Data| a.words() == b.words() && a.k() == b.k() && flat(a) == flat(b);
                let off = |(i, &l): (usize, &usize)| {
                    (!same(&end.runs[i].true_point(&g.keys[l], &seen, row), &claims[i]) as Set) << l
                };
                return Some((end.ids.iter().enumerate().map(off).sum(), path));
            }
            Next::Ask(to, question) => {
                path.push(question[0]);
                for (i, &l) in end.ids.iter().enumerate().filter(|x| (to >> x.1) & 1 == 1) {
                    let mut out =
                        end.runs[i].claim(&g.keys[l], (&mut g.signers[l], &KID), &seen, &question).unwrap();
                    if l == j {
                        answer(&question, &mut out);
                    }
                    answers.push(Some(out));
                }
                to
            }
            Next::Key(request) => {
                path.push(9);
                answers.extend(g.keys.iter().map(|k| spot::point(k, &g.roster, &request).ok().map(|x| x.1)));
                (1 << g.keys.len()) - 1
            }
        };
        next = search.take(&g.roster, &seen, from, &answers);
    }
}

fn each(mut body: impl FnMut(&mut Group, &Wide, Vec<usize>)) {
    for (f, m) in [(1, 3), (1, 4), (2, 5), (2, 6), (2, 7)] {
        let (mut g, set) = (Group::new(dealt(f)), some(&terms(f), m));
        body(&mut g, &Wide::new(&terms(f), set, 130), members(set));
    }
}

fn judged(out: Option<(Set, Vec<u8>)>, j: usize, paths: &mut BTreeMap<Vec<u8>, usize>) {
    if let Some((named, path)) = out {
        assert_eq!(named, 1 << j, "after {path:?}");
        assert!(path.len() < MOST_QUESTIONS / 2);
        *paths.entry(path).or_insert(0) += 1;
    }
}

#[test]
fn a_dead_batch_names_the_sender_of_a_false_message() {
    let (mut paths, s) = (BTreeMap::new(), &mut hash::oracle("rings/messages", &[]));
    each(|g, play, ids| {
        for case in 0..play.plan.rounds() + 9 {
            let (step, i, at) =
                (if case < 8 { 2 + case % 2 } else { case - 6 }, case % ids.len(), hash::below_q(s) as usize);
            let mut sent = |now: usize, m: &mut [Vec<u8>], _: &mut [Run]| {
                let len = m[i].len();
                if now == step && len > 64 {
                    m[i][64 + at % (len - 64)] ^= 1 << (at % 3);
                }
            };
            let moves = Moves { rules: 0, alter: &mut |_, _, _| {}, sent: &mut sent, lie: &mut |_, _, _| {} };
            judged(searched(g, play, ids[i], moves, &mut |_, _| {}), ids[i], &mut paths);
        }
    });
    println!("{paths:?}");
    assert!(paths.keys().any(|p| p.ends_with(&[3, 4, 5])));
}

#[test]
fn a_dead_batch_names_the_holder_of_a_false_point_or_key() {
    let mut paths = BTreeMap::new();
    each(|g, play, ids| {
        let wires = play.plan.all_wires();
        let few = wires.iter().enumerate().filter(|x| x.0 < ids.len() + 12 || x.0 + 9 > wires.len());
        for (case, &(w, _, count, ready)) in few {
            let j = ids[case % ids.len()];
            let mut alter = |step: usize, l: usize, run: &mut Run| match run.points_mut(w) {
                _ if step != ready + 2 || l != j => {}
                Data::Wide(x) => x[count + case % count] ^= 1 << (case % 13),
                Data::L(x) => x[case % count].0[case] ^= 1 << (case % 22),
                Data::Words(x) => x[0] ^= 1 << case,
                _ => {}
            };
            let moves =
                Moves { rules: 0, alter: &mut alter, sent: &mut |_, _, _| {}, lie: &mut |_, _, _| {} };
            judged(searched(g, play, j, moves, &mut |_, _| {}), j, &mut paths);
        }
        for case in 0..6 {
            let j = ids[case % ids.len()];
            let mut alter = |step: usize, l: usize, run: &mut Run| {
                if l == j && step == 3 + case % 2 {
                    run.spoil_key(case);
                }
            };
            let moves =
                Moves { rules: 0, alter: &mut alter, sent: &mut |_, _, _| {}, lie: &mut |_, _, _| {} };
            judged(searched(g, play, j, moves, &mut |_, _| {}), j, &mut paths);
        }
    });
    println!("{paths:?}");
    assert!(paths.keys().any(|p| p.ends_with(&[8, 9])) && paths.keys().any(|p| p.ends_with(&[1, 2, 2])));
}

#[test]
fn a_dead_batch_names_a_liar_in_the_search() {
    let mut paths = BTreeMap::new();
    each(|g, play, ids| {
        for case in 0..8 {
            let (i, mut asked) = (case % ids.len(), 0);
            let mut sent = |now: usize, m: &mut [Vec<u8>], _: &mut [Run]| {
                m[i].iter_mut().take((now == 3) as usize).for_each(|x| *x ^= 1)
            };
            let mut answer = |_: &[u8], out: &mut Vec<u8>| {
                let len = out.len();
                out[(97 * case) % len] ^= (asked == case) as u8;
                asked += 1;
            };
            let moves = Moves { rules: 0, alter: &mut |_, _, _| {}, sent: &mut sent, lie: &mut |_, _, _| {} };
            judged(searched(g, play, ids[i], moves, &mut answer), ids[i], &mut paths);
        }
    });
}

/// One byte after the end of an answer names its sender at once, among four holders.
#[test]
fn answers_end_where_they_should() {
    let mut kinds = BTreeSet::new();
    each(|g, play, ids| {
        let wires = play.plan.all_wires();
        for case in (0..12).filter(|_| g.keys.len() == 4).collect::<Vec<_>>() {
            let (i, (w, _, count, ready)) = (case % ids.len(), wires[case]);
            let mut run = |kind: u8| {
                let mut alter = |step: usize, l: usize, run: &mut Run| {
                    if l == ids[i] && case % 3 == 0 && step == 3 {
                        run.spoil_key(case);
                    }
                    match run.points_mut(w) {
                        Data::Wide(x) if l == ids[i] && case % 3 == 1 && step == ready + 2 => x[count] ^= 1,
                        _ => {}
                    }
                };
                let mut sent = |step: usize, m: &mut [Vec<u8>], _: &mut [Run]| {
                    m[i].iter_mut().skip(64).take((case % 3 == 2 && step == 3) as usize).for_each(|x| *x ^= 1)
                };
                let moves = Moves { rules: 0, alter: &mut alter, sent: &mut sent, lie: &mut |_, _, _| {} };
                searched(g, play, ids[i], moves, &mut |q, out| out.extend((q[0] == kind).then_some(0)))
            };
            let path = run(9).map_or(Vec::new(), |x| x.1);
            for at in 0..path.len().saturating_sub(1) {
                if path[at] < 9 && !path[..at].contains(&path[at]) && kinds.insert(path[at]) {
                    assert_eq!(run(path[at]), Some((1 << ids[i], path[..=at].to_vec())), "{path:?}");
                }
            }
        }
    });
    assert_eq!(kinds, BTreeSet::from([0, 1, 2, 3, 4, 5, 8]));
}

/// Two squares, a kept product and an opening for each lane of 36 nonces, among ten holders and among seven of them
/// with folds. The times hold a share of the relay's work.
#[test]
#[ignore = "it prints times"]
fn speed() {
    let (keys, t) = (dealt(3), terms(3));
    for m in [10, 7] {
        let set = some(&t, m);
        let (play, at) = (Wide::new(&t, set, 36 * 7808 / (m - 6)), std::time::Instant::now());
        let moves =
            Moves { rules: 0, alter: &mut |_, _, _| {}, sent: &mut |_, _, _| {}, lie: &mut |_, _, _| {} };
        let end = batch(&keys, &crews(&keys, set), &play, 1, moves);
        println!("{m}: {:?} a party, {} bytes", at.elapsed() / m as u32, end.sent[0]);
        let (star, at) = (Star::new(&keys, set, 11, 36usize.div_ceil(m - 6)), std::time::Instant::now());
        let moves =
            Moves { rules: 0, alter: &mut |_, _, _| {}, sent: &mut |_, _, _| {}, lie: &mut |_, _, _| {} };
        let end = star.run(&keys, 2, moves);
        println!(
            "run: {:?} a party, {} bytes, {} rounds",
            at.elapsed() / m as u32,
            end.sent[0],
            star.plan.rounds()
        );
    }
}

/// With covers left out or kept, the values are the same, and all bundles of round 1 differ.
#[test]
fn covers_move_each_bundle() {
    let (keys, t) = (dealt(1), terms(1));
    let set = some(&t, 4);
    let play = Wide::new(&t, set, 64);
    let first = |rules| {
        let mut seen = Vec::new();
        let mut sent = |now: usize, m: &mut [Vec<u8>], _: &mut [Run]| {
            if now == 2 {
                seen = m.to_vec();
            }
        };
        let moves = Moves { rules, alter: &mut |_, _, _| {}, sent: &mut sent, lie: &mut |_, _, _| {} };
        assert_eq!(play.wrong(&batch(&keys, &crews(&keys, set), &play, 8, moves)), 0);
        seen
    };
    let (with, bare) = (first(0), first(rule::COVERS));
    let shown = play.cells.iter().flat_map(|c| [c.free.1, c.under.1, c.under.2]);
    for (place, j) in shown.flat_map(|p| (0..4).map(move |j| (p, j))) {
        let at = play.plan.carried_at(play.plan.place_of_public(place), j);
        let same = with[j][at.clone()].iter().zip(&bare[j][at.clone()]).filter(|x| x.0 == x.1).count();
        assert!(!at.is_empty() && same <= at.len() / 8);
    }
}

#[test]
fn programs_outside_the_rules_are_refused() {
    let t = terms(1);
    for case in 0..11 {
        let mut p = Program::firm(&t, 7);
        if case != 1 {
            p.check_ring(if case == 2 { 17 } else { 22 });
        }
        let x = p.source(Family::All, if case == 3 { Ring::Large } else { Ring::Z(13) }, 256);
        let given = if case == 2 { x } else { p.given(Ring::Z([22, 13][(case == 4) as usize]), 256, 0, 0) };
        p.open(Form::product(x, x, Some(x)), 7, 0);
        if case != 2 {
            p.open(Form::linear(given), 7, 0);
        }
        match case {
            5 => drop(p.keep(Form::product(x, x, None), 7, 0)),
            6 => drop(p.open(Form { products: Vec::new(), linear: Some(x), star: Some((x, x)) }, 7, 0)),
            7 | 8 => drop(p.low(if case == 7 { given } else { x })),
            9 | 10 => {
                let long = p.source(Family::All, Ring::Z(22), spot::ENDS[3] / 2 - 384 + 10 - case);
                p.open(Form::linear(long), 7, 0);
            }
            _ => {}
        }
        assert_eq!(p.finish().is_ok(), [0, 8, 10].contains(&case), "{case}");
    }
    // The check ring, the ring of the star, and whether its place is packed.
    for (bits, n, packs, good) in [
        (17, 17, true, true),
        (22, 17, true, false),
        (23, 17, true, false),
        (16, 17, true, false),
        (17, 17, false, false),
    ] {
        let mut p = Program::firm_run(&t, 15);
        p.check_ring(bits);
        p.named(0, 0);
        p.pack(packs);
        let [x, key, r] = [0; 3].map(|_| p.given(Ring::Z(n), 256, 0, 0));
        p.open(Form { products: Vec::new(), linear: Some(r), star: Some((x, key)) }, 15, 0);
        p.tally(1, 1);
        assert_eq!(p.grow().is_ok(), good, "{bits} {n} {packs}");
    }
}

#[test]
fn bytes_are_appended_in_their_round_alone() {
    let (keys, t) = (dealt(1), terms(1));
    let star = Star::new(&keys, some(&t, 4), 1, 1);
    let (mut first, moves) = (Vec::new(), |_: usize, _: &[Vec<u8>], _: &mut [Vec<u8>]| {});
    let mut sent = |_: usize, m: &mut [Vec<u8>], _: &mut [Run]| first.push(m.to_vec());
    star.run(&keys, 5, Moves { rules: 0, alter: &mut |_, _, _| {}, sent: &mut sent, lie: &mut { moves } });
    let mut relay = Relay::open(star.plan.clone(), &common::firm::name(5).0);
    assert!([&b""[..], b"se", b"sets"].iter().all(|x| relay.round_with(&first[0], x) == Err(Fault::Order)));
    assert!(relay.round_with(&first[0], b"set").is_ok() && relay.round_with(&first[1], b"new").is_err());
    assert!(relay.round_firm(&first[1]).is_ok() && relay.appended() == b"set");
}

/// A signing layer that names a given lane as its own sum.
struct Circle;

impl Outer for Circle {
    fn reads(&self, w: Wire, lane: usize) -> (Vec<(Read, u32)>, u32) {
        (vec![(Read::Lane(w, lane), 1)], 0)
    }
}

impl Held for Circle {
    fn carried(&self, _: usize) -> Option<u32> {
        None
    }
}

#[test]
fn a_search_ends_before_a_preparer_refuses() {
    let (mut g, play) = (Group::new(dealt(1)), Wide::new(&terms(1), 15, 70));
    let mut alter = |step: usize, l: usize, run: &mut Run| match run.points_mut(play.cells[0].covered) {
        Data::Wide(x) if step == 3 && l == 1 => x[5] ^= 1,
        _ => {}
    };
    let moves = Moves { rules: 0, alter: &mut alter, sent: &mut |_, _, _| {}, lie: &mut |_, _, _| {} };
    let mut end = batch(&g.keys, &crews(&g.keys, 15), &play, 7, moves);
    let ((mut search, mut next), mut asked) = (Search::new(end.relay, &g.keys[0].name), 0);
    end.runs.iter_mut().for_each(|run| run.open_batch().unwrap());
    while let Next::Ask(to, q) = next {
        let one = |l: usize| end.runs[l].claim(&g.keys[l], (&mut g.signers[l], &KID), &Circle, &q).ok();
        let answers: Vec<_> = members(to).into_iter().map(one).collect();
        (next, asked) = (search.take(&g.roster, &Circle, to, &answers), asked + 1);
    }
    assert!(matches!(next, Next::End(Fault::Order)) && asked == MOST_QUESTIONS);
}

/// Questions of any form are answered or refused, with no panic.
#[test]
fn any_question_is_answered_or_refused() {
    for (f, m) in [(1, 3), (1, 4)] {
        let (mut g, set, s) =
            (Group::new(dealt(f)), some(&terms(f), m), &mut hash::oracle("rings/questions", &[]));
        let play = Wide::new(&terms(f), set, 70);
        let mut sent = |now: usize, m: &mut [Vec<u8>], _: &mut [Run]| {
            m[0].iter_mut().take((now == 3) as usize).for_each(|x| *x ^= 1)
        };
        let moves = Moves { rules: 0, alter: &mut |_, _, _| {}, sent: &mut sent, lie: &mut |_, _, _| {} };
        let mut end = batch(&g.keys, &crews(&g.keys, set), &play, 9, moves);
        let seen = Seen::new(&play, &|p| end.relay.public(p).wide().to_vec(), &|p| {
            end.relay.public(p).words().to_vec()
        });
        let (j, mut answered) = (end.ids[1], 0);
        end.runs[1].open_batch().unwrap();
        for _ in 0..1500 {
            let mut q = vec![(hash::below_q(s) % 9) as u8, (hash::below_q(s) % 2) as u8];
            (0..5).for_each(|_| {
                q.extend((hash::below_q(s) % [4, 40, 90][hash::below_q(s) as usize % 3]).to_le_bytes())
            });
            end.runs[1].ask_again();
            answered += end.runs[1].claim(&g.keys[j], (&mut g.signers[j], &KID), &seen, &q).is_ok() as usize;
        }
        assert!(answered > 100);
    }
}
