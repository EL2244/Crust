//! Packed Moulin: plays on the degree of packed values, the masks of openings, the relations on roots and the coin
//! that weighs slots. Keys come from key generation, and all honest parties run the crate. The plays succeed only on
//! the changed builds of variants/signs-*.toml.
#![allow(clippy::needless_range_loop)]
#[allow(dead_code)]
#[path = "../../../../moulin/majority/src/packed/dealing.rs"]
mod dealing;
#[allow(dead_code)]
#[path = "../../../../moulin/majority/src/packed/layout.rs"]
mod layout;
mod live;
#[path = "../../../../moulin/majority/support/run.rs"]
mod majority_run;
mod read;

use attacks_moulin_helped::linear::System;
use attacks_moulin_helped::{at_zero, centred, forges, report};
use harness::stock;
use layout::{Layout, slots, weights};
use live::{Key, Lies, NO_LIE, Ready, Seen, batch, key, six};
use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq};
use moulin_core::ntt::inverse_each;
use moulin_core::pack::{Vector, read_values, write_values};
use moulin_core::shamir::numbers;
use moulin_core::statistic::admitted;
use moulin_majority::committee::Task;
use moulin_majority::plain::RUNS;
use moulin_majority::sign::Attempt;
use moulin_majority::wire::Reply;
use moulin_majority::{channel, coins, committee, deal, fold, group, plain, rounding, suite, wire};
use read::{by_degree, by_squares, hidden, in_block, true_signs};

/// The one message that all signers approve, with its frame.
const APPROVED: &[u8] = b"\0\0approved";

/// A batch of k slots on the first m parties, of which the first T hold the outputs.
fn task(key: &Key, m: usize, attempts: usize, k: usize) -> Option<Task> {
    Task::batch(&key.on, &Vec::from_iter(1..=m as u8), attempts, k, key.on.committee.t())
}

/// The same on the fewest parties for which the parties take the task.
fn least(key: &Key, attempts: usize, k: usize) -> Task {
    (key.on.committee.t()..=key.shares.len()).find_map(|m| task(key, m, attempts, k)).unwrap()
}

fn form(sealed: bool) -> &'static str {
    if sealed { "layer on" } else { "layer off" }
}

/// For judges alone: the value of a part of attempt i, from the points of all holders.
fn held<F: moulin_core::field::Scalar>(
    ready: &Ready,
    i: usize,
    part: impl Fn(&Attempt) -> &[F],
) -> Option<Vec<F>> {
    let rows = ready.held.iter().map(|b| Some(part(b.attempts[i].as_ref()?))).collect::<Option<Vec<_>>>()?;
    Some(at_zero(&ready.desk.ch.group.old, &rows))
}

/// The judge of found signs: how many are true, and how many attempts have the nonce and E + r that follow from them.
fn judged(key: &Key, seen: &Seen, ready: &Ready, signs: &[u8]) -> String {
    let right = signs.iter().zip(true_signs(&key.shares, seen)).filter(|(a, b)| **a == *b).count();
    let (x, coins) = hidden(seen, signs);
    let known = |&i: &u8| {
        let i = i as usize;
        let mut nonce = held(ready, i, |a| &a.statistic[..COORDINATES]).unwrap();
        inverse_each(&mut nonce);
        nonce == x[COORDINATES * i..][..COORDINATES]
            && held(ready, i, |a| &a.coin[..1]).map(|c| c[0]) == coins[i]
    };
    let left = ready.desk.left();
    let known = left.iter().filter(|i| known(i)).count();
    format!("{right} of {} signs true, nonce and E + r of {known} of {} attempts", signs.len(), left.len())
}

/// f corrupt parties and the coordinator send no false value. They look for the roots that fit their points.
fn low_degree(t: usize, n: usize, k: usize, sealed: bool) -> String {
    let key = key(t, n);
    let task = least(&key, 4, k);
    let (seen, ready) = batch(&key, &task, sealed, 0, &NO_LIE);
    let (signs, alone) = by_degree(&Vec::from_iter(&key.shares[..task.group.f]), &seen);
    let (m, all, rest) = (task.group.size(), signs.len() / k, judged(&key, &seen, &ready.unwrap(), &signs));
    format!(
        "{t} of {n}, {k} slots, {m} parties, {}: one pattern for {alone} of {all} sources, {rest}",
        form(sealed)
    )
}

#[test]
fn signs_at_a_low_degree() {
    let under_all_rules = "3 of 5, 2 slots, 5 parties, layer off: one pattern for 0 of 125432 sources, \
        125637 of 250864 signs true, nonce and E + r of 0 of 4 attempts";
    report(&low_degree(3, 5, 2, false), under_all_rules);
}

#[test]
#[ignore = "larger sizes"]
fn signs_at_a_low_degree_in_larger_groups() {
    for (t, n, k, m, sources, right) in
        [(3, 5, 2, 5, 125_432, 125_648), (7, 10, 2, 9, 125_432, 125_182), (17, 25, 5, 25, 51_100, 128_299)]
    {
        let under_all_rules = format!(
            "{t} of {n}, {k} slots, {m} parties, layer on: one pattern for 0 of {sources} sources, \
            {right} of {} signs true, nonce and E + r of 0 of 4 attempts",
            k * sources
        );
        report(&low_degree(t, n, k, true), &under_all_rules);
    }
}

/// The same beside one corrupt party, batch after batch on one approved message, until the opened values fix s1.
#[test]
#[ignore = "minutes on the changed build"]
fn key_at_a_low_degree() {
    let key = key(3, 5);
    let (task, turned, mut system) = (least(&key, 16, 2), read::turned(&key.on), System::new(1_408));
    let one = |draw: u64| {
        let (seen, ready) = batch(&key, &task, true, draw, &NO_LIE);
        let (mut ready, (signs, alone)) = (ready.unwrap(), by_degree(&[&key.shares[0]], &seen));
        let ((x, coins), left) = (hidden(&seen, &signs), ready.desk.left());
        let row = |t: &live::Tested| {
            let x = &x[COORDINATES * t.number..][..COORDINATES];
            read::equation(&seen, &key.on, &turned, x, coins[t.number].unwrap(), t)
        };
        (alone == signs.len() / 2).then(|| Vec::from_iter(six(&mut ready, &left, APPROVED).0.iter().map(row)))
    };
    let (mut opened, mut batches) = (0, 0);
    let outcome = 'play: loop {
        let pair = std::thread::scope(|s| {
            [0, 1].map(|k| s.spawn(move || one(batches + k))).map(|t| t.join().unwrap())
        });
        for rows in pair {
            batches += 1;
            let Some(rows) = rows else {
                break 'play format!("the signs of batch {batches} are not fixed, no key");
            };
            for row in rows {
                opened += 1;
                system.add(vec![row]);
                if let Some(s1) = system.solve_from(128) {
                    let (rank, signs) = (system.rank(), forges(&key.on, &s1));
                    break 'play format!(
                        "rank {rank} at {opened} values in {batches} batches of 16, forgery {signs}"
                    );
                }
            }
        }
        assert!(system.consistent());
    };
    let outcome = format!("3 of 5, {} parties, one corrupt, layer on: {outcome}", task.group.size());
    report(&outcome, "3 of 5, 5 parties, one corrupt, layer on: the signs of batch 1 are not fixed, no key");
}

/// One corrupt party and the coordinator send no false value. They read the messages of round 3 as squares.
#[test]
fn signs_from_bare_squares() {
    let play = |t, n, m, sealed| {
        let key = key(t, n);
        let (seen, ready) = batch(&key, &task(&key, m, 4, 2).unwrap(), sealed, 0, &NO_LIE);
        let (signs, squares) = by_squares(&key.shares[0], &seen);
        let (all, rest) = (signs.len() / 2, judged(&key, &seen, &ready.unwrap(), &signs));
        format!(
            "{t} of {n}, {m} parties, one corrupt, {}: {squares} of {all} are squares, {rest}",
            form(sealed)
        )
    };
    let rest = "of 250864 signs true, nonce and E + r of 0 of 4 attempts";
    let first = format!("3 of 5, 5 parties, one corrupt, layer off: 0 of 125432 are squares, 125637 {rest}");
    report(&play(3, 5, 5, false), &first);
    let second = format!("7 of 10, 9 parties, one corrupt, layer on: 0 of 125432 are squares, 125182 {rest}");
    report(&play(7, 10, 9, true), &second);
}

fn end<T>(ready: &Result<T, moulin_majority::Abort>) -> String {
    match ready {
        Ok(_) => "the batch passes".into(),
        Err(abort) => format!("a party ends the batch with {abort:?}"),
    }
}

/// The sources of the outer signs, each with the place of its product among the values of round 4.
fn outer(l: &Layout) -> Vec<(usize, usize)> {
    (0..l.b).map(|p| (in_block(l, RUNS, RUNS - 1, p), in_block(l, 3, 2, p))).collect()
}

/// Ten parties and products of degree 8. The coordinator gives party 10 its points of the inverse roots off by one, and
/// reads by how much its next messages miss the polynomial through the nine others. No party is corrupt for this step.
/// The false point then fails the check, so what is read belongs to a batch that never meets the key.
#[test]
fn a_share_from_the_miss() {
    let key = key(7, 10);
    let task = task(&key, 10, 4, 2).unwrap();
    let l = Layout::of(&task);
    let mut moved = vec![false; 2 * l.roots];
    outer(&l).into_iter().for_each(|(n, _)| moved[l.roots + n] = true);
    let tells = |round: usize, reply: &mut Reply| {
        if round == 3 {
            read::change(&task, reply, 9, |g, x| if moved[g] { x + Fp::ONE } else { x });
        }
    };
    let next = weights(&numbers::<Fp>(&task.group.old[..9]), 9, &numbers(&[10])).remove(0);
    let (seen, ready) = batch(&key, &task, true, 0, &NO_LIE);
    let (rows, all) = (read::shown(&seen, 4), l.shown(4));
    let met =
        (0..all).filter(|&j| (0..9).fold(Fp::ZERO, |x, i| x + next[i] * rows[i][j]) == rows[9][j]).count();
    let outcome =
        format!("layer on, no lie: nine messages fix {met} of {all} values of the tenth, {}", end(&ready));
    report(&outcome, "layer on, no lie: nine messages fix 0 of 18424 values of the tenth, the batch passes");
    for sealed in [false, true] {
        let (seen, ready) =
            batch(&key, &task, sealed, 1 + u64::from(sealed), &Lies { tells: &tells, ..NO_LIE });
        let (rows, told) = (read::shown(&seen, 4), l.got(&task.group, 3, 0, 9));
        let miss = |j: usize| (0..9).fold(rows[9][j], |x, i| x - next[i] * rows[i][j]);
        let read =
            Vec::from_iter(outer(&l).into_iter().filter(|(n, _)| told.binary_search(&(l.roots + n)).is_ok()));
        // With the points of three corrupt parties, the read point fixes the signs.
        let (points, roots) = ([0, 1, 2].map(|c| read::sources(&key.shares[c], &seen)), read::roots(&seen));
        let (fit, truth) = (read::fitting(&l, &[1, 2, 3, 10]), true_signs(&key.shares, &seen));
        let signs = |&&(n, j): &&(usize, usize)| {
            let (bits, alone) =
                fit(&roots[2 * n..][..2], &[points[0][n], points[1][n], points[2][n], miss(j)]);
            alone && bits == truth[2 * n..][..2]
        };
        let own = read::sources(&key.shares[9], &seen);
        let (shares, signs) =
            (read.iter().filter(|&&(n, j)| miss(j) == own[n]).count(), read.iter().filter(signs).count());
        let (all, end) = (read.len(), end(&ready));
        let line = |a, b, end| {
            format!("{}: {a} of {all} shares of party 10, both signs of {b}, {end}", form(sealed))
        };
        report(&line(shares, signs, &end[..]), &line(0, 0, "a party ends the batch with Inconsistent"));
    }
}

/// The deviation of the first part of the nonces mod q, and the signatures on all attempts.
fn narrow(key: &Key, ready: &mut Ready) -> String {
    let (left, mut squares) = (ready.desk.left(), 0);
    for &i in &left {
        let (mask, public) =
            (held(ready, i.into(), |a| &a.mask[..1_280]).unwrap(), &ready.desk.attempts[i as usize]);
        let y = mask.iter().zip(&public.as_ref().unwrap().public).map(|(&a, &b): (&Fq, &Fq)| centred(a + b));
        squares += y.map(|y| (y * y) as u64).sum::<u64>();
    }
    let signatures = six(ready, &left, APPROVED).1;
    signatures.iter().for_each(|s| stock::assert_verifies(key.on.key.bytes(), b"", &APPROVED[2..], s));
    let deviation = (squares / (1_280 * left.len() as u64)).isqrt();
    format!("deviation of y {deviation}, {} of {} attempts sign", signatures.len(), left.len())
}

/// The coordinator alone scales what it returns for the outer signs: the inverse roots by 0, or the roots by the lift
/// and the inverse roots by its inverse. Either cancels the nonce mod q, and the dither stays.
#[test]
fn scaled_signs() {
    let key = key(3, 5);
    let task = task(&key, 5, 8, 2).unwrap();
    let (l, refused) = (Layout::of(&task), "a party ends the batch with FalseRelation");
    let passes = "the batch passes, deviation of y 70057, 7 of 8 attempts sign";
    for (draw, name, expected) in
        [(0, "no lie", passes), (1, "inverse roots 0", refused), (2, "roots scaled", refused)]
    {
        let mut by = vec![Fp::ONE; 2 * l.roots];
        for (p, (n, _)) in outer(&l).into_iter().enumerate() {
            let lift = Fp::reduce(task.params.lift(256 * (p / l.c % 11)));
            match name {
                "inverse roots 0" => by[l.roots + n] = Fp::ZERO,
                "roots scaled" => (by[n], by[l.roots + n]) = (lift, lift.inv()),
                _ => {}
            }
        }
        let tells = |round: usize, reply: &mut Reply| {
            (0..if round == 3 { 5 } else { 0 }).for_each(|j| read::change(&task, reply, j, |g, x| by[g] * x));
        };
        let mut ready = batch(&key, &task, true, draw, &Lies { tells: &tells, ..NO_LIE }).1;
        let (end, more) =
            (end(&ready), ready.as_mut().map_or(String::new(), |r| format!(", {}", narrow(&key, r))));
        report(&format!("layer on, {name}: {end}{more}"), &format!("layer on, {name}: {expected}"));
    }
}

/// The coordinator alone raises E + r in slot 0 of each relation that ties it to a holder's value, and lowers it as much
/// in slot 1. It then spends the attempts of slot 0. The judge makes the rejection test on the true E + r. A last run
/// has the error in slot 0 alone.
#[test]
fn errors_in_two_slots() {
    let key = key(3, 5);
    let task = task(&key, 5, 16, 2).unwrap();
    let (l, raise) = (Layout::of(&task), Fp::from_i64(1_500_000_000_000));
    let w = weights(&numbers::<Fp>(&task.group.old), 5, &slots(0, 2));
    let over = raise * (w[0][0] * w[1][1] - w[0][1] * w[1][0]).inv();
    let hears = |both: bool, round: usize, sent: &mut [Vec<u8>]| {
        let second = if both { Fp::ONE } else { Fp::ZERO };
        let by = [over * (w[1][1] + second * w[0][1]), -over * (second * w[0][0] + w[1][0])];
        for i in 0..if round == 11 { 2 } else { 0 } {
            let bytes = Vector::values(l.shown(11)).len();
            let mut x = read_values::<Fp>(&sent[i][..bytes]);
            (0..2 * l.groups).map(|c| 2 * l.groups + coins::TIED * c).for_each(|j| x[j] = x[j] + by[i]);
            sent[i][..bytes].copy_from_slice(&write_values(&x[..l.shown(11)]));
        }
    };
    for (draw, sealed, both) in [(0, false, true), (1, true, true), (2, true, false)] {
        let lies = Lies { hears: &|round, sent| hears(both, round, sent), ..NO_LIE };
        let (seen, ready) = batch(&key, &task, sealed, draw, &lies);
        let start = format!("{}, {}", form(sealed), if both { "two slots" } else { "slot 0 alone" });
        let mut outcome = format!("{start}: {}", end(&ready));
        if let Ok(mut ready) = ready {
            let (truth, mut counts) = (hidden(&seen, &true_signs(&key.shares, &seen)).1, [0; 3]);
            for i in ready.desk.left().into_iter().filter(|i| i % 2 == 0) {
                let coin = held(&ready, i.into(), |a| &a.coin).unwrap();
                let (tested, signatures) = six(&mut ready, &[i], APPROVED);
                let cells = admitted(&task.params, tested[0].v - coin[0] + truth[i as usize].unwrap());
                let rejected = !cells.iter().zip(&coin[1..]).any(|(&cell, &bit)| cell && bit == Fp::ONE);
                let signed =
                    signatures.iter().any(|s| stock::verifies(key.on.key.bytes(), b"", &APPROVED[2..], s));
                counts = [
                    counts[0] + 1,
                    counts[1] + usize::from(rejected),
                    counts[2] + usize::from(rejected && signed),
                ];
            }
            let [all, rejected, left] = counts;
            outcome +=
                &format!(", the true test rejects {rejected} of {all} attempts, and {left} of these sign");
        }
        report(&outcome, &format!("{start}: a party ends the batch with FalseRelation"));
    }
}
