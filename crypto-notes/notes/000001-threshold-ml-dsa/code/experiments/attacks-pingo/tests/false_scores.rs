//! False scores in whole sessions of the plain form, at 5 of 7 with three active signers. A false score *signs* if the
//! stock verifiers accept a signature on an attempt that no lawful scores of the corrupt signers put in the window.
#![allow(clippy::type_complexity)]
mod rogue;
use attacks_pingo::{expect, say};
use num_bigint::BigInt;
use pingo::engine::Layout;
use pingo::params::{ENDS, LEAF, TAILS, at};
use pingo::relation::rule;
use rayon::prelude::*;
use rogue::{Attempt, Block, Claim, Plan, Table, dealt};

const UNITS: f64 = 369.33;

/// Roots whose squares sum to n, by a search from the top.
fn squares(n: i128, count: usize) -> Option<Vec<i128>> {
    let root = n.isqrt();
    if count == 1 {
        return (root * root == n).then(|| vec![root]);
    }
    let tries = if count == 2 { root + 1 } else { root.min(64) + 1 };
    (0..tries).find_map(|j| squares(n - (root - j).pow(2), count - 1).map(|r| [vec![root - j], r].concat()))
}

/// One call in each block in which the listed cheaters are all active. pick gives their claims on an attempt, from the
/// sum that has opened, or None. It gives the calls, the false scores that sign and the widest gap among them.
fn play(
    corrupt: &[usize],
    (off, divides): (u64, bool),
    layout: Layout,
    near: i64,
    pick: &dyn Fn(usize, i64, &[&Attempt]) -> Option<Vec<Claim>>,
) -> (usize, usize, i64) {
    let plans: Vec<_> = corrupt.iter().map(|&p| (p, Plan::default())).collect();
    let mut t = Table::new(&dealt(7, 3), layout, 0, &plans, off);
    t.divides = divides;
    let (mut calls, mut signed, mut widest, low) = (0, 0, 0, t.g.d.low as i64);
    for b in 0..layout.blocks {
        if !corrupt.iter().all(|p| t.actives(b).contains(p)) {
            continue;
        }
        let x: Block = t.scored(b);
        let claims = |k: usize| {
            let opened = t.opened(&x, k);
            (x.picks[k].is_some() && (low - near..low).contains(&opened)).then_some(())?;
            let on = t.attempts(&x, k);
            let best: i64 = on.iter().flatten().map(|a| a.lawful()[1].0).sum();
            (opened + best < low).then_some(())?;
            let mut made = pick(calls, opened, &on.iter().flatten().collect::<Vec<_>>())?.into_iter();
            Some((k, on.iter().map(|a| a.as_ref().and_then(|_| made.next())).collect::<Vec<_>>()))
        };
        let Some((k, claims)) = (0..layout.attempts).find_map(claims) else { continue };
        let gap = t.judge_gap(&x, k);
        calls += 1;
        if t.call(&x, k, &claims, &|_, _, _| {}).unwrap().is_some() && gap != 0 {
            (signed, widest) = (signed + 1, widest.max(gap.abs()));
        }
    }
    (calls, signed, widest)
}

/// The same play under all rules, with one other equation left out, and with the named one left out.
fn thrice(what: &str, equation: usize, run: &(dyn Fn(u64) -> (usize, usize, i64) + Sync)) {
    let cases =
        [(0, "all rules"), (1 << rule::NORM, "(R1) left out"), (1 << equation, "its equation left out")];
    let out: Vec<_> = cases.par_iter().map(|c| run(c.0)).collect();
    for (case, (calls, signed, widest)) in cases.iter().zip(&out) {
        say!(
            "{what}, {}: {signed} of {calls} false scores sign, up to {widest} units from a lawful call",
            case.1
        );
    }
    expect(out[0].0 >= 3 && out[0].1 == 0 && out[1].1 == 0 && out[2].1 + 1 >= out[2].0);
}

/// The cheater sets e_1 to e_15 to 1, so the derived e_0 is -14. The end of (R4) is then the sum of e_l H_l, and the
/// wrap takes the rank below zero, where (R3) holds.
#[test]
fn all_shell_bits_give_a_radius_of_55() {
    let end = ENDS[1..].iter().sum::<i64>() - 14 * ENDS[0];
    let bound = TAILS[1..].iter().map(|&t| t as i128 - 1).sum::<i128>() - 14 * (TAILS[0] as i128 - 1);
    say!(
        "the radius that it proves: {:.2}; the end of the top shell: {:.2}",
        end as f64 / 4096.0,
        98377.0 / 4096.0
    );
    let pick = |_, opened: i64, on: &[&Attempt]| {
        let (a, score) = (on[0], on[0].top(end));
        (opened + score >= a.d.low as i64).then_some(())?;
        let mut x = a.entries(score, end);
        x[at::SHELL..at::SHELL + 15].fill(1);
        x[at::WRAP] += 1;
        let rank = (a.u + a.shift) as i128 - (x[at::WRAP] << 32);
        x[at::SQUARES + 3..at::SQUARES + 7].copy_from_slice(&squares(4 * rank * (bound - rank) + 1, 4)?);
        x[at::SQUARES + 7..at::SQUARES + 10].copy_from_slice(&[1, 0, 0]);
        Some(vec![Claim::new(a, score, x)])
    };
    let layout = Layout { blocks: 15, attempts: 32 };
    thrice("e_0", rule::SHELL, &|off| play(&[0], (off, false), layout, 300, &pick));
}

/// The moves of two cheaters: the first moves its score by a listed number, and the second takes the sum to the
/// middle of the window.
const MOVES: [i64; 6] = [4096, -3324, 1108, -256, 64, -4];

fn moves(call: usize, opened: i64, on: &[&Attempt]) -> [(i64, i64, i64); 2] {
    let ([one, two], d) = ([on[0].lawful()[1], on[1].lawful()[1]], on[0].d);
    let first = MOVES[call % MOVES.len()];
    let second = ((d.low + d.high) as i64 / 2 - opened - one.0 - two.0 - first) & !1;
    [(one.0, one.1, first), (two.0, two.1, (second + 4096).rem_euclid(8192) - 4096)]
}

/// The sent score moves by an even number, and the lowest bit of the mask takes the move back.
#[test]
fn a_mask_bit_that_is_no_bit_moves_a_score_by_11_nats() {
    let pick = |call, opened, on: &[&Attempt]| {
        let one = |(a, (score, radius, by)): (&&Attempt, (i64, i64, i64))| {
            let (mut x, sent) = (a.entries(score, radius), a.sent(score + by));
            x[at::HALVES] += by as i128 / 2;
            x[at::CARRY] = ((sent as i64 + pingo::seeds::mask_of(&a.sums) as i64 - score - by) >> 13) as i128;
            Claim { sent, ..Claim::new(a, score, x) }
        };
        Some(on.iter().zip(moves(call, opened, on)).map(one).collect())
    };
    say!(
        "the first cheater moves its score by {MOVES:?} units, one move in each call (4096 are {:.1} nats), and the second takes the total to the window",
        4096.0 / UNITS
    );
    let layout = Layout { blocks: 15, attempts: 4 };
    thrice("(R10) at the lowest bit", rule::BIT, &|off| play(&[0, 1], (off, false), layout, 2000, &pick));
}

/// The true gap of a false score, with roots of Theta^2 - eta^2 + P near 2^127, each against the sign of its mask.
#[test]
fn long_roots_wrap_modulo_p() {
    let pick = |call, opened, on: &[&Attempt]| {
        let one = |(a, (score, radius, by)): (&&Attempt, (i64, i64, i64))| {
            let (x, last) = (a.entries(score + by, radius), at::SQUARES + 16);
            let goal: BigInt = (BigInt::from(1) << 255) - 19 + BigInt::from(a.d.tolerance).pow(2);
            let goal = goal - BigInt::from(x[at::GAP]).pow(2);
            let wrap = move |masks: &[i128]| {
                let roots = |[i, j]: [u8; 2]| {
                    let one: BigInt = (&goal / 2u8).sqrt() - i;
                    let two = (&goal - &one * &one).sqrt() + j;
                    let left = &goal - &one * &one - &two * &two;
                    let [one, two, left] = [one, two, left].map(|v| i128::try_from(v).ok());
                    left?.checked_add(masks[last + 2 - LEAF])?;
                    Some([
                        -masks[last - LEAF].signum() * one?,
                        -masks[last + 1 - LEAF].signum() * two?,
                        left?,
                    ])
                };
                let found = [[0, 0], [0, 1], [1, 0], [1, 1]].into_iter().find_map(roots);
                [&x[..last], &found.expect("roots that fit 128 bits")].concat()
            };
            Claim { on: (*a).clone(), sent: a.sent(score + by), entries: Box::new(wrap) }
        };
        Some(on.iter().zip(moves(call, opened, on)).map(one).collect())
    };
    let (calls, signed, widest) = play(&[0, 1], (0, false), Layout { blocks: 30, attempts: 4 }, 2000, &pick);
    say!(
        "two cheaters, first moves {MOVES:?}: {signed} of {calls} false scores sign, up to {widest} units off"
    );
    expect(calls >= 6 && signed == 0);
}

/// Both cheaters send false scores with the entries that the crate forms for them, so the check value is not zero. They
/// solve the sum toward the honest keeper for the one piece that they lack.
#[test]
fn key_and_blind_need_two_labels() {
    let pick = |call, opened, on: &[&Attempt]| {
        let one = |(a, (n, radius, by)): (&&Attempt, (i64, i64, i64))| {
            Claim::new(a, n + by, a.entries(n + by, radius))
        };
        Some(on.iter().zip(moves(call, opened, on)).map(one).collect())
    };
    for divides in [true, false] {
        let (calls, signed, _) = play(&[0, 1], (0, divides), Layout { blocks: 15, attempts: 4 }, 2000, &pick);
        say!(
            "two cheaters, {}: {signed} of {calls} false scores sign",
            if divides { "dividing" } else { "not dividing" }
        );
        expect(calls >= 4 && signed == 0);
    }
}

/// The cheater holds a and -a in two leaves of a block. On attempt 0 it opens the leaf with the higher score, and the
/// coordinator calls if this score reaches the window.
#[test]
#[ignore = "about a minute"]
fn a_second_leaf_gives_the_better_sign() {
    let (keys, layout) = (dealt(7, 3), Layout { blocks: 100, attempts: 2 });
    let pool = |number: u64| {
        let mut t = Table::new(&keys, layout, number, &[(0, Plan { mirrored: true, no_kappa: true })], 0);
        let (mut seen, window) = (Vec::new(), t.g.d.low as i64..t.g.d.high as i64);
        for b in (0..layout.blocks).filter(|b| [0, 3, 4].contains(&(b % 5))) {
            let x = t.scored(b);
            let Some(pick) = &x.picks[0] else { continue };
            let [own, other] = [0, 1].map(|leaf| Claim::best(&t.attempt(&t.tr, 0, b, 0, &pick.c, leaf)));
            let [one, two] = [&own, &other].map(|c| c.on.lawful()[1].0);
            let called = window.contains(&(t.opened(&x, 0) + one.max(two)));
            let claim = if two > one { other } else { own };
            let mut claims: Vec<_> = t.actives(b).iter().map(|_| None).collect();
            claims[t.actives(b).iter().position(|&p| p == 0).unwrap()] = Some(claim);
            let gap = t.judge_gap(&x, 0);
            let signs = called && t.call(&x, 0, &claims, &|_, _, _| {}).is_ok_and(|s| s.is_some());
            seen.push((one, two, called, signs, gap));
        }
        seen
    };
    let seen: Vec<_> = (0..12).into_par_iter().flat_map(pool).collect();
    let count = |test: &dyn Fn(&(i64, i64, bool, bool, i64)) -> bool| seen.iter().filter(|x| test(x)).count();
    let [own, other] = [false, true]
        .map(|second| (count(&|x| (x.1 > x.0) == second && x.3), count(&|x| (x.1 > x.0) == second && x.2)));
    say!(
        "calls on the own leaf: {} of {} sign; on the second leaf: {} of {} sign",
        own.0,
        own.1,
        other.0,
        other.1
    );
    say!("false scores that sign: {}", count(&|x| x.3 && x.4 != 0));
    for level in [0, 25, 50] {
        let (one, both) = (count(&|x| x.0 >= level + 3), count(&|x| x.0.max(x.1) >= level + 3));
        say!(
            "by the cheater's own count, best scores of {} units or more in {} attempts: {one} on one leaf, {both} on two",
            level + 3,
            seen.len()
        );
    }
    expect(own.0 + 8 > own.1 && own.1 > 50 && other.0 == 0);
}
