//! Rules of the session in the plain form, each played on the crate as built and, by tools/variants.py, on a variant
//! without it.
mod rogue;
use attacks_pingo::{expect, say, under};
use num_bigint::BigUint;
use pingo::engine::Layout;
use pingo::field::Fe;
use pingo::params::{Derived, ENDS, TAILS};
use rayon::prelude::*;
use rogue::{Claim, Plan, Table, dealt, encode, through};
use std::collections::BTreeSet;

/// The coordinator calls attempts whose sum lies outside the window. At Prove it moves the score of another slot, and
/// at Answer the score at the place of the signer that it asks. Idle signers get the true list, or one that is moved.
fn outside(active: usize, corrupt: &[usize], blocks: &[usize], moved: bool) -> String {
    let (plans, layout): (Vec<_>, _) =
        (corrupt.iter().map(|&p| (p, Plan::default())).collect(), Layout { blocks: 20, attempts: 4 });
    let mut t = Table::new(&dealt(7, active), layout, 0, &plans, 0);
    let (mut calls, mut signed, mut refused, middle) = (0, 0, 0, (t.g.d.low + t.g.d.high) as i64 / 2);
    for &b in blocks {
        let (x, actives) = (t.scored(b), t.actives(b));
        let low = |&k: &usize| x.picks[k].is_some() && t.opened(&x, k) < t.g.d.low as i64;
        let Some(k) = (0..layout.attempts).find(low) else { continue };
        let (by, gap) = ((middle - t.opened(&x, k)) as u16, t.judge_gap(&x, k));
        let shown = |p: usize, last: bool, list: &mut [u16]| {
            if let Some(a) = actives.iter().position(|&i| i == p) {
                let at = if last { a } else { (a + 1) % list.len() };
                list[at] = (list[at] + by) & 8191;
            } else if moved {
                list[0] = (list[0] + by) & 8191;
            }
        };
        let claims: Vec<Option<Claim>> = actives.iter().map(|_| None).collect();
        match t.call(&x, k, &claims, &shown) {
            Ok(signature) => signed += usize::from(signature.is_some() && gap < 0),
            Err(_) => refused += 1,
        }
        calls += 1;
    }
    format!("{calls} calls below the window, {signed} sign, {refused} are refused")
}

/// On a thread named copy-first the variant puts the own score in before the test, which section 3 of the proof allows
/// in place of the equality in (C12).
#[test]
fn the_window_reads_the_hashed_list() {
    let (ten, turn) = (Vec::from_iter(0..10), [0, 5, 10, 15]);
    let all = [
        ("5 of 7 with five active, nobody corrupt", outside(5, &[], &ten, false)),
        ("the same on a thread named copy-first", under("copy-first", || outside(5, &[], &ten, false))),
        ("three active, both idle signers corrupt", outside(3, &[3, 4], &turn, false)),
        ("three active, an honest idle signer gets the true list", outside(3, &[3], &turn, false)),
        ("three active, an honest idle signer gets a moved list", outside(3, &[3], &turn, true)),
    ];
    for (what, outcome) in all {
        say!("{what}: {outcome}");
        expect(outcome.contains(" 0 sign"));
    }
}

/// Signs on the first blocks of a ready pool in which a call is lawful, with cheaters at their best lawful scores.
fn signs(t: &mut Table) -> bool {
    (0..t.layout.blocks).any(|b| {
        let x = t.scored(b);
        let call = (0..t.layout.attempts).filter(|&k| x.picks[k].is_some()).find_map(|k| {
            let claims: Vec<_> = t.attempts(&x, k).iter().map(|a| a.as_ref().map(Claim::best)).collect();
            let best: i64 = claims.iter().flatten().map(|c| c.on.lawful()[1].0).sum();
            t.g.d.in_window((t.opened(&x, k) + best).rem_euclid(8192) as u32).then_some((k, claims))
        });
        call.is_some_and(|(k, claims)| t.call(&x, k, &claims, &|_, _, _| {}).unwrap().is_some())
    })
}

/// The coordinator alone sends each coefficient of the true toss as c or as c + P. Each choice runs on a pool of its own.
#[test]
fn a_field_value_has_one_encoding() {
    let (keys, layout) = (dealt(7, 3), Layout { blocks: 5, attempts: 4 });
    let p: BigUint = (BigUint::from(1u8) << 255) - 19u8;
    let one = |choice: u64| {
        let mut t = Table::tossed(&keys, layout, choice, &[], 0);
        let toss = t.true_toss();
        let written = |choice: u64| {
            let word = |(l, c): (usize, &Fe)| {
                let whole: BigUint = BigUint::from_bytes_le(&c.encode()) + &p * (choice >> l & 1);
                let mut bytes = whole.to_bytes_le();
                bytes.resize(32, 0);
                bytes
            };
            toss.iter().enumerate().flat_map(word).collect::<Vec<u8>>()
        };
        let names: BTreeSet<_> = (0..8).map(|c| t.turn(&written(c))).collect();
        let ready = t.ready(&written(choice)).is_ok();
        (names.len(), ready, ready && signs(&mut t))
    };
    let all: Vec<_> = (0..8).into_par_iter().map(one).collect();
    let (ready, signed) = (all.iter().filter(|x| x.1).count(), all.iter().filter(|x| x.2).count());
    say!(
        "the 8 ways to write the toss give {} values of tr; all signers accept {ready}, and {signed} sign",
        all[0].0
    );
    expect(all[0].0 == 8 && ready == 1 && signed == 1);
}

const BOTH: [(usize, Plan); 2] =
    [(0, Plan { no_kappa: true, mirrored: false }), (1, Plan { no_kappa: true, mirrored: false })];

/// The cheaters at places 0 and 1 claim kappa = 0, so a toss fixes their best scores on attempt 0 of block 0. The
/// coordinator tries polynomials with five coefficients through the three honest points, by hash calls alone, keeps
/// the one with the best total, and calls this attempt if the total takes the opened sum into the window.
#[test]
#[ignore = "about two minutes"]
fn the_toss_has_f_plus_one_coefficients() {
    let (keys, layout) = (dealt(7, 3), Layout { blocks: 1, attempts: 1 });
    let wide = |t: &Table, j: u64| {
        let honest = [2, 3, 4].map(|p| (p + 1, t.points[p]));
        encode(&through(&[&honest[..], &[(1, Fe::small(j)), (2, Fe::ONE)]].concat()))
    };
    let best = |t: &Table, bytes: &[u8]| {
        let tr = t.turn(bytes);
        [0, 1].map(|p| t.attempt(&tr, p, 0, 0, &[0; 256], 0).lawful()[1].0).iter().sum::<i64>()
    };
    let d = keys[0].group().d;
    // The claimed total, whether the opened sum is the true one, and whether the call signs.
    let finish = |t: &mut Table| {
        let x = t.scored(0);
        let claims: Vec<_> = t.attempts(&x, 0).iter().map(|a| a.as_ref().map(Claim::best)).collect();
        let claimed: i64 = claims.iter().flatten().map(|c| c.on.lawful()[1].0).sum();
        let opened = t.opened(&x, 0);
        let read = opened == t.judge_coins()[0] as i64 + t.judge_scores(&x, 0);
        let called = d.in_window((opened + claimed).rem_euclid(8192) as u32);
        (claimed, read, called && t.call(&x, 0, &claims, &|_, _, _| {}).unwrap().is_some())
    };
    for tries in [1u64, 16, 256, 1024] {
        let pool = |number: u64| {
            let mut t = Table::tossed(&keys, layout, number, &BOTH, 0);
            let forecast = |tr| t.forecast(&tr, 0, 0, 0) + t.forecast(&tr, 1, 0, 0);
            let j = (0..tries).max_by_key(|&j| forecast(t.turn(&wide(&t, j)))).unwrap();
            let planned = best(&t, &wide(&t, j));
            let (once, _, signs) = finish(&mut Table::new(&keys, layout, number, &BOTH, 0));
            if t.ready(&wide(&t, j)).is_err() {
                return [planned, once, signs.into(), 0, 0, 0, 0, 0];
            }
            let (claimed, read, signed) = finish(&mut t);
            let rest = [claimed == planned, read, signed, signed && !signs].map(i64::from);
            [planned, once, signs.into(), 1, rest[0], rest[1], rest[2], rest[3]]
        };
        let pools = 64;
        let all: Vec<_> = (0..pools).into_par_iter().map(|n| pool(1000 * tries + n)).collect();
        let sum = |i: usize| all.iter().map(|x| x[i]).sum::<i64>();
        let mean = |i: usize| sum(i) as f64 / pools as f64;
        say!(
            "{tries} tried in each of {pools} pools: best total {:.0} units in the mean (rule {:.0}); on the true toss \
             {:.0} units, and {} sign; on the best toss {} pools ready, {} totals as planned, {} opened sums read, {} \
             sign, {} of them on this toss alone",
            mean(0),
            rule(tries, &d),
            mean(1),
            sum(2),
            sum(3),
            sum(4),
            sum(5),
            sum(6),
            sum(7)
        );
        expect(sum(3) == 0 && (mean(0) - rule(tries, &d)).abs() < 8.0);
    }
    let mut t = Table::tossed(&keys, Layout { blocks: 5, attempts: 4 }, 1, &BOTH, 0);
    let three = encode(&through(&[(1, Fe::ONE), (3, t.points[2]), (4, t.points[3])]));
    let refused = t.ready(&three).is_err();
    say!("three false coefficients through two honest points are refused: {refused}");
    expect(refused);
}

/// The mean of the best of n totals of two scores. A best score is B times the mean end of a shell times the positive
/// part of a cosine of deviation 1/16, plus the tolerance, less half and the half unit that rounding down loses.
fn rule(n: u64, d: &Derived) -> f64 {
    let chance = |l: usize| (TAILS[l] - TAILS.get(l + 1).unwrap_or(&0)) as f64 / 2f64.powi(32);
    let end = (0..16).map(|l| chance(l) * ENDS[l] as f64 / 4096.0).sum::<f64>();
    let (step, reach) = (0.01, 1200);
    let mut one: Vec<f64> =
        (0..reach).map(|i| step * (-0.5 * (step * (i as f64 + 0.5)).powi(2)).exp() / 2.506_628).collect();
    one[0] += 0.5;
    let two = |s: usize| (0..=s).map(|i| one[i] * one[s - i]).sum::<f64>();
    let mut below = 0.0;
    let mut mean = 0.0;
    for s in 0..reach {
        below += two(s);
        mean += step * (1.0 - below.min(1.0).powi(n as i32));
    }
    let forced = (d.tolerance - d.half) as f64 / 2f64.powi(63) - 0.5;
    d.b as f64 / 16384.0 * end / 16.0 * mean + 2.0 * forced
}
