//! Helped Moulin with honest holders whose builds differ. The parties run the source of moulin/helped, and another build
//! is the same source with the changes of odd::Build, or with World::slip. Each play runs beside two cheaters among five
//! holders.
#![allow(
    clippy::collapsible_if,
    clippy::large_enum_variant,
    clippy::result_large_err,
    clippy::type_complexity
)]
#![allow(dead_code, unexpected_cfgs, unused_imports, unused_variables)]
mod batch;
#[path = "../../../../moulin/helped/src/committee.rs"]
mod committee;
mod deposit {
    include!(concat!(env!("OUT_DIR"), "/deposit.rs"));
}
mod odd;
mod online;
#[path = "../../../../moulin/helped/support/run.rs"]
mod run;
mod short {
    include!(concat!(env!("OUT_DIR"), "/short.rs"));
}
#[path = "../../../../moulin/helped/src/tags.rs"]
mod tags;

use attacks_moulin_helped::linear::System;
use attacks_moulin_helped::{centred, forges, report, true_s1};
use batch::{Made, World};
use harness::stock;
use moulin_core::dist::CELL_LOG;
use moulin_core::field::{Fp, Fq, P, Scalar};
use moulin_core::fips::{Challenge, LEN_K, inverse_ntt, ntt};
use moulin_core::pick::Pick;
use moulin_majority::sign::{Attempt, Batch, statistic};
use moulin_majority::suite::{PAD, PARAMS};
use odd::{Build, Builds};
use online::{Scene, Seen, Truth, Values, answer, begin, cut, deposit, four, moved, plus, six, sums};
use std::sync::Mutex;

const MESSAGE: &[u8] = b"\0\0approved";
const CRATE: Build = Build {
    key: 0,
    scale: 0,
    window: 0,
    matrix: false,
    v: 0,
    inside: 0,
    w: 0,
    ends: None,
    other: None,
    slip: None,
};
const KEY: Build = Build { key: 1, ..CRATE };

/// The batches of a play, with the layer on in every second one: 8 of 20 attempts under tools/variants.py, and else
/// one of 8.
fn batches(w: &World, target: Option<usize>) -> impl Iterator<Item = Made> {
    let (count, attempts) = if std::env::var_os("PLAY_REPORT").is_some() { (8, 20) } else { (1, 8) };
    (0..count).map(move |draw| w.batch(attempts, draw, draw % 2 == 0, target))
}

/// One phase on an attempt.
type Phase<'a> = &'a (dyn Fn(Builds, &mut Scene, &Made, u8) -> Option<Seen> + Sync);

/// A play: its name, the builds, its phase, and its counts under all rules: responses read on rejected attempts, these
/// attempts, their signatures that verify, responses read on accepted attempts, these attempts, and reads on a false w.
type Play<'a> = (&'a str, Builds<'a>, Phase<'a>, [usize; 6]);

/// Runs each play on each attempt of the same batches.
fn count(w: &World, batches: impl Iterator<Item = Made>, plays: &[Play]) {
    let mut counts = vec![[0; 6]; plays.len()];
    for mut made in batches {
        let scenes = Vec::from_iter(plays.iter().map(|play| deposit(w, &mut made, play.1)));
        std::thread::scope(|s| {
            for ((play, mut scene), count) in plays.iter().zip(scenes).zip(&mut counts) {
                let made = &made;
                s.spawn(move || {
                    odd::install(play.1);
                    for number in made.desk.left() {
                        let Some(seen) = play.2(play.1, &mut scene, made, number) else { continue };
                        let [rejected, read, false_w] = Truth(w, made, number).judge(&seen);
                        let valid = |sig| stock::verifies(w.on.key.bytes(), b"", &MESSAGE[2..], sig);
                        let at = if rejected { 0 } else { 3 };
                        count[at] += usize::from(read);
                        count[at + 1] += 1;
                        count[2] += usize::from(rejected && seen.signature.as_deref().is_some_and(valid));
                        count[5] += usize::from(read && false_w);
                    }
                });
            }
        });
    }
    for (play, count) in plays.iter().zip(counts) {
        let line = |[a, b, c, d, e, f]: [usize; 6]| {
            format!(
                "{}: read {a} of {b} rejected ({c} verify), {d} of {e} accepted, {f} on a false w",
                play.0
            )
        };
        report(&line(count), &line(play.3));
    }
}

fn at(batch: &Batch, number: u8) -> &Attempt {
    batch.attempts[number as usize].as_ref().unwrap()
}

fn times<F: Scalar>(x: F, y: &[F]) -> Vec<F> {
    y.iter().map(|&y| x * y).collect()
}

/// Four rounds beside holders that form another opened key less mask. Each adds to the deposited MAC of v its point of
/// the MAC key times its point of the move of v, and a signer adds the latter to v too. The coordinator reports the
/// value that the MAC now fits, and takes off the part that the cheaters' points of the MAC key give. Both read the
/// move of v, for which it takes the guess.
fn fitted(
    w: &World,
    guess: &dyn Fn(&Pick) -> Fp,
    odd: Builds,
    s: &mut Scene,
    made: &Made,
    n: u8,
) -> Option<Seen> {
    let keys = w.corrupt.map(|c| &made.held[c].extra.0[..4]);
    let lie = |r: usize, pick: Option<&Pick>, sums: &mut Values| {
        let Some(pick) = pick else { return };
        let moves = w.corrupt.map(|c| [moved(&made.held[c], pick, at(&made.held[c], n))]);
        for &(j, _) in odd {
            let point = w.split::<Fp>(j)[0] * guess(pick) + w.known(j, [&moves[0], &moves[1]])[0];
            if r == 2 {
                sums.0[0] = sums.0[0] + (w.weight::<Fp>(&w.honest, j) - w.weight(&w.places(), j)) * point;
            } else {
                plus(&mut sums.0, -1, &times(w.weight::<Fp>(&[0, 1, 2, 3, 4], j) * point, &w.known(j, keys)));
            }
        }
    };
    four(w, s, n, MESSAGE, &lie)
}

/// A signer takes v one too high against its point of the MAC key. The coordinator reports v less the weight of this
/// point, and takes off the part that the cheaters' points give. At signer 3 the weight is 1/10, so v moves up by about
/// P/10, which is more than the lower end of the window.
fn misread_v(w: &World, odd: Builds, s: &mut Scene, made: &Made, n: u8) -> Option<Seen> {
    let (j, keys) = (odd[0].0, w.corrupt.map(|c| &made.held[c].extra.0[..4]));
    let weight = w.weight::<Fp>(&w.places(), j);
    four(w, s, n, MESSAGE, &|r, _, sums| match r {
        2 => sums.0[0] = sums.0[0] - weight * w.split::<Fp>(j)[0],
        3 => plus(&mut sums.0, 1, &times(weight, &w.known(j, keys))),
        _ => {}
    })
}

/// The same for the first value of w.
fn misread_w(w: &World, odd: Builds, s: &mut Scene, made: &Made, n: u8) -> Option<Seen> {
    let (j, keys) = (odd[0].0, w.corrupt.map(|c| &made.held[c].extra.1[..8]));
    let weight = w.weight::<Fq>(&w.places(), j);
    four(w, s, n, MESSAGE, &|r, _, sums| match r {
        1 => sums.1[0] = sums.1[0] - weight * w.split::<Fq>(j)[0],
        2 => plus(&mut sums.1, 1, &times(weight, &w.known(j, keys))),
        _ => {}
    })
}

/// A z - c t less the reported w, with z from the last sum. In a true run it is minus the second part of the response.
fn second_part(w: &World, made: &Made, n: u8, seen: &Seen) -> Vec<Fq> {
    let (key, public, mut z) = (&w.on.key, at(&made.desk, n), seen.z.clone());
    plus(&mut z, 1, &public.public);
    let mut left = key.matrix().times(&z).to_vec();
    for known in [&Challenge::of(&seen.pick.c).times(key.t()), &seen.w, &public.image] {
        plus(&mut left, -1, known);
    }
    left
}

/// The x with c x = y in the ring mod a small prime p, if c is a unit there.
fn over_c(c: &[i64; 256], y: &[i64], p: i64) -> Option<Vec<i64>> {
    let entry = |i: usize, k: usize| if i >= k { c[i - k] } else { -c[256 + i - k] };
    let row = |i: usize| Vec::from_iter((0..256).map(|k| entry(i, k)).chain([y[i]]).map(|x| x.rem_euclid(p)));
    let mut rows = Vec::from_iter((0..256).map(row));
    for k in 0..256 {
        let pivot = (k..256).find(|&i| rows[i][k] != 0)?;
        rows.swap(k, pivot);
        let scaled = Vec::from_iter(rows[k].iter().map(|x| x * rows[k][k].pow(3) % p));
        for row in &mut rows {
            let factor = row[k];
            row.iter_mut().zip(&scaled).for_each(|(x, y)| *x = (*x - factor * y).rem_euclid(p));
        }
        rows[k] = scaled;
    }
    Some(rows.iter().map(|row| row[256]).collect())
}

/// The first ring element of s1, from a phase in which signer 2 slipped in the image of its mask. The reported w holds
/// its weighted point of the first element of the mask, which is the last sum less c s1. The weight is -9/10, so c s1
/// shows mod 10.
fn from_matrix(w: &World, made: &Made, n: u8, seen: &Seen) -> Option<Vec<Fq>> {
    let (mut left, weight) =
        (second_part(w, made, n, seen).drain(256..512).collect::<Vec<_>>(), w.weight(&w.places(), 1));
    let factor = weight * w.split::<Fq>(1)[0];
    plus(&mut left, 1, &times(weight, &w.known(1, w.corrupt.map(|c| &at(&made.held[c], n).mask[..256]))));
    plus(&mut left, 1, &times(factor, &seen.z[..256]));
    let digit = |&x: &Fq| (0..10).find(|&k| centred(x - factor * Fq::from_i64(k)).abs() < 1 << 18);
    let digits = Option::<Vec<_>>::from_iter(left.iter().map(digit))?;
    let (a, b) = (over_c(&seen.pick.c, &digits, 2)?, over_c(&seen.pick.c, &digits, 5)?);
    let join =
        |(a, b)| (-4..5).find(|s: &i64| s.rem_euclid(2) == a && s.rem_euclid(5) == b).map(Fq::from_i64);
    a.into_iter().zip(b).map(join).collect()
}

/// Signers 1 to 3 are honest and helpers 4 and 5 cheat, so the signers are the f + 1 honest holders. The deal is steered
/// at signer 2.
#[test]
fn signers_differ() {
    let w = &World::new(&[1, 2, 3], [3, 4]);
    let (s1, found) = (true_s1(&Vec::from_iter(&w.shares)), Mutex::new([0; 2]));
    let key: Phase = &|odd, s, made, n| fitted(w, &|_| Fp::ZERO, odd, s, made, n);
    let long: Phase = &|_, s, _, n| six(w, s, n, MESSAGE);
    let relay: Phase = &|odd, s, made, n| {
        let seen = four(w, s, n, MESSAGE, &|_, _, _| {})?;
        let hit = from_matrix(w, made, n, &seen).is_some_and(|x| x == s1[..256]);
        found.lock().unwrap()[odd.iter().filter(|x| x.1.matrix).count()] += usize::from(hit);
        Some(seen)
    };
    let (v, false_w): (Phase, Phase) =
        (&|odd, s, made, n| misread_v(w, odd, s, made, n), &|odd, s, made, n| misread_w(w, odd, s, made, n));
    let window = Build { window: 1 << 40, ..CRATE };
    let plays: [Play; 15] = [
        ("equal builds, four rounds", &[], relay, [0, 3, 0, 5, 5, 0]),
        ("key less mask at signer 2", &[(1, KEY)], key, [0, 3, 0, 0, 5, 0]),
        ("the same at signer 1, not steered", &[(0, KEY)], key, [0, 3, 0, 0, 5, 0]),
        ("signer 3 misreads v", &[(2, Build { v: 1, ..CRATE })], v, [0, 3, 0, 0, 5, 0]),
        ("the same lie on equal builds", &[(2, CRATE)], v, [0, 3, 0, 0, 5, 0]),
        ("signer 3 misreads w", &[(2, Build { w: 1, ..CRATE })], false_w, [0, 3, 0, 0, 5, 0]),
        ("the same lie on equal builds", &[(2, CRATE)], false_w, [0, 3, 0, 0, 5, 0]),
        (
            "another challenge at signer 2",
            &[(1, Build { other: Some(0), ..CRATE })],
            relay,
            [0, 3, 0, 0, 5, 0],
        ),
        (
            "signer 3 slips in v times the MAC key",
            &[(2, Build { inside: 1, ..CRATE })],
            v,
            [3, 3, 3, 4, 5, 0],
        ),
        ("another scale at signer 2", &[(1, Build { scale: 1, ..CRATE })], relay, [1, 3, 1, 2, 5, 0]),
        (
            "signer 2 slips in the image of its mask",
            &[(1, Build { matrix: true, ..CRATE })],
            relay,
            [0, 3, 0, 5, 5, 5],
        ),
        ("another window at signer 2 alone", &[1, 5].map(|i| (i, window)), relay, [0, 3, 0, 0, 5, 0]),
        ("another window at all signers", &[0, 1, 2, 5].map(|i| (i, window)), relay, [3, 3, 3, 5, 5, 0]),
        ("equal builds, six rounds", &[], long, [0, 3, 0, 5, 5, 0]),
        ("key less mask at signer 2, six rounds", &[(1, KEY)], long, [3, 3, 3, 4, 5, 0]),
    ];
    count(w, batches(w, Some(1)), &plays);
    let line =
        |[a, b]: [usize; 2]| format!("first element of s1 found: {b} times after that slip, {a} without it");
    report(&line(*found.lock().unwrap()), &line([0, 5]));
}

/// Signers 1 and 4 cheat, signer 5 is honest, and so are helpers 2 and 3. Signer 5 then has the same weight among the
/// signers as among the honest holders, which holds in 2 of the 30 placements of a lone honest signer. The deal is
/// steered at it. Beside one differing helper the move of v stays in the report. It is -60 times an integer, which the
/// judge tells in two plays.
#[test]
fn helpers_differ() {
    let w = &World::new(&[1, 4, 5], [0, 3]);
    let (window, integers) = (Build { window: 1 << 40, ..CRATE }, Mutex::new(Vec::new()));
    let told = |by: i64, odd: Builds, s: &mut Scene, made: &Made, n| {
        let seen = fitted(w, &|pick| Truth(w, made, n).moved(pick) + Fp::from_i64(60 * by), odd, s, made, n)?;
        integers.lock().unwrap().extend((by == 0).then(|| centred(Truth(w, made, n).moved(&seen.pick))));
        Some(seen)
    };
    let key: Phase = &|odd, s, made, n| fitted(w, &|_| Fp::ZERO, odd, s, made, n);
    let relay: Phase = &|_, s, _, n| four(w, s, n, MESSAGE, &|_, _, _| {});
    let plays: [Play; 8] = [
        ("key less mask at signer 5", &[(4, KEY)], key, [0, 1, 0, 0, 7, 0]),
        ("at both helpers", &[(1, KEY), (2, KEY)], key, [0, 1, 0, 0, 7, 0]),
        ("at helper 2 alone, guess 0", &[(1, KEY)], key, [0, 1, 0, 0, 7, 0]),
        (
            "at helper 2 alone, told the integer",
            &[(1, KEY)],
            &|odd, s, m, n| told(0, odd, s, m, n),
            [0, 1, 0, 0, 7, 0],
        ),
        (
            "at helper 2 alone, told one less",
            &[(1, KEY)],
            &|odd, s, m, n| told(1, odd, s, m, n),
            [0, 1, 0, 0, 7, 0],
        ),
        (
            "at helper 2 alone, six rounds",
            &[(1, KEY)],
            &|_, s, _, n| six(w, s, n, MESSAGE),
            [1, 1, 1, 3, 7, 0],
        ),
        ("another window at the cheaters alone", &[0, 3, 5].map(|i| (i, window)), relay, [0, 1, 0, 0, 7, 0]),
        ("another window at signer 5 too", &[0, 3, 4, 5].map(|i| (i, window)), relay, [1, 1, 1, 7, 7, 0]),
    ];
    count(w, batches(w, Some(4)), &plays);
    let integers = integers.into_inner().unwrap();
    assert!(integers.iter().all(|x| x % 60 == 0));
    let spread = integers.iter().map(|x| (x / 60).pow(2)).sum::<i64>() as f64 / integers.len() as f64;
    let line = |variance: f64| {
        let bits = (std::f64::consts::TAU * variance).log2() / 2.0;
        format!("deviation {:.1} million, so the best guess hits with 2^-{bits:.1}", variance.sqrt() / 1e6)
    };
    report(
        &format!("the integer as measured: {}", line(spread)),
        &format!("the integer as measured: {}", line(3.6e6 * 3.6e6)),
    );
    let ([low, high], cell) = (PARAMS.window, 1 << CELL_LOG);
    let due = format!("a uniform move of v opens {:.2}", (high - low - cell + 1) as f64 / P as f64);
    report(&due, &due);
    let due = format!("the integer as 49 coordinates of the nonce: {}", line(49.0 * 472_433_829_120.0));
    report(&due, &due);
}

/// One wrong point in the key's entry gives all holders one false value of the key less mask, so their contexts agree.
/// An error of 1 moves v by far less than a cell, so it seldom changes the bit. No rule stops it.
#[test]
fn a_slip_in_the_entry_of_the_key() {
    let mut w = World::new(&[1, 2, 3], [3, 4]);
    for (name, slip, due) in [
        ("signer 2 slips by 1 in the key's entry", 1, [0, 4, 0, 4, 4, 0]),
        ("by 2^40", 1 << 40, [3, 4, 3, 1, 4, 0]),
    ] {
        w.slip = Fp::from_i64(slip);
        let relay: Phase = &|_, s, _, n| four(&w, s, n, MESSAGE, &|_, _, _| {});
        count(&w, batches(&w, None).take(4), &[(name, &[], relay, due)]);
    }
}

/// X^k times each ring element, for k below 512.
fn turned(k: usize, x: &[Fq]) -> Vec<Fq> {
    Challenge::of(&std::array::from_fn(|i| i64::from(i == k % 256) * if k < 256 { 1 } else { -1 })).times(x)
}

/// s1 from the last sum of an attempt in which the signer at place j added some X^k to c in its last product. The sum is
/// z plus X^k times the weighted point of s1 at j. Under A this leaves a multiple of X^k s2 beside the short second part
/// of the response, and each k is tried.
fn from_slip(w: &World, j: usize, made: &Made, n: u8, seen: &Seen) -> Option<Vec<Fq>> {
    let (key, weight, left) = (&w.on.key, w.weight::<Fq>(&w.places(), j), second_part(w, made, n, seen));
    let factor = weight * w.split::<Fq>(j)[0];
    let point = key.matrix().times(&w.known(j, w.corrupt.map(|c| &w.shares[c].mod_q[..1_280])));
    let more = Vec::from_iter(point.iter().zip(key.t()).map(|(&x, &t)| weight * x + factor * t));
    let short = |x: Fq| (-4..5).map(Fq::from_i64).find(|&s| centred(x + factor * s).abs() < 1 << 18);
    let s2 = |k| Option::<Vec<_>>::from_iter(left.iter().zip(turned(k, &more)).map(|(&x, y)| short(x - y)));
    let mut image = key.t().to_vec();
    plus(&mut image, -1, &(0..512).find_map(|k| Some(turned((512 - k) % 512, &s2(k)?)))?);
    ntt(&mut image);
    let mut s1 = vec![Fq::ZERO; 1_280];
    for slot in 0..256 {
        let row = |c: usize| (0..5).map(|e| key.matrix().entry(c, e)).chain([image[c]]).collect();
        let mut system = System::new(5);
        system.add((slot..LEN_K).step_by(256).map(row).collect());
        system.solve_from(0)?.into_iter().enumerate().for_each(|(e, x)| s1[256 * e + slot] = x);
    }
    inverse_ntt(&mut s1);
    Some(s1)
}

/// Signer 3 slips in the last product of four rounds, at a place and sign that the adversary does not know. Helpers 4
/// and 5 lend their stored shares, and nobody lies.
#[test]
fn a_slip_in_the_last_product() {
    let w = &World::new(&[1, 2, 3], [3, 4]);
    let mut made = batches(w, None).next().unwrap();
    for (slips, due) in [(false, 0), (true, 4)] {
        let (mut scene, mut counts) = (deposit(w, &mut made, &[]), [0; 4]);
        for n in made.desk.left() {
            let slip = slips.then_some(((37 * n as usize + 11) % 256, 1 - 2 * (n as i64 % 2)));
            odd::install(&[(2, Build { slip, ..CRATE })]);
            let Some(seen) = four(w, &mut scene, n, MESSAGE, &|_, _, _| {}) else { continue };
            let accepted = usize::from(!Truth(w, &made, n).judge(&seen)[0]);
            counts[accepted] += 1;
            counts[2 + accepted] +=
                usize::from(from_slip(w, 2, &made, n, &seen).is_some_and(|s1| forges(&w.on, &s1)));
        }
        let [no, yes, a, b] = counts;
        let name = if slips { "signer 3 slips in the last product" } else { "no slip" };
        let line = format!("{name}: forgeries from {a} of {no} rejected, {b} of {yes} accepted");
        report(&line, &format!("{name}: forgeries from 0 of 4 rejected, {due} of 4 accepted"));
    }
}

/// At 4 of 5 with cheaters 2 and 5, the points of signers 1, 3 and 4 weigh 1, 1 and -1 in a sum. A request names three
/// attempts. Each build ends one of them, and that of signer 4 takes another challenge for the first. It gives whether
/// the first sum of round 2 less the second is v on one challenge less v on the other.
fn groups(w: &World, made: &mut Made, ends: [usize; 3], m: &[u8]) -> bool {
    let (mut s, numbers) = (deposit(w, made, &[]), made.desk.left()[..3].to_vec());
    let build = |k: usize| Build { ends: Some(ends[k]), other: (k == 2).then_some(0), ..CRATE };
    odd::install(&[0, 1, 2].map(|k| (w.honest[k], build(k))));
    let (mut desk, mut all, sent) = begin(w, &mut s, &numbers, m);
    let true_w = sums(w, &s, &desk, &all, &sent);
    let (sent, mut rows) = (answer(&mut s, &mut desk, &mut all, &true_w), [Fp::ZERO; 2]);
    for (k, (party, message)) in all.iter().zip(&sent).take(3).enumerate() {
        let (j, left) = (party.ch.me, (0..3).filter(|&i| i != ends[k]).map(|i| numbers[i]));
        plus(&mut rows, 1, &cut(2, message).0);
        made.held[4].ch.mask(PAD, &party.context(), &[j, 4], &mut rows);
        for (row, (n, pick)) in rows.iter_mut().zip(left.zip(party.picked())) {
            let own = w.corrupt.map(|c| [statistic(&made.held[c], &pick, at(&made.held[c], n))]);
            *row = *row - w.weight::<Fp>(&w.places(), j) * w.known(j, [&own[0], &own[1]])[0];
        }
    }
    let (judge, one, other) = (Truth(w, made, numbers[0]), &desk.picked()[0], &all[2].picked()[0]);
    assert!(one.c != other.c);
    rows[0] - rows[1] == judge.v(one) - judge.v(other)
}

#[test]
fn three_groups() {
    let w = &World::new(&[1, 3, 4, 5], [1, 4]);
    let mut made = batches(w, None).next().unwrap();
    for (name, ends) in [("two groups", [2, 2, 1]), ("three groups", [2, 0, 1])] {
        let hits = (0..8).filter(|&m| groups(w, &mut made, ends, &[0, 0, m])).count();
        let line = format!("{name}: the mask cancels in {hits} of 8 phases");
        report(&line, &format!("{name}: the mask cancels in 0 of 8 phases"));
    }
}
