//! Counts over many runs on the plain engine. All but the test of the cover's rank take some five hours of processor
//! time in all, so they run by name: cargo test --release -p moulin-unaided --test stats -- --ignored --nocapture. Each
//! test has a control that must fail.
mod common;

use common::lies::{MOD_P, add, response_sum, watch};
use common::view::{Seen, holds_the_key, key_vector, secret, seen};
use common::{Group, LOPSIDED, STANDARD, batch_on, keygen, lucky, sign};
use harness::Meter;
use harness::seed::Seeds;
use moulin_core::dist::{ALPHA, CELL_LOG, CELLS, NOISE_SCALE};
use moulin_core::field::{Fp, P, Q};
use moulin_core::fips::LEN_L;
use moulin_core::params::{FIPS_LARGE, FIPS_SMALL, Params, WIDE_SMALL};
use moulin_unaided::Crs;
use moulin_unaided::Prepare;
use moulin_unaided::engine::Plain;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

const SEEDS: Seeds = Seeds::Fixed("stats");
/// The share of attempts that are not void. The computed rates count all attempts, and the tests see live ones.
const LIVE: f64 = 1.0 - 0.004_02;

fn calm(n: usize) -> Meter {
    Meter::new(n).with_threaded_parties()
}

/// Runs jobs 0 to count - 1 on all cores.
fn spread<T: Send>(count: u64, job: impl Fn(u64) -> T + Sync) -> Vec<T> {
    let next = AtomicU64::new(0);
    let work = || {
        std::iter::repeat_with(|| next.fetch_add(1, Relaxed)).take_while(|&i| i < count).map(&job).collect()
    };
    let cores = std::env::var("METER_THREADS")
        .map_or(std::thread::available_parallelism().unwrap().get(), |n| n.parse().unwrap());
    std::thread::scope(|scope| {
        let start = |_| std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(scope, work).unwrap();
        let threads: Vec<_> = (0..cores).map(start).collect();
        threads.into_iter().flat_map(|thread| -> Vec<T> { thread.join().unwrap() }).collect()
    })
}

/// How many deviations a count of successes lies from its mean.
fn deviations(successes: usize, trials: usize, p: f64) -> f64 {
    (successes as f64 - p * trials as f64) / (p * (1.0 - p) * trials as f64).sqrt()
}

/// The attempts whose opened statistic or verdict was not exact. Tests ask last, so that their own figures show first.
static INEXACT: AtomicU64 = AtomicU64::new(0);

/// All attempts of one batch of 32 on all parties of a group.
fn attempts(mut meter: Meter, crs: &Crs, group: &Group, params: &Params, number: u64) -> Vec<Option<Seen>> {
    let signers: Vec<u8> = (1..=group.shares.len() as u8).collect();
    let ready = batch_on::<Plain>(&mut meter, crs, group, &signers, 32, SEEDS, number).unwrap();
    let (log, s) = (watch(&mut meter, |_, _| {}), secret(group, &signers));
    let mut all = seen(&mut meter, &log, group, params, ready);
    INEXACT.fetch_add(all.iter().flatten().filter(|seen| !seen.exact(params, &s)).count() as u64, Relaxed);
    all.iter_mut().flatten().for_each(|seen| seen.x = Vec::new());
    all
}

/// The deviations of the two parts of a response: the nonce over 2 g, each signer's dither, and for the second part
/// the rounding of each signer's w and of the public part to 14 bits.
fn widths(params: &Params, signers: usize) -> [f64; 2] {
    [0, 1].map(|part| {
        let weights = params.dithers[part].weights();
        let dither = 13.2 * 13.2 * weights.iter().map(|&w| (w as f64 / P as f64).powi(2)).sum::<f64>();
        let rounding = part as f64 * (signers + 1) as f64 * (Q as f64 / 16_384.0).powi(2) / 12.0;
        (ALPHA as f64 / (2.0 * params.scales[part] as f64).powi(2) + signers as f64 * dither + rounding)
            .sqrt()
    })
}

fn normal(x: f64) -> f64 {
    // Abramowitz and Stegun 7.1.26 errs by under 2 x 10^-7.
    let t = 1.0 / (1.0 + 0.327_591_1 * x.abs() / 2f64.sqrt());
    let tail = [1.061_405_429, -1.453_152_027, 1.421_413_741, -0.284_496_736, 0.254_829_592];
    let half = 0.5 * t * tail.iter().fold(0.0, |sum, a| sum * t + a) * (-x * x / 2.0).exp();
    if x < 0.0 { half } else { 1.0 - half }
}

/// The Kolmogorov-Smirnov distance of sorted values from a distribution, times the root of their count. It passes
/// 1.95 with chance 0.001.
fn distance(sorted: &[i64], cdf: impl Fn(f64) -> f64) -> f64 {
    let n = sorted.len() as f64;
    let gaps = sorted.iter().enumerate().map(|(i, &x)| (cdf(x as f64) - (i as f64 + 0.5) / n).abs());
    gaps.fold(0.0, f64::max) * n.sqrt()
}

/// Without the rejection test a response leans toward c s by about 0.04 deviations. The test weighs each response
/// by c s, and sums over enough attempts that such a lean would show at six deviations.
#[test]
#[ignore = "36,000 attempts"]
fn released_responses_do_not_lean_toward_the_key() {
    let weight =
        |s: &[i64]| s.iter().enumerate().map(|(i, x)| x * x * if i < LEN_L { 1 } else { 16 }).sum::<i64>();
    let made = |n| keygen::<Plain>(&mut calm(2), &mut Crs::new(), (2, 2), STANDARD, SEEDS, n).ok();
    let mut groups: Vec<Group> = spread(48, made).into_iter().flatten().collect();
    groups.sort_by_key(|group| weight(&secret(group, &[1, 2])));
    let (sigma, mut lean, mut power) = (widths(&FIPS_SMALL, 2), 0.0, 0.0);
    let (mut all, mut firsts) = (Vec::new(), Vec::new());
    // The shortest and the longest of the keys.
    for group in [&groups[0], &groups[groups.len() - 1]] {
        let (s, mut crs) = (secret(group, &[1, 2]), Crs::new());
        crs.prepare_batch(&group.committee, &group.key, &[1, 2], 32).unwrap();
        let batches = spread(564, |n| attempts(calm(2), &crs, group, &FIPS_SMALL, n));
        let (mut sum, mut norm, mut parts) = (0.0, 0.0, [Vec::new(), Vec::new()]);
        for mut seen in batches.into_iter().flatten().flatten() {
            for (i, (&z, shift)) in seen.response.iter().flatten().zip(seen.shift(&s)).enumerate() {
                let variance = sigma[(i >= LEN_L) as usize].powi(2);
                (sum, norm) = (sum + (z * shift) as f64 / variance, norm + (shift * shift) as f64 / variance);
                parts[(i >= LEN_L) as usize].push(z);
            }
            seen.response.iter_mut().for_each(|response| *response = Vec::new());
            all.push(seen);
        }
        println!("key of weight {}: lean {:+.2} of {:.2}", weight(&s), sum / norm.sqrt(), norm.sqrt());
        assert!((sum / norm.sqrt()).abs() < 3.3);
        (lean, power) = (lean + sum, power + norm);
        for (part, values) in parts.iter_mut().enumerate() {
            values.sort_unstable();
            let [at, wider] =
                [1.0, 1.003].map(|scale| distance(values, |x| normal(x / (scale * sigma[part]))));
            println!(
                "  part {}: distance {at:.2} from the normal distribution, {wider:.2} from a wider one",
                part + 1
            );
            assert!(at < 1.95 && wider > 1.95);
        }
        firsts.push(std::mem::take(&mut parts[0]));
    }
    // Two samples: z under the one key against z under the other.
    let other = |x: f64| firsts[1].partition_point(|&z| (z as f64) < x) as f64 / firsts[1].len() as f64;
    let apart = distance(&firsts[0], other) / (1.0 + firsts[0].len() as f64 / firsts[1].len() as f64).sqrt();
    // The control: the nonces of the accepted attempts, which are the responses less c s, lean by the whole shift.
    let (lean, control) = (lean / power.sqrt(), (lean - power) / power.sqrt());
    println!("both keys: lean {lean:+.2}, control {control:+.2}, distance between the keys {apart:.2}");
    assert!(lean.abs() < 3.0 && control.abs() > 3.0 && apart < 1.95);
    // The rates of the test and of signatures.
    let accepted = all.iter().filter(|seen| seen.response.is_some()).count();
    let signed = all.iter().filter(|seen| seen.signed).count();
    let [test, whole] =
        [deviations(accepted, all.len(), 0.590_862), deviations(signed, all.len(), 0.580 / LIVE)];
    println!(
        "{accepted} of {} attempts passed the test ({test:+.2}), and {signed} signed ({whole:+.2})",
        all.len()
    );
    assert!(test.abs() < 3.3 && whole.abs() < 3.3 && deviations(accepted, all.len(), 0.605).abs() > 3.3);
    // E + r less the start of r's cell is an exponential of scale 6 sigma_x^2, cut at 3 2^42, plus a uniform value
    // below 2^37.
    let full = all.iter().filter(|seen| seen.cell < CELLS - 1);
    let past = |seen: &Seen| (seen.masked_noise - Fp::reduce((seen.cell as u64) << CELL_LOG)).value() as i64;
    let mut noise: Vec<i64> = full.map(past).collect();
    noise.sort_unstable();
    let (cell, range, step) = ((1u64 << CELL_LOG) as f64, 3.0 * 2f64.powi(42), 2f64.powi(31));
    let cdf = |scale: f64, t: f64| {
        let integral = |u: f64| {
            let inside = u.clamp(0.0, range);
            (inside + scale * (-inside / scale).exp_m1()) / -(-range / scale).exp_m1() + (u - range).max(0.0)
        };
        // The four uniform numbers that smooth E move it up by one and a half steps.
        (integral(t - 1.5 * step) - integral(t - 1.5 * step - cell)) / cell
    };
    let [at, wider] = [1.0, 1.04].map(|scale| distance(&noise, |t| cdf(scale * NOISE_SCALE as f64, t)));
    println!("noise: distance {at:.2} from the exponential distribution, {wider:.2} from a wider one");
    assert!(at < 1.95 && wider > 1.95 && INEXACT.load(Relaxed) == 0);
}

/// The share of attempts that sign on T of T parties, and the count of attempts.
fn rate(t: usize, set: u8, params: &Params, batches: u64) -> (usize, usize) {
    let mut crs = Crs::new();
    let group = lucky(|n| keygen::<Plain>(&mut Meter::new(t), &mut crs, (t, t), set, SEEDS, n)).unwrap();
    crs.prepare_batch(&group.committee, &group.key, &(1..=t as u8).collect::<Vec<u8>>(), 32).unwrap();
    let all: Vec<_> = (0..batches).flat_map(|n| attempts(Meter::new(t), &crs, &group, params, n)).collect();
    let (signed, p) =
        (all.iter().flatten().filter(|seen| seen.signed).count(), |n| n as f64 / all.len() as f64);
    let margin = 1.96 * (p(signed) * (1.0 - p(signed)) / all.len() as f64).sqrt();
    println!(
        "{t} signers, set {set}: {signed} of {} attempts signed, {:.3} +- {margin:.3}",
        all.len(),
        p(signed)
    );
    assert_eq!(INEXACT.load(Relaxed), 0);
    (signed, all.len())
}

/// 1.763 attempts a signature at 17 signers under the standard key, and 1.605 under the lopsided key. Each figure is
/// the other's control.
#[test]
#[ignore = "4,800 attempts at 17 signers"]
fn attempts_sign_at_the_computed_rate() {
    for (set, params, due, control) in
        [(STANDARD, FIPS_SMALL, 1.763, 1.605), (LOPSIDED, WIDE_SMALL, 1.605, 1.763)]
    {
        let (signed, attempts) = rate(17, set, &params, 75);
        assert!(deviations(signed, attempts, 1.0 / due / LIVE).abs() < 3.3);
        assert!(deviations(signed, attempts, 1.0 / control / LIVE).abs() > 3.3);
    }
}

/// From 41 signers on, the same key signs under the larger scales, in 1.919 attempts.
#[test]
#[ignore = "1,280 attempts at 41 signers"]
fn forty_one_signers_take_the_large_set() {
    let (signed, attempts) = rate(41, STANDARD, &FIPS_LARGE, 40);
    assert!(
        deviations(signed, attempts, 1.0 / 1.919 / LIVE).abs() < 3.3
            && deviations(signed, attempts, 0.62).abs() > 3.3
    );
}

/// Whether a group holds a key in range whose stored Gram values, over this scale, pass the key test.
fn sound(group: &Group, params: &Params, bound: i64, scale: i64) -> bool {
    let gram: Vec<i64> =
        key_vector(group, &[1, 2])[2_816..2_944].iter().map(|x| x.centred() / scale).collect();
    let ratio = |i: usize| (params.scale(i / 256) / params.scales[0]).pow(2);
    let weight: i64 = secret(group, &[1, 2]).iter().enumerate().map(|(i, x)| ratio(i) * x * x).sum();
    let [first, rest] = params.caps.map(|cap| cap as i64);
    let passes = gram[0] == weight && weight <= first && gram[1..].iter().map(|x| x * x).sum::<i64>() <= rest;
    passes && holds_the_key(group, &[1, 2], bound)
}

/// The share of key generations that pass, and the distribution of the standard key's coefficients.
#[test]
#[ignore = "1,200 key generations"]
fn keys_pass_at_the_computed_rate_and_have_their_distribution() {
    let counts = |set, params: Params, bound, scale| {
        let all = spread(600, |n| keygen::<Plain>(&mut calm(2), &mut Crs::new(), (2, 2), set, SEEDS, n));
        assert!(all.iter().filter_map(|made| made.as_ref().err()).all(|ended| ended.by_chance()));
        assert!(all.iter().flatten().all(|group| sound(group, &params, bound, scale)));
        let mut counts = [0.0; 9];
        let small = all.iter().flatten().flat_map(|group| secret(group, &[1, 2])).filter(|x| x.abs() <= 4);
        small.for_each(|x| counts[(x + 4) as usize] += 1.0);
        let due = counts.iter().sum::<f64>() / 9.0;
        (all.iter().flatten().count(), counts.iter().map(|count| (count - due).powi(2) / due).sum::<f64>())
    };
    let (standard, uniform) = counts(STANDARD, FIPS_SMALL, 4, 1);
    let (lopsided, control) = counts(LOPSIDED, WIDE_SMALL, 15, 16);
    println!(
        "{standard} and {lopsided} of 600 passed; chi-squared {uniform:.1} on 8 degrees, control {control:.0}"
    );
    assert!(deviations(standard, 600, 0.960).abs() < 3.3 && deviations(lopsided, 600, 0.891).abs() < 3.3);
    assert!(deviations(standard, 600, 0.891).abs() > 3.3 && uniform < 26.1 && control > 26.1);
}

/// The rank mod P of vectors of one length.
fn rank(mut rows: Vec<Vec<Fp>>) -> usize {
    let mut rank = 0;
    for column in 0..rows[0].len() {
        let Some(pivot) = (rank..rows.len()).find(|&r| rows[r][column] != Fp::ZERO) else { continue };
        rows.swap(rank, pivot);
        let (done, rest) = rows.split_at_mut(rank + 1);
        let over = done[rank][column].inv();
        for row in rest {
            let factor = row[column] * over;
            row.iter_mut().zip(&done[rank]).for_each(|(x, &y)| *x = *x - factor * y);
        }
        rank += 1;
    }
    rank
}

/// The cover is linear in the error. So a replay of an attempt with an error of 1 on the first coordinate of the
/// check value differs from the honest run by the cover of that error, whose extension vanishes at two rows. The
/// other 427 rows must span each run of places, or some combination of z would stay bare.
#[test]
fn the_cover_spans_every_place() {
    let mut crs = Crs::new();
    let group = lucky(|n| keygen::<Plain>(&mut calm(2), &mut crs, (2, 2), STANDARD, SEEDS, n)).unwrap();
    crs.prepare_batch(&group.committee, &group.key, &[1, 2], 32).unwrap();
    let sums = |number, error| {
        let mut meter = calm(2);
        let mut ready = batch_on::<Plain>(&mut meter, &crs, &group, &[1, 2], 32, SEEDS, number).unwrap();
        let log = watch(&mut meter, move |hop, message| {
            if hop.from_party && hop.party == 0 && hop.step == 2 {
                add(message, 0, MOD_P, 0, error)
            }
        });
        let left = ready.coordinator.left();
        let each = |attempt| {
            sign(&mut meter, &mut ready, &[attempt], b"message").ok().and_then(|_| response_sum(&log))
        };
        left.into_iter().filter_map(each).collect::<Vec<_>>()
    };
    let covers = |number| {
        let pairs = sums(number, 1).into_iter().zip(sums(number, 0));
        pairs
            .map(|(lied, honest)| lied.iter().zip(honest).map(|(&a, b)| a - b).collect())
            .collect::<Vec<Vec<Fp>>>()
    };
    let covers: Vec<Vec<Fp>> = spread(14, covers).into_iter().flatten().collect();
    assert!(covers.len() >= 427);
    for run in [0..427, 427..854, 854..1_280] {
        let rows: Vec<Vec<Fp>> = covers.iter().map(|cover| cover[run.clone()].to_vec()).collect();
        assert_eq!(rank(rows.clone()), run.len());
        // The control: with one place a copy of another, the rank falls by one.
        let copied = rows.into_iter().map(|mut row| {
            row[9] = row[3];
            row
        });
        assert_eq!(rank(copied.collect()), run.len() - 1);
    }
}
