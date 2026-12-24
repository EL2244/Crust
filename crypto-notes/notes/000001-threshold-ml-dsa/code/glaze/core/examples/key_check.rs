//! Two measures of the key check in integers, for lean/ties/Refine/Glaze/Statement/RimeKeys.lean, Fixed point in
//! proofs/glaze.md and the rows of proofs/glaze-variants.md. Each sample has a stream of its own, so the counts do not
//! depend on the threads.
//! 1. The chance p that one piece of the dealer's sampler passes at the scale 1, on the rows 112 to 115. Control:
//!    pieces with a tenth more variance.
//! 2. The share of such pieces that pass at row 112 and at one further numbered row of ML-DSA-65.
//! 3. By what share of B^2 the left side of (K3) on the rounded kappa passes the same on its targets, on the rows of
//!    Table 3. Rests at N > T come from four big deals. The two tests on B are widened, so that no rest drops out.
//!    Control: an eighth of the scale.
//! 4. The same on all numbered rows, where a rest is one draw at the variance that the weights of the deal give it.
//!
//! Run: cargo run --release -p glaze --example key_check [-- PIECES FURTHER]   (100,000 and 2,000 by default)
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use glaze::check::{self, Steps};
use glaze::draw::Draw;
use glaze::key::{KeyCheck, Rest};
use glaze::nonce::Samplers;
use glaze::params::{self, Derived, Format, Row};
use glaze::{dealer, list, ring};
use rime_wider::big;

const RESTS: usize = 50;

/// The results of work on each number below count, in order.
fn spread<T: Send>(count: usize, work: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    let part = &|from| (from..count).step_by(threads).map(|x| (x, work(x))).collect::<Vec<_>>();
    let mut all: Vec<(usize, T)> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..threads).map(|from| s.spawn(move || part(from))).collect();
        handles.into_iter().flat_map(|h| h.join().expect("a thread")).collect()
    });
    all.sort_by_key(|x| x.0);
    all.into_iter().map(|x| x.1).collect()
}

/// The sampler of pieces, at so many tenths of the variances.
fn pieces(row: &Row, tenths: i64) -> Samplers {
    let variances = dealer::piece_variances(row).map(|v| (v.0 * tenths, v.1 * 10));
    Samplers::with_variances(variances, row.format.l(), row.format.k())
}

fn piece(from: &Samplers, part: u8, number: usize) -> Rest {
    let mut d = Draw::new("glaze/key-check", &[&[part], &number.to_le_bytes()]);
    Rest { x: from.draw(&mut d), scale: 1 }
}

fn verdict(d: &Derived, rest: &Rest) -> Option<KeyCheck> {
    check::run(d, rest, &mut Steps { upper: [0; 3], target: [0; 128] }).err()
}

/// The left side of (K3) on the rounded kappa less the same on its targets, in percent of B^2.
fn raise(d: &Derived, rest: &Rest) -> f64 {
    let wide = Derived { b: 2 * d.b, half_b2: 4 * d.half_b2, ..*d };
    let mut steps = Steps { upper: [0; 3], target: [0; 128] };
    let kappa = check::run(&wide, rest, &mut steps).expect("a pass").0;
    let side = |mean: f64, square: f64| {
        d.format.tau() as f64 * mean
            + d.format.spread_hundredths() as f64 / 100.0 * (square - mean * mean).sqrt()
    };
    let mean = kappa.iter().map(|&k| (k * k) as f64).sum();
    let square = ring::mul_ints(&kappa, &kappa).iter().map(|&k| k as f64 * k as f64).sum();
    let power = |p| steps.target.iter().map(|&t| (t as f64 / 2f64.powi(32)).powi(p)).sum::<f64>() / 128.0;
    100.0 * (side(mean, square) - side(power(2), power(4))) / (d.b * d.b) as f64
}

/// The mean, its standard error and the largest value.
fn summary(seen: &[f64]) -> String {
    let (n, most) = (seen.len() as f64, seen.iter().fold(0f64, |m, s| m.max(*s)));
    let mean = seen.iter().sum::<f64>() / n;
    let error = (seen.iter().map(|s| (s - mean).powi(2)).sum::<f64>() / n / (n - 1.0)).sqrt();
    format!("{mean:.3}, {error:.3}, {most:.3}")
}

/// The rests of one deal: pairs of a party and a set, at even steps through the list of all pairs.
fn rests(row: &Row, seed: usize) -> Vec<Rest> {
    if row.n == row.t {
        let from = pieces(row, 10);
        return (0..RESTS).map(|x| piece(&from, row.t as u8, RESTS * seed + x)).collect();
    }
    let sets = (0u64..1 << row.n).filter(|s| s.count_ones() as usize == row.t);
    let members = |s: u64| (0..row.n as u16).filter(move |i| s >> i & 1 == 1).map(move |i| (i + 1, s));
    let all: Vec<(u16, u64)> = sets.flat_map(members).collect();
    let asked: Vec<_> = (0..RESTS).map(|x| all[x * all.len() / RESTS]).collect();
    let dealt = big::deal(&common::spec(row).expect("a budget"), &[seed as u8; 64], &asked).expect("a deal");
    dealt.rests.iter().map(|r| Rest { x: r.3.clone(), scale: r.4 }).collect()
}

/// The sampler of rests on the scale of the row.
fn modelled(row: &Row) -> Samplers {
    let share = common::spec(row).map_or(1.0, |s| {
        let ratio = |x: &(u64, u64)| x.0 as f64 / x.1 as f64;
        let noise: Vec<f64> = s.noise.iter().map(ratio).collect();
        big::weights(s.n, s.t, row.signers as u16, ratio(&s.alpha), &noise, s.recentre.as_ref().map(ratio)).1
    });
    let variances =
        row.widths.map(|w| ((share * ((w * list::scale(row)) as f64).powi(2) / 1e3) as i64, 1000));
    Samplers::with_variances(variances, row.format.l(), row.format.k())
}

fn main() {
    let numbers: Vec<usize> = std::env::args().skip(1).map(|a| a.parse().expect("a number")).collect();
    let (count, further) = (*numbers.first().unwrap_or(&100_000), *numbers.get(1).unwrap_or(&2000));
    println!(
        "1. row | pieces | failed at (K4), (K1), (K3) | p, standard error | control, passes of {further}"
    );
    for number in 112..=115 {
        let row = list::row(number).expect("a row");
        let (d, from, wider) = (params::derive(&row), pieces(&row, 10), pieces(&row, 11));
        let seen = spread(count, |x| verdict(&d, &piece(&from, number, x)));
        let at = |test| seen.iter().filter(|v| **v == Some(test)).count();
        let fail = seen.iter().flatten().count() as f64 / count as f64;
        let control = spread(further, |x| verdict(&d, &piece(&wider, number, x)));
        println!(
            "{number} | {count} | {}, {}, {} | {:.5}, {:.5} | {}",
            at(KeyCheck::Upper),
            at(KeyCheck::Range),
            at(KeyCheck::Pad),
            1.0 - fail,
            (fail * (1.0 - fail) / count as f64).sqrt(),
            control.iter().filter(|v| v.is_none()).count()
        );
    }
    println!("2. further row | T of N, signers | passes of {further} at row 112 and at this row");
    let base = list::row(112).expect("a row");
    let rows: Vec<&Row> = list::ROWS.iter().filter(|r| r.format == Format::MlDsa65).collect();
    let (from, derived) = (pieces(&base, 10), rows.iter().map(|r| params::derive(r)).collect::<Vec<_>>());
    let passes = spread(further, |x| {
        let rest = piece(&from, 0, x);
        let first = verdict(&params::derive(&base), &rest).is_none();
        derived.iter().map(|d| first && verdict(d, &rest).is_none()).collect::<Vec<_>>()
    });
    for (x, r) in rows.iter().enumerate() {
        let both = passes.iter().filter(|p| p[x]).count();
        println!("{} | {} of {}, {} | {both}", r.number, r.t, r.n, r.signers);
    }
    println!("3. T of N | rests | % of B^2: mean, standard error, largest | control, an eighth of the scale");
    for row in &params::ROWS {
        let d = params::derive(row);
        let coarse = Derived { scale: d.scale / 8, b: d.b / 8, ..d };
        let pair = |r: &Rest| (raise(&d, r), raise(&coarse, r));
        let seen = spread(4, |seed| rests(row, seed).iter().map(pair).collect::<Vec<_>>()).concat();
        let (fine, control): (Vec<f64>, Vec<f64>) = seen.into_iter().unzip();
        println!("{} of {} | {} | {} | {}", row.t, row.n, fine.len(), summary(&fine), summary(&control));
    }
    println!("4. row | format, T of N, signers | rests | % of B^2: mean, standard error, largest");
    for r in &list::ROWS {
        let (d, from) = (params::derive(r), modelled(r));
        let rest = |x| {
            let mut rest = piece(&from, r.number, usize::MAX - x);
            rest.scale = list::scale(r);
            rest
        };
        let seen = spread(4 * RESTS, |x| raise(&d, &rest(x)));
        let (name, count) = (r.format.name(), seen.len());
        println!("{} | {name}, {} of {}, {} | {count} | {}", r.number, r.t, r.n, r.signers, summary(&seen));
    }
}
