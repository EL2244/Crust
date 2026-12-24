//! On dealt keys and coins, attempts pass the joint test and called attempts fit the format at the rates of the row.
#[allow(dead_code)]
mod common;
use common::rig::{World, ramp, teams, triangle, world};
use common::{Source, keys};
use glaze::draw::Draw;
use glaze_helped::rows::ROWS;
use glaze_helped::{Layout, nonce};
use pingo::{coin, latent, score, shape};
use rayon::prelude::*;

/// The attempts whose sum lies in the window, of 320, against the model, in deviations; then calls and signatures.
fn rates(w: &'static World, calls: usize) -> (f64, usize, usize) {
    let mut run = w.ready(Layout { blocks: 40, attempts: 8 }, Source::Dealer, &|_, _| {});
    let (mut passed, mut called, mut signed) = (0, 0, 0);
    for b in 0..40 {
        let (mut s, request) = run.before_score(b);
        let sent = run.scores(b, &request).unwrap();
        passed += run.coordinator.passing(&s, &sent).unwrap();
        if called < calls
            && let Some((_, request)) = run.coordinator.scored(&mut s, &sent).unwrap()
        {
            let proofs = run.proofs(b, &request).unwrap();
            let each = run.coordinator.proved(&mut s, &proofs).unwrap();
            let replies = run.answers(&each).unwrap();
            let end = run.end(b, s, &replies);
            assert!(end.all());
            (called, signed) = (called + 1, signed + end.signature.is_some() as usize);
        }
    }
    let p = (-run.group.d.row.level as f64 / 100.0).exp() * (1.0 - (-6f64).exp());
    let off = (passed as f64 - 320.0 * p) / (320.0 * p * (1.0 - p)).sqrt();
    eprintln!("{passed} of 320 pass, {off:.2} deviations from the row; {signed} of {called} calls sign");
    (off, called, signed)
}

/// The rows print 0.972, 0.958 and 0.970 for the format, so five misses in 30 calls are rare, and so are three in 12.
fn agree(w: &'static World, calls: usize) {
    let (off, called, signed) = rates(w, calls);
    assert!(off.abs() < 3.5 && called == calls && called - signed < 2 + calls / 10);
}

#[test]
fn on_a_ramp() {
    agree(ramp(), 30);
}

#[test]
fn on_stock_pieces() {
    agree(triangle(), 30);
}

#[test]
fn on_teams() {
    agree(teams(), 12);
}

/// Each row up to 13 holders signs on a dealt key, with approvers that are not the first holders.
#[test]
fn each_small_row_signs() {
    for row in ROWS.iter().filter(|r| r.base.n <= 13) {
        let (plan, n) = (keys::plan(row), row.base.n);
        let ((set, active), v) = (keys::sets(&plan, 1), (n - row.base.f - 1..n).collect::<Vec<_>>());
        let w: &'static World = Box::leak(Box::new(world(&plan, &set, &active, &v, "rows")));
        let mut run = w.ready(Layout { blocks: 4, attempts: 1 }, Source::Middle(0), &|_, _| {});
        assert!((0..4).any(|b| run.whole(b).signs()), "{row:?}");
    }
}

/// How far the sum of nonces and shifts leans along the shift, in deviations, on stock pieces at the scale 2: over all
/// attempts, and over those that pass the test. The challenge and the rotation stay fixed.
#[test]
fn the_test_removes_the_lean() {
    let (g, format) = (triangle().keys[0].group(), glaze::params::Format::MlDsa65);
    let turns: Vec<_> = (0..3).map(|p| triangle().keys[p].turns()[0].as_ref().unwrap()).collect();
    let hashed = |i| glaze::fips::challenge(format, &[i; 64], &[[0; 256]; 6]).1;
    let c = (0..=255).map(hashed).find(|c| glaze::steer::admissible(format, c)).unwrap();
    let (twist, samplers) = (latent::twist(&[3; 64], 0, 0, 0), nonce::Samplers::new(&g.d.row));
    let variance = |j: usize| shape::variances(&g.d.row)[(j >= 5) as usize] as f64 + 256.0;
    let mut shift = vec![0f64; 11 * 256];
    for (t, j) in turns.iter().flat_map(|t| (0..11).map(move |j| (t, j))) {
        let x = glaze::ring::mul_sparse(&c, &t.shape.rest[j]);
        (0..256).for_each(|i| shift[256 * j + i] += x[i] as f64 / t.shape.scale as f64);
    }
    let weigh: Vec<f64> = (0..shift.len()).map(|x| shift[x] / variance(x / 256)).collect();
    let energy: f64 = weigh.iter().zip(&shift).map(|(w, s)| w * s).sum();
    // Each attempt meets 128 coins, and counts by the share of them with which it passes.
    let one = |n: u32| {
        let mut r = Draw::new("pingo/test", &[b"lean", &n.to_le_bytes()]);
        let (mut along, mut total) = (energy, 0);
        for t in &turns {
            let fixed = latent::fix(&mut r);
            let l = latent::draw(&mut r, &fixed, &twist);
            let y = nonce::build(&mut r, &samplers, &g.public, &t.shape, &l.g[..256]).y.concat();
            along += y.iter().zip(&weigh).map(|(&y, w)| y as f64 * w).sum::<f64>();
            total += score::rounded(&mut r, &g.d, &t.shape.kappa, &c, &l).unwrap();
        }
        let passes =
            |_: &u32| g.d.in_window((total + coin::draw(&mut r, &g.d) as i64).rem_euclid(8192) as u32);
        (along / (3.0 * energy).sqrt(), (0..128).filter(passes).count() as f64)
    };
    let all: Vec<(f64, f64)> = (0..1500).into_par_iter().map(one).collect();
    let sum = |of: &dyn Fn(&(f64, f64)) -> f64| all.iter().map(of).sum::<f64>();
    let (off, on) = (sum(&|x| x.0) / 1500.0, sum(&|x| x.0 * x.1) / sum(&|x| x.1));
    let (error, want) = (sum(&|x| x.1 * x.1).sqrt() / sum(&|x| x.1), (energy / 3.0).sqrt());
    let (rate, model) =
        (sum(&|x| x.1) / 192_000.0, (-g.d.row.level as f64 / 100.0).exp() * (1.0 - (-6f64).exp()));
    eprintln!(
        "lean {off:.3} with no test (model {want:.3}), {on:.3} with it, +- {error:.3}; passes {rate:.4}, model {model:.4}"
    );
    assert!((off - want).abs() < 3.0 * error && on.abs() < 3.0 * error);
    // The two means share their noise, so their difference is known far better.
    assert!((off - on - want).abs() < 0.25 * want && (rate / model - 1.0).abs() < 0.04);
}
