//! The time of the parts of an attempt and of a call on one core: the least and the median of 41 runs, in ms.
//! Run: cargo run --release -p pingo --example parts
#[allow(dead_code)]
#[path = "../tests/common/keys.rs"]
mod keys;

use glaze::draw::Draw;
use pingo::{latent, nonce, params, round, score, shape, steer};
use std::hint::black_box;
use std::time::Instant;

fn time<T>(name: &str, mut call: impl FnMut(usize) -> T) {
    // The variable ONLY names one part, which then runs 50 times as often, for a profiler.
    let only = std::env::var("ONLY").ok();
    if only.as_ref().is_some_and(|x| x != name) {
        return;
    }
    let runs = if only.is_some() { 2050 } else { 41 };
    let mut all: Vec<f64> = (0..runs)
        .map(|i| {
            let start = Instant::now();
            black_box(call(i % 41));
            start.elapsed().as_secs_f64() * 1e3
        })
        .collect();
    all.sort_by(f64::total_cmp);
    println!("{name:24} {:8.3} {:8.3}", all[0], all[runs / 2]);
}

fn main() {
    let mut r = Draw::new("pingo/parts", &[]);
    let row = glaze::params::row(8, 8).unwrap();
    let derived = glaze::params::derive(&row);
    let mut small =
        |j| [0; 256].map(|_: i64| if j < 5 { r.below(23) as i64 - 11 } else { r.below(5) as i64 - 2 });
    let rest: Vec<[i64; 256]> = (0..11).map(&mut small).collect();
    let public = glaze::fips::Public::of_key(glaze::params::Format::MlDsa65, [1; 32], &rest);
    let tested = glaze::key::test(&row, &derived, glaze::key::Rest { x: rest, scale: 1 }).expect("a rest");
    let samplers = glaze::nonce::Samplers::new(&derived);
    let steering = glaze::steer::Table::new(&public, row.dev2, derived.cell);
    let twist = latent::twist(&[1; 64], 0, 0, 0);
    let fixed = latent::fix(&mut r);
    let drawn = latent::draw(&mut r, &fixed, &twist);
    time("Glaze: expand", |i| glaze::rotation::Rotation::expand(&[1; 64], i, 0));
    let old = glaze::rotation::Rotation::expand(&[1; 64], 0, 0);
    time("Glaze: rounded", |_| old.rounded());
    time("twist", |i| latent::twist(&[1; 64], 0, i, 0));
    time("matrix", |_| twist.matrix());
    time("fix", |_| latent::fix(&mut r));
    time("draw", |_| latent::draw(&mut r, &fixed, &twist));
    time("Glaze: nonce", |_| glaze::nonce::build(&mut r, &samplers, &public, &tested, &drawn.g[..256]));
    let n0: Vec<[i64; 256]> =
        (0..11).map(|j| [0; 256].map(|_: i64| r.below(40_000) as i64 - 20_000 + j)).collect();
    time("Glaze: centres", |_| glaze::nonce::centres(&tested, &drawn.g[..256], &n0));
    time("Glaze: 2,816 roundings", |i| {
        (0..2816).map(|j| samplers.rounder.round(&mut r, (i as i128 + j) << 55)).sum::<i64>()
    });
    let cells: Vec<Vec<[u16; 256]>> =
        (0..41).map(|_| (0..6).map(|_| [0; 256].map(|_: u16| r.below(1024) as u16 | 1)).collect()).collect();
    time("Glaze: steer", |i| glaze::steer::steer(&steering, &[2; 64], &cells[i], 8));
    let table = steer::Table::new(&public, row.dev2);
    time("steer", |i| steer::steer(&table, &[2; 64], &cells[i], 8));
    let (rounder, centres, mut out) =
        (round::Rounder::new(), vec![[5i128 << 61; 256]; 11], vec![[0; 256]; 11]);
    time("2,816 roundings", |i| rounder.all(&[i as u8; 64], &centres, &mut out));
    let ours = params::row(7, 10, 4).unwrap();
    let (group, held) =
        (0..8).find_map(|s| keys::deal(&ours, &[0, 1, 2, 3, 4, 5, 6], &[s; 64]).ok()).expect("a key");
    let turn = held[0].turns[0].as_ref().expect("active");
    time("nonce", |_| nonce::build(&mut r, &group, turn, &drawn.g[..256]));
    time("centres", |_| nonce::centres(&turn.shape, &shape::variances(&ours), &drawn.g[..256], &n0));
    let d = group.d;
    let mut kappa = [0i64; 256];
    kappa[0] = d.b / 9;
    let c = glaze::fips::challenge(glaze::params::Format::MlDsa65, &[1; 64], &[[0; 256]; 6]).1;
    time("score", |_| score::rounded(&mut r, &d, &kappa, &c, &drawn));
}
