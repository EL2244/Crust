//! The chance that the hints and polynomial 0 of a steered attempt fit, for given widths, under the file of the
//! vectors. The box on the other polynomials is left out. At most 8 for centrings and 12 for moves take effect.
//! cargo run --release -p glaze-joined --example pass -- ROW [dev2=N dev0=N dev1=N centrings=N moves=N attempts=N threads=N]
//!
//! Each attempt takes uniform cells and a uniform t0. With normal noise of the row's deviations, it computes the chance
//! of at most omega hints and the chance that polynomial 0 of the response fits its box. The line gives the mean of the
//! first, its means over the four quarters of the attempts in the order of their scores, and the mean of the product.
use glaze::centred::File;
use glaze::draw::Draw;
use glaze::fips;
use glaze::fips::Public;
use glaze::params::Q;
use glaze_joined::rows;
use glaze_joined::rows::Row;
use glaze_joined::steer;

const REDUCED: &[u8] = include_bytes!("../../../../specs/reference/glaze-centred-reduced.bin");

fn word(name: &str, or: i64) -> i64 {
    let find = |a: String| a.strip_prefix(name)?.strip_prefix('=')?.parse().ok();
    std::env::args().find_map(find).unwrap_or(or)
}

/// The upper tail of the normal distribution at multiples of 1/256 from -10, by sums of its density.
fn tails() -> Vec<f64> {
    let density = |x: f64| (-x * x / 2.0).exp() / (2.0 * core::f64::consts::PI).sqrt();
    let mut out = vec![0.0; 5121];
    for i in (0..5120).rev() {
        let x = i as f64 / 256.0 - 10.0;
        out[i] =
            out[i + 1] + (density(x) + 4.0 * density(x + 1.0 / 512.0) + density(x + 1.0 / 256.0)) / 1536.0;
    }
    out
}

/// The chance that a normal value of this centre and deviation lies beyond the bound in size.
fn beyond(tails: &[f64], centre: f64, bound: f64, dev: f64) -> f64 {
    let tail = |x: f64| {
        let p = ((x + 10.0) * 256.0).clamp(0.0, 5119.0);
        tails[p as usize] + (tails[p as usize + 1] - tails[p as usize]) * p.fract()
    };
    tail((bound - centre) / dev) + tail((bound + centre) / dev)
}

/// The score of each attempt, its chance to pass the hints and its chance to pass the box.
fn attempts(row: &Row, thread: u8, count: usize) -> Vec<(u64, f64, f64)> {
    let (core, tails, mut out) = (row.core, tails(), Vec::new());
    let (k, l, mut d) =
        (core.format.k(), core.format.l(), Draw::new("glaze-joined/test", &[b"pass", &[thread]]));
    while out.len() < count {
        let t0: Vec<_> = (0..k).map(|_| [0; 256].map(|_: i64| d.below(8192) as i64 - 4095)).collect();
        let p = Public::from_parts(core.format, [1; 32], &vec![[0; 256]; k], &t0);
        let table = steer::Table::new(&p, row, File::read(REDUCED).expect("a file"));
        for _ in 0..16.min(count - out.len()) {
            let x: Vec<_> = (0..k).map(|_| [0; 256].map(|_: u16| d.below(2048) as u16)).collect();
            let Some(mut pick) = steer::steer(&table, &[thread; 64], &x) else {
                out.push((u64::MAX, 0.0, 0.0));
                continue;
            };
            let bound = (fips::GAMMA1 - core.format.beta()) as f64 - 0.5;
            let inside = |u: &i64| 1.0 - beyond(&tails, *u as f64, bound, core.dev1 as f64);
            let fits = pick.offset[0].iter().map(inside).product();
            pick.offset.resize(l + k, [0; 256]);
            let (moved, mut ones) = (p.image(&pick.offset), vec![0.0; core.format.omega() + 1]);
            ones[0] = 1.0;
            for r in 0..k {
                let ct0 = glaze::ring::mul_sparse(&pick.c, &t0[r]);
                for i in 0..256 {
                    let v = 4092 * x[r][i] as i64 + 2046 * core.signers as i64 + moved[r][i] as i64 + ct0[i];
                    let low = (v - 2 * fips::GAMMA2 * pick.w1[r][i] as i64 + Q / 2).rem_euclid(Q) - Q / 2;
                    let dev = if r == 0 { core.dev0 } else { core.dev2 } as f64;
                    let q = beyond(&tails, low as f64, fips::GAMMA2 as f64, dev);
                    for n in (1..ones.len()).rev() {
                        ones[n] = ones[n] * (1.0 - q) + ones[n - 1] * q;
                    }
                    ones[0] *= 1.0 - q;
                }
            }
            out.push((pick.score, ones.iter().sum(), fits));
        }
    }
    out
}

fn main() {
    let number = std::env::args().nth(1).and_then(|a| a.parse().ok()).unwrap_or(203);
    let mut row = rows::row(number).expect("a row");
    let c = row.core;
    (row.core.dev1, row.core.dev2, row.core.dev0) =
        (word("dev1", c.dev1), word("dev2", c.dev2), word("dev0", c.dev0));
    (row.centrings, row.moves) = (word("centrings", 5) as u32, word("moves", 10) as u32);
    let (count, threads) = (word("attempts", 256) as usize, word("threads", 4) as usize);
    let mut all: Vec<_> = std::thread::scope(|s| {
        let handles: Vec<_> =
            (0..threads).map(|t| s.spawn(move || attempts(&row, t as u8, count / threads))).collect();
        handles.into_iter().flat_map(|h| h.join().expect("a thread")).collect()
    });
    all.sort_by_key(|a| a.0);
    let mean = |a: &[(u64, f64, f64)]| a.iter().map(|x| x.1).sum::<f64>() / a.len() as f64;
    let quarters: Vec<_> = all.chunks(all.len().div_ceil(4)).map(|q| format!("{:.4}", mean(q))).collect();
    let both = all.iter().map(|x| x.1 * x.2).sum::<f64>() / all.len() as f64;
    let (c, name) = (row.core, row.core.format.name());
    print!(
        "{name}, deviations {}; {}; {}, 2^{} centrings, {} moves: ",
        c.dev1, c.dev2, c.dev0, row.centrings, row.moves
    );
    println!("hints {:.4} ({}), with the box {both:.4}", mean(&all), quarters.join(" "));
}
