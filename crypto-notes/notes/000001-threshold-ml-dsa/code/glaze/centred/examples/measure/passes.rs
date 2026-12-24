//! The chance that the hints pass, and that polynomial 0 of the response fits its box with them, computed for each pick
//! from independent normal noise. An attempt takes uniform cells of 11 bits and a uniform message. Each hundred attempts
//! take a new key under the same matrix, and a void attempt counts as a failure.
use crate::{Coins, Tails, centred_rows, kept, number, read, spread};
use glaze::centred::File;
use glaze::fips::{self, GAMMA1, GAMMA2, Public};
use glaze::params::{Format, Q};
use glaze::ring::{self, Int};
use glaze::steer::{self, Pick, Table};

const CELL: i64 = (Q - 1) >> 11;
/// The deviations of the first part run from 100,000 to 140,000.
const FIRST: usize = 17;

/// One point: a key, its file (none for the plain rule) and the widths. A rule has 4,096 times groups offsets.
#[derive(Clone)]
struct Point<'a> {
    format: Format,
    key: u8,
    file: Option<&'a [u8]>,
    groups: usize,
    signers: usize,
    dev2: i64,
    dev0: Vec<i64>,
    seed: u64,
    streams: u64,
    attempts: usize,
}

fn turned(a: &[u32; 256], e: usize) -> Int {
    let at = |i: usize| if i >= e % 256 { a[i - e % 256] as i64 } else { -(a[i + 256 - e % 256] as i64) };
    core::array::from_fn(|i| if e < 256 { at(i) } else { -at(i) })
}

/// A U for an offset of l polynomials.
fn image(public: &Public, u: &[Int]) -> Vec<[u32; 256]> {
    public.image(&[u, &vec![[0; 256]; public.format.k()]].concat())
}

/// The score of step 3 at the offset that a pick kept. Only rules with more than 4,096 offsets read it.
fn score(p: &Point, public: &Public, w: &[[u32; 256]], u: &[Int], e: usize) -> i64 {
    let phase = |x: i64| (((x.rem_euclid(Q) << 16) + Q / 2) / Q) as u16;
    let coarse = |v: u16| (v.wrapping_add(8) >> 4) as u8;
    let wide = (p.dev2 * p.dev2 + p.format.tau() as i64 * (1 << 26) / 12).isqrt();
    let (reach, l) = ((((wide * 24 / 10) << 16) / Q) >> 4, p.format.l());
    let (mut stored, mut second) = (vec![[0; 256]; l], vec![[0; 256]; l]);
    stored[0][0] = 1;
    if let Some(file) = p.file.and_then(File::read) {
        stored[0] = file.v0().map(i64::from);
    }
    second[1] = u[1];
    let (stored, second, all) = (image(public, &stored), image(public, &second), image(public, u));
    let mut sum = 0;
    for r in 0..w.len() {
        let moved = turned(&stored[r], e);
        for i in 0..256 {
            let c1 = match p.file {
                Some(_) => phase(w[r][i] as i64 + all[r][i] as i64 - moved[i]),
                None => phase(w[r][i] as i64).wrapping_add(phase(second[r][i] as i64)),
            };
            let place = coarse(c1.wrapping_add(2048)).wrapping_add(coarse(phase(moved[i]))) as i64;
            sum += (reach - place.min(256 - place)).max(0).pow(2);
        }
    }
    sum
}

/// One table for each group of eight shifts: group j reads X^(8 j) A_1 in place of A_1.
fn tables(p: &Point, public: &mut Public) -> Vec<Table> {
    let kept: Vec<_> = (0..p.format.k()).map(|r| public.a.rows[r][1]).collect();
    let mut out = Vec::new();
    for j in 0..p.groups {
        let mut shift = [0; 256];
        shift[8 * j] = 1;
        mldsa::ring::ntt(&mut shift);
        (0..kept.len()).for_each(|r| public.a.rows[r][1] = mldsa::ring::product(&kept[r], &shift));
        out.push(match p.file.and_then(File::read) {
            Some(file) => Table::centred(public, p.dev2, CELL, file),
            None => Table::new(public, p.dev2, CELL),
        });
    }
    (0..kept.len()).for_each(|r| public.a.rows[r][1] = kept[r]);
    out
}

/// The pick and its offset, for the cells x and their sum w. Among groups it keeps the first of least score.
fn pick(
    p: &Point,
    (tables, public): &(Vec<Table>, Public),
    mu: &[u8; 64],
    x: &[[u16; 256]],
    w: &[[u32; 256]],
) -> Option<(Box<Pick>, Vec<Int>)> {
    let (mut best, mut least) = (None, i64::MAX);
    for (j, table) in tables.iter().enumerate() {
        let pick = steer::steer(table, mu, x, p.signers)?;
        let mut u = steer::offset(p.format, &pick);
        u[1].rotate_right(8 * j);
        let s = if tables.len() == 1 { 0 } else { score(p, public, w, &u, pick.offset.0) };
        if s < least {
            (best, least) = (Some((pick, u)), s);
        }
    }
    best
}

/// Sums over the attempts of one stream: void attempts, mean squares of the offset and of the low parts of row 0, the
/// largest entry of an offset and the hints on the other rows; for each dev0 the pass, its square, the hints on row 0 and
/// the pass with the box at each dev1.
fn stream(p: &Point, at: u64) -> ([f64; 5], Vec<[f64; 3 + FIRST]>) {
    let (k, l, omega, tails) = (p.format.k(), p.format.l(), p.format.omega(), Tails::new());
    let (mut coins, mut all, mut by) =
        (Coins::new(1000 * p.seed + at), [0.0; 5], vec![[0.0; 3 + FIRST]; p.dev0.len()]);
    let mut key = None;
    for attempt in 0..p.attempts / p.streams as usize {
        if attempt % 100 == 0 {
            let mut part =
                |j| [0; 256].map(|_: i64| (coins.normal() * if j < l { 30.0 } else { 6.0 }).round() as i64);
            let s: Vec<Int> = (0..l + k).map(&mut part).collect();
            let mut public = Public::of_key(p.format, [p.key; 32], &s);
            key = Some((tables(p, &mut public), public));
        }
        let key = key.as_ref().expect("a key");
        let public = &key.1;
        let mu = fips::mu(public, &coins.word().to_le_bytes());
        let x: Vec<_> = (0..k).map(|_| [0; 256].map(|_: u16| (coins.word() >> 40) as u16 % 2048)).collect();
        let w = steer::summed(CELL, &x, p.signers);
        let Some((pick, u)) = pick(p, key, &mu, &x, &w) else {
            all[0] += 1.0;
            continue;
        };
        let moved = image(public, &u);
        let low = |r: usize| -> Int {
            let ct0 = ring::mul_sparse(&pick.c, &public.t0[r]);
            let sum =
                |i: usize| w[r][i] as i64 + moved[r][i] as i64 + ct0[i] - 2 * GAMMA2 * pick.w1[r][i] as i64;
            core::array::from_fn(|i| (sum(i) + Q / 2).rem_euclid(Q) - Q / 2)
        };
        let (mut ones, first) = (vec![0.0; omega + 1], low(0));
        ones[0] = 1.0;
        all[4] += (1..k).map(|r| tails.add(&mut ones, &low(r), p.dev2)).sum::<f64>();
        let square = |v: &Int| v.iter().map(|&x| (x * x) as f64).sum::<f64>() / 256.0;
        (all[1], all[2]) = (all[1] + square(&u[0]), all[2] + square(&first));
        all[3] = u[0].iter().fold(all[3], |m, x| m.max(x.abs() as f64));
        let bound = (GAMMA1 - p.format.beta()) as f64 - 0.5;
        let inside = |dev: f64| u[0].iter().map(|&v| 1.0 - tails.beyond(v as f64, bound, dev)).product();
        let boxes: [f64; FIRST] = core::array::from_fn(|j| inside(1e5 + 2500.0 * j as f64));
        for (sums, &dev0) in by.iter_mut().zip(&p.dev0) {
            let mut ones = ones.clone();
            sums[2] += tails.add(&mut ones, &first, dev0);
            let pass: f64 = ones.iter().sum();
            (sums[0], sums[1]) = (sums[0] + pass, sums[1] + pass * pass);
            (0..FIRST).for_each(|j| sums[3 + j] += pass * boxes[j]);
        }
    }
    (all, by)
}

fn print(points: &[Point]) {
    println!(
        "# format, rule, offsets, key, dev2, dev0, hint pass, its error, the pass with the box on polynomial 0 at dev1 ="
    );
    println!(
        "# 100,000 to 140,000 in steps of 2,500 (17 columns); signers, attempts, void ones, hints on row 0 and on the"
    );
    println!(
        "# others, root mean square and largest entry of the offset, root mean square of the low parts of row 0"
    );
    let jobs: Vec<_> = points.iter().flat_map(|p| (0..p.streams).map(move |at| (p, at))).collect();
    let mut done = spread(&jobs, |&(p, at)| stream(p, at)).into_iter();
    for p in points {
        let (mut all, mut by) = done.next().expect("a stream");
        for (a, b) in done.by_ref().take(p.streams as usize - 1) {
            all = core::array::from_fn(|i| if i == 3 { all[i].max(a[i]) } else { all[i] + a[i] });
            by.iter_mut().flatten().zip(b.as_flattened()).for_each(|(x, y)| *x += y);
        }
        let (n, rule) = (p.attempts as f64, if p.file.is_some() { "centred" } else { "plain" });
        for (sums, dev0) in by.iter().zip(&p.dev0) {
            let (pass, square) = (sums[0] / n, sums[1] / n);
            let joint: Vec<_> = sums[3..].iter().map(|x| format!("{:.5}", x / n)).collect();
            print!("{} {rule} {} {} {} {dev0} ", number(p.format), 4096 * p.groups, p.key, p.dev2);
            print!("{pass:.5} {:.5} {} ", ((square - pass * pass) / n).sqrt(), joint.join(" "));
            print!("{} {n} {} {:.2} {:.2} ", p.signers, all[0], sums[2] / n, all[4] / n);
            println!("{:.0} {} {:.0}", (all[1] / n).sqrt(), all[3], (all[2] / n).sqrt());
        }
    }
}

/// Table 5 and the points between: three keys of 1,000 attempts for each centred point, and one matrix with 3,000
/// attempts for each plain one. Then the same rules with 16,384 offsets. The word made=1 takes the crate's files.
pub fn grid(folder: &str) {
    let name = |key: u8| if kept("made", 0) { key.to_string() } else { format!("{key}-crate") };
    let files: Vec<_> = (1..=4).map(|key| read(folder, &name(key))).collect();
    let mut points = Vec::new();
    for (format, from, seed) in [(Format::MlDsa65, 22, 0), (Format::MlDsa87, 19, 1)] {
        let mut add = |key: u8, file: bool, groups, dev2: i64, seed, streams, attempts| {
            let wide = (3..10).map(|x| 10_000 * x).filter(|_| file);
            let dev0 = [1000 * dev2].into_iter().chain(wide).collect();
            let (file, dev2) = (file.then_some(&files[key as usize - 1][..]), 1000 * dev2);
            if kept("dev2", dev2) && kept("keys", key as i64) {
                points.push(Point {
                    format,
                    key,
                    file,
                    groups,
                    signers: 17,
                    dev2,
                    dev0,
                    seed,
                    streams,
                    attempts,
                });
            }
        };
        for (dev2, key) in (from..from + 12).flat_map(|x| (1..=3).map(move |key| (x, key))) {
            add(key, true, 1, dev2, 10 + 10 * seed + key as u64, 4, 1000);
        }
        let (plain, more) = if seed == 0 { (18, 27) } else { (16, 22) };
        (plain..plain + 11).for_each(|dev2| add(4, false, 1, dev2, 31 + 10 * seed, 4, 3000));
        (more..more + 7).for_each(|dev2| add(4, true, 4, dev2, 81 + seed, 3, 900));
        (from..from + 7).for_each(|dev2| add(4, false, 4, dev2, 83 + seed, 3, 1500));
    }
    print(&points);
}

/// Rows 7, 12, 20, 22 to 26 and 28 with 1,000 attempts on each of nine keys, and rows 1, 17 and 18 with 500.
pub fn rows(folder: &str) {
    let (files, mut points): (Vec<_>, _) =
        ((1..=9).map(|key| read(folder, &key.to_string())).collect(), Vec::new());
    for row in centred_rows().filter(|r| [1, 7, 12, 17, 18, 20, 22, 23, 24, 25, 26, 28].contains(&r.number)) {
        for key in (1..=9).filter(|&key| kept("keys", key as i64)) {
            points.push(Point {
                format: row.format,
                key,
                file: Some(&files[key as usize - 1]),
                groups: 1,
                signers: row.signers,
                dev2: row.dev2,
                dev0: vec![row.dev0],
                seed: 70 + key as u64,
                streams: 4,
                attempts: if [1, 17, 18].contains(&row.number) { 500 } else { 1000 },
            });
        }
    }
    print(&points);
}
