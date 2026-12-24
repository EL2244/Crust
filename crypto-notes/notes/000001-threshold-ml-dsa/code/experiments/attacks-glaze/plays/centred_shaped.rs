//! A maker who knows t0 (proofs/glaze-centred.md, section 6). It replaces v0 in the true file by a vector of the lattice
//! whose first half, 16 A_00 v0 mod q, lies near 16 times a wave on the roots where row 0 of t0 is largest or least.
//! Such a file passes fewer attempts on any t0, and Rate counts this loss. The maker gains only if the pass on this t0
//! lies below the pass on a t0 whose row 0 is shuffled, with new signs. In the control row 0 is one wave on the root of
//! the file. The gap then moves, toward more passes.
//!
//! The pass of an attempt on row 12 is the chance, over normal noise, that the hints and column 0 pass, given the pick.
//! Each t0 is that of a key dealt at 8 of 8. The play runs through tools/variants.py.
use attacks_glaze::centred::{Int, deal, say};
use attacks_glaze::honest::{Listed, REDUCED};
use attacks_glaze::roots::{at_roots, ints_at_roots};
use glaze::centred::{self, File};
use glaze::draw::Draw;
use glaze::fips::{GAMMA1, GAMMA2, Public};
use glaze::params::{self, Q, Row};
use glaze::steer::{self, Pick, Table};
use glaze::{list, ring};
use std::f64::consts::PI;

const V0: usize = 618_304;

fn spread<T: Send>(work: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let work = &work;
    std::thread::scope(|s| {
        let runs: Vec<_> = (0..8).map(|part| s.spawn(move || work(part))).collect();
        runs.into_iter().map(|run| run.join().unwrap()).collect()
    })
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

fn add(y: &mut [f64], c: f64, x: &[f64]) {
    y.iter_mut().zip(x).for_each(|(y, x)| *y += c * x);
}

/// 16 A_00 v mod q.
fn first_half(public: &Public, v: &Int) -> Int {
    let mut y = vec![[0; 256]; 11];
    y[0] = v.map(|x| 16 * x);
    public.image(&y)[0].map(|x| x as i64)
}

/// The basis behind the file, with its factor: row j is the sum of l[j][i] times unit vector i.
struct Basis {
    rows: Vec<Vec<f64>>,
    unit: Vec<Vec<f64>>,
    l: Vec<Vec<f64>>,
}

/// The file gives each row modulo q and 2^24, and Mu tells near which point it lies.
fn basis(public: &Public) -> Basis {
    let signed = |b: &[u8]| (u32::from_le_bytes([0, b[0], b[1], b[2]]) as i32 >> 8) as f64;
    let mu = |j: usize, i: usize| {
        let at = 65_536 + 2 * ((0..j).map(|t| 511 - t).sum::<usize>() + i - j - 1);
        i16::from_le_bytes([REDUCED[at], REDUCED[at + 1]]) as f64
    };
    let lift = |x: f64, m: f64, near: f64| x + m * ((near - x) / m).round();
    let mut b = Basis { rows: vec![], unit: vec![], l: vec![] };
    for i in 0..512 {
        let mut near = vec![0.0; 512];
        (0..i.min(192)).for_each(|j| add(&mut near, mu(j, i) / 512.0 * b.l[j][j], &b.unit[j]));
        let y = |p: usize| {
            lift(signed(&REDUCED[225_088 + 768 * i + 3 * p..]), 16_777_216.0, near[256 + p] / 14.0)
        };
        let y: Int = std::array::from_fn(|p| y(p) as i64);
        let u = first_half(public, &y);
        let entry = |p| if p < 256 { lift(u[p] as f64, Q as f64, near[p]) } else { 14.0 * y[p - 256] as f64 };
        let mut row: Vec<f64> = (0..512).map(entry).collect();
        row[i] += if i < 12 { Q as f64 } else { 0.0 };
        let (mut rest, mut l) = (row.clone(), vec![0.0; i + 1]);
        for j in (0..i).chain(0..i) {
            let c = dot(&rest, &b.unit[j]);
            add(&mut rest, -c, &b.unit[j]);
            l[j] += c;
        }
        l[i] = dot(&rest, &rest).sqrt();
        assert!((0..i.min(192)).all(|j| (512.0 * l[j] / b.l[j][j]).round() == mu(j, i)));
        b.unit.push(rest.iter().map(|x| x / l[i]).collect());
        b.rows.push(row);
        b.l.push(l);
    }
    b
}

/// The chance that a standard normal value exceeds x, within 10^-7 (Abramowitz and Stegun, 26.2.17).
fn tail(x: f64) -> f64 {
    let t = 1.0 / (1.0 + 0.231_641_9 * x.abs());
    let sum = [1.330_274_429, -1.821_255_978, 1.781_477_937, -0.356_563_782, 0.319_381_53];
    let p = (-x * x / 2.0).exp() / (2.0 * PI).sqrt() * sum.iter().fold(0.0, |s, c| (s + c) * t);
    if x >= 0.0 { p } else { 1.0 - p }
}

fn outside(x: f64, edge: f64, deviation: f64) -> f64 {
    tail((edge - x) / deviation) + tail((edge + x) / deviation)
}

/// A lattice vector near the target, as v: nearest plane, then the search of step 5 of Make on what is left.
fn near(b: &Basis, target: &[f64]) -> Int {
    let (mut left, mut r): (Vec<f64>, Vec<f64>) =
        (target.to_vec(), b.unit.iter().map(|u| dot(u, target)).collect());
    for j in (0..512).rev() {
        let c = (r[j] / b.l[j][j]).round();
        add(&mut r[..=j], -c, &b.l[j]);
        add(&mut left, -c, &b.rows[j]);
    }
    let search = |part: usize| {
        let (mut d, mut seen, mut best) =
            (Draw::new("attack/shape", &[&[part as u8]]), vec![], (f64::MAX, vec![]));
        for _ in 0..100_000 {
            let (mut x, mut r, mut length) = ([0.0; 160], r[..160].to_vec(), 0.0);
            for step in (0..4).map(|_| d.below(100) as usize) {
                x[110 + step / 2] += 1.0 - 2.0 * (step % 2) as f64;
            }
            for j in (0..160).rev() {
                x[j] -= (r[j] / b.l[j][j]).round();
                add(&mut r[..=j], x[j], &b.l[j]);
                length += r[j] * r[j];
            }
            if seen.len() < 2048 {
                seen.push(length);
                seen.sort_by(f64::total_cmp);
            } else if length <= seen[32] {
                let mut v = left.clone();
                (0..160).for_each(|j| add(&mut v, x[j], &b.rows[j]));
                let hints: f64 = v[..256].iter().map(|u| outside(u / 16.0, GAMMA2 as f64, 7e4)).sum();
                let cost = hints + dot(&v[256..], &v[256..]) / 196.0 / 256.0 / 4e8 * 0.2;
                best = if cost < best.0 { (cost, v) } else { best };
            }
        }
        best
    };
    let best = spread(search).into_iter().min_by(|a, b| a.0.total_cmp(&b.0)).unwrap().1;
    std::array::from_fn(|p| (-best[256 + p] / 14.0).round() as i64)
}

/// The pass of an attempt with the image v = W + A U.
fn pass(row: &Row, t0: &[Int], v: &[Int], first: &Int, pick: Option<Pick>) -> f64 {
    let Some(pick) = pick else { return 0.0 };
    let mut hints = [0.0; 56];
    hints[0] = 1.0;
    for r in 0..6 {
        let ct0 = ring::mul_sparse(&pick.c, &t0[r]);
        for i in 0..256 {
            let low = v[r][i] + ct0[i] - 2 * GAMMA2 * pick.w1[r][i] as i64;
            let low = mldsa::ring::centre(mldsa::ring::reduce_signed(low)) as f64;
            let p = outside(low, GAMMA2 as f64, if r == 0 { row.dev0 } else { row.dev2 } as f64);
            (1..56).rev().for_each(|n| hints[n] += (hints[n - 1] - hints[n]) * p);
            hints[0] *= 1.0 - p;
        }
    }
    let inside = |&u: &i64| 1.0 - outside(u as f64, (GAMMA1 - 196) as f64 - 0.5, row.dev1 as f64);
    hints.iter().sum::<f64>() * first.iter().map(inside).product::<f64>()
}

/// The mean pass on the key's t0, and its gaps to the same t0 with row 0 shuffled and to a fresh t0, on the same
/// attempts. A negative gap is a loss on the key's t0.
fn passes(public: &Public, file: &[u8], attempts: usize) -> String {
    let row = list::row(12).unwrap();
    let part = |part: usize| {
        let mut table =
            Table::centred(public, row.dev2, params::derive(&row).cell, File::read(file).unwrap());
        let (mut d, mut sums) = (Draw::new("attack/gap", &[&[part as u8]]), [0.0; 5]);
        for _ in 0..attempts / 8 {
            let mut mu = [0; 64];
            d.fill(&mut mu);
            let cells: Vec<[u16; 256]> =
                (0..6).map(|_| std::array::from_fn(|_| d.below(2048) as u16)).collect();
            let fresh: Vec<Int> =
                (0..6).map(|_| std::array::from_fn(|_| d.below(8192) as i64 - 4095)).collect();
            let mut shuffled = public.t0.clone();
            for i in (0..256).rev() {
                shuffled[0].swap(i, d.below(i as u64 + 1) as usize);
                shuffled[0][i] *= 1 - 2 * d.below(2) as i64;
            }
            let Some((pick, v)) = steer::steer_with_image(&table, &mu, &cells, row.signers) else { continue };
            let first = pick.first.unwrap();
            let p = [&public.t0, &shuffled, &fresh].map(|t0| {
                table.set_t0(t0.clone());
                pass(&row, t0, &v, &first, steer::choose(&table, &mu, &v, cells[0][0] & 15 == 0, 0, 0))
            });
            add(
                &mut sums,
                1.0,
                &[p[0], p[0] - p[1], (p[0] - p[1]).powi(2), p[0] - p[2], (p[0] - p[2]).powi(2)],
            );
        }
        sums
    };
    let (mut s, n) = ([0.0; 5], attempts as f64);
    spread(part).iter().for_each(|x| add(&mut s, 100.0 / n, x));
    let error = |square: f64| (100.0 * square / n).sqrt();
    let gap = |at: usize| format!("{:+.2} +- {:.2}", s[at], error(s[at + 1]));
    format!("pass {:.1}%, gap in points to row 0 shuffled {} and to a fresh t0 {}", s[0], gap(1), gap(3))
}

/// The count of Rate on row 12.
fn rate(public: &Public, file: &[u8]) -> usize {
    let (row, bd) = (list::row(12).unwrap(), centred::digest(&public.rho, file));
    let part = |part: usize| {
        let mut table =
            Table::centred(public, row.dev2, params::derive(&row).cell, File::read(file).unwrap());
        (512 * part..512 * (part + 1)).filter(|&r| centred::trial(&mut table, &row, &bd, r as u16).0).count()
    };
    spread(part).iter().sum()
}

#[test]
fn files_shaped_against_t0() {
    let mut public = deal().public();
    say("the true file, 16000 attempts", &passes(&public, REDUCED, 16_000));
    for (number, key) in (1..).zip((8..16).filter_map(|s| Listed::deal(&[17], s, 2).ok()).take(4)) {
        let outcome = passes(&key.under_reduced().public(), REDUCED, 8000);
        say(&format!("the true file, further key {number}, 8000 attempts"), &outcome);
    }
    let (b, size) = (basis(&public), ints_at_roots(&public.t0[0]).map(|x| x.norm2()));
    let mut rising: Vec<usize> = (0..128).collect();
    rising.sort_by(|&i, &j| size[i].total_cmp(&size[j]));
    let wave = |root: usize, p: usize, turn: f64| (PI * ((2 * root + 1) * p) as f64 / 256.0 + turn).cos();
    let mut last = Vec::new();
    let cases =
        [(0, 1, 5e4), (0, 1, 9e4), (0, 1, 13e4), (124, 4, 7e4), (127, 1, 5e4), (127, 1, 9e4), (127, 1, 13e4)];
    for (from, count, height) in cases {
        let roots = &rising[from..from + count];
        let at = |p| roots.iter().enumerate().map(|(i, &r)| wave(r, p, 1.7 * (i * i) as f64)).sum::<f64>();
        let target = |p| if p < 256 { (16.0 * height * at(p) / (count as f64).sqrt()).round() } else { 0.0 };
        let v = near(&b, &(0..512).map(target).collect::<Vec<_>>());
        let u = at_roots(&first_half(&public, &v).map(|x| mldsa::ring::centre(x as u32) as f64))
            .map(|x| x.norm2());
        let share = 100.0 * roots.iter().map(|&r| u[r]).sum::<f64>() / u.iter().sum::<f64>();
        last = REDUCED.to_vec();
        (0..256).for_each(|p| last[V0 + 3 * p..V0 + 3 * p + 3].copy_from_slice(&v[p].to_le_bytes()[..3]));
        let which = if from == 0 { "least" } else { "largest" };
        let rate = format!("Rate {} for a bar of {}", rate(&public, &last), list::row(12).unwrap().bar);
        let text = format!(
            "wave of height {height} mod q, {share:.0}% of the square of the first half on {count} {which} of 128 roots, \
             {rate}, 8000 attempts"
        );
        say(&text, &passes(&public, &last, 8000));
    }
    let height = (size.iter().sum::<f64>() / 128.0 / 128.0).sqrt();
    public.t0[0] = std::array::from_fn(|p| (height * wave(rising[127], p, 0.0)).round() as i64);
    say("control, the last file and row 0 of t0 as one wave on that root", &passes(&public, &last, 8000));
}
