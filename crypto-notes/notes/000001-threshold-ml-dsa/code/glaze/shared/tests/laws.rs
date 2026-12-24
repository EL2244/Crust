//! Premises of the ties to Lean (lean/LAWS.md), played against the crate. The model's programs are written again here
//! from the Lean text. If LAWS_RECORD names a folder, the tests write records there, on which
//! lean/ties/test/laws/pingo.sh evaluates the model itself.
use pingo::latent::rotation::{CHUNK, Pairs, Rotation, Source};
use pingo::latent::twist;
use rayon::prelude::*;
use std::fmt::Write;

const DIM: usize = 257;

fn record(name: &str, text: String) {
    if let Some(folder) = std::env::var_os("LAWS_RECORD") {
        std::fs::write(std::path::Path::new(&folder).join(name), text).unwrap();
    }
}

/// Words that follow from a seed.
fn words(seed: u64) -> impl FnMut() -> u64 {
    let mut x = pingo::hash::xof("pingo/laws", &[&seed.to_le_bytes()]);
    move || {
        let mut b = [0; 8];
        x.squeeze(&mut b);
        u64::from_le_bytes(b)
    }
}

/// Refine.Glaze.roundedUp.
fn rounded_up(x: i128, s: u32) -> i128 {
    (x + (1 << (s - 1))).div_euclid(1 << s)
}

/// Refine.Glaze.Rotation.box, with mul, lnf, terms and cossin. Division in Rust is tdiv.
fn boxed(x: u64, y: u64) -> (i128, i128) {
    let (mul, one) = (|a: i128, b: i128| rounded_up(a * b, 48), 1i128 << 48);
    let x = x as i128 + 1;
    let e = x.ilog2() as i128;
    let m = (x * one).div_euclid(1 << e);
    let t = ((m - one) * one).div_euclid(m + one);
    let sum = (0..16).fold((0, t), |p, i| (p.0 + p.1 / (2 * i + 1), mul(p.1, mul(t, t)))).0;
    let r = (((-2 * (2 * sum + (e - 64) * 195103586505167)).max(0) as u128) << 48).isqrt() as i128;
    let (o, v) = (y >> 61, (y as i128 >> 16) % (1 << 45));
    let a = mul(if o % 2 == 1 { (1 << 45) - v } else { v }, 1768559438007110);
    let p = (1..9).fold((one, a, one, a), |p, j| {
        let (tc, ts) =
            (-mul(p.2, mul(a, a)) / ((2 * j - 1) * (2 * j)), -mul(p.3, mul(a, a)) / (2 * j * (2 * j + 1)));
        (p.0 + tc, p.1 + ts, tc, ts)
    });
    let (c, s) = if o % 2 == 1 { (p.1, p.0) } else { (p.0, p.1) };
    let (c, s) = [(c, s), (-s, c), (-c, -s), (s, -c)][o as usize / 2];
    (mul(r, c), mul(r, s))
}

/// A source that gives pairs of words, and keeps them.
struct Kept<'a, F>(F, &'a mut Vec<(u64, u64)>);

impl<F: FnMut() -> (u64, u64)> Source for Kept<'_, F> {
    fn fill(&mut self, out: &mut [u64; CHUNK]) {
        for pair in out.chunks_mut(2) {
            (pair[0], pair[1]) = self.0();
            self.1.push((pair[0], pair[1]));
        }
    }
}

/// A rotation from these pairs, with the pairs that it read.
fn read(pairs: impl FnMut() -> (u64, u64)) -> (Rotation, Vec<(u64, u64)>) {
    let mut kept = Vec::new();
    (Rotation::read(&mut Pairs::new(Kept(pairs, &mut kept))), kept)
}

/// Pairs of words. In three of four, x is at an end of a binade, at the root of 2 in it, near 2^64 or under 2^28, or y is
/// at an end of an eighth of the circle.
fn edges(seed: u64) -> impl FnMut() -> (u64, u64) {
    let mut next = words(seed);
    move || {
        let (c, e, x, y) = (next(), 28 + next() % 36, next(), next());
        let (near, root) = (c >> 8 & 3, (2f64.powi(e as i32) * 2f64.sqrt()) as u64);
        let ends = [
            (1 << e) + near,
            (1 << e) - 1 - near,
            root + near - 2,
            !(x >> (e - 27)),
            x >> (64 - e),
            x >> 36 >> (e - 28),
        ];
        let circle = [
            y & 7 << 61,
            (y & 7 << 61) + (near << 16),
            y | ((1 << 61) - 1),
            (y | ((1 << 61) - 1)) - (near << 16),
        ];
        let x = if c & 1 == 0 { x } else { ends[(c >> 16) as usize % 6] };
        (x, if c & 2 == 0 { y } else { circle[(c >> 32) as usize % 4] })
    }
}

/// The pair with y moved until one of the two values of box lies beside a tie of the rounding, where an error of the
/// floats shows first.
fn tied((x, mut y): (u64, u64)) -> (u64, u64) {
    let first = x & 1 == 0;
    for _ in 0..3 {
        let (a, b) = boxed(x, y);
        let (value, slope) = if first { (a, -b) } else { (b, a) };
        let slope = slope as f64 * std::f64::consts::TAU / 2f64.powi(48);
        if slope.abs() > 0.1 {
            let steps = (((1 << 19) - value.rem_euclid(1 << 20)) as f64 / slope).round() as i64;
            y = y.wrapping_add_signed(steps << 16);
        }
    }
    (x, y)
}

/// Refine.Pingo.Proposes: propose returns on all words, and for x from 2^28 on the values that it does not flag are
/// those of box, rounded to 28 bits. The call is private, so the test reads these values in the vectors of rotations.
#[test]
fn law_proposes() {
    (0..1200).into_par_iter().for_each(|seed| {
        let (mut edges, mut plain) = (edges(seed), words(seed));
        let (rotation, kept) = read(|| match seed % 4 {
            0 => edges(),
            1 => (plain(), plain()),
            2 => tied(edges()),
            _ => tied((plain(), plain())),
        });
        let (mut pairs, mut text) = (kept.into_iter().filter(|p| p.0 >= 1 << 28), String::new());
        for t in 0..DIM {
            let (m, v) = (DIM - t, rotation.reflection(t));
            let (mut x, read) = loop {
                let read: Vec<_> = pairs.by_ref().take(m.div_ceil(2)).collect();
                let two = |p: &(u64, u64)| <[i128; 2]>::from(boxed(p.0, p.1)).map(|g| rounded_up(g, 20));
                let x: Vec<_> = read.iter().flat_map(two).take(m).collect();
                if (m as i128) << 56 <= 4 * x.iter().map(|a| a * a).sum::<i128>() {
                    break (x, read);
                }
            };
            let r = ((4 * x.iter().map(|a| a * a).sum::<i128>()).isqrt() + 1) / 2;
            x[0] += if x[0] >= 0 { r } else { -r };
            assert!((0..m).all(|i| v[i] as i128 == x[i]), "seed {seed}, vector {t}");
            let line = |i: usize| writeln!(text, "{} {} {} {}", read[i].0, read[i].1, v[2 * i], v[2 * i + 1]);
            (1..m / 2).try_for_each(line).unwrap();
        }
        if seed == 0 {
            record("pairs.txt", text);
        }
    });
}

/// Pingo.Squares.Vectors.matrix, with eighth, reflect and column, on the mirrors. The sign of a vector is that of the
/// first entry of its mirror.
fn matrix(r: &Rotation) -> Vec<i32> {
    let eighth = |t| r.reflection(t).iter().map(|&x| (x as i128 + 4).div_euclid(8)).collect::<Vec<_>>();
    let w: Vec<_> = (0..DIM).map(eighth).collect();
    let (squares, mut out): (Vec<i128>, _) =
        (w.iter().map(|v| v.iter().map(|x| x * x).sum()).collect(), vec![0; DIM * DIM]);
    for j in 0..DIM {
        let mut column = [0i128; DIM];
        column[j] = if r.reflection(j)[0] >= 0 { -1 << 40 } else { 1 << 40 };
        for t in (0..=j).rev() {
            let alpha = (w[t].iter().zip(&column[t..]).map(|(a, b)| a * b).sum::<i128>() << 21) / squares[t];
            column[t..].iter_mut().zip(&w[t]).for_each(|(y, a)| *y -= (alpha * a + (1 << 19)) >> 20);
        }
        (0..DIM).for_each(|i| out[DIM * i + j] = ((column[i] + (1 << 15)) >> 16) as i32);
    }
    out
}

/// Refine.Pingo.Matrices: on a result of twist that is not void, matrix is that of the model. Beside 640 results of
/// twist, the test takes the 13 among 20,000 more on which floats alone would give another matrix, and rotations whose
/// vectors are short, long, or lie near one axis.
#[test]
fn law_matrices() {
    let close = [3004, 3016, 3159, 3216, 3921, 4243, 10530, 10638, 13120, 13714, 15318, 17184, 19128];
    (0..800u64).into_par_iter().chain(close).for_each(|seed| {
        let mut next = words(seed);
        let (tr, place) = (core::array::from_fn(|_| next() as u8), [0; 3].map(|_| next() as usize % 65536));
        let made = if !(640..800).contains(&seed) {
            let made = twist(&tr, place[0], place[1], place[2]);
            assert!(made.void() || made.matrix() == matrix(&made.rotation), "seed {seed}");
            made.rotation
        } else {
            // Squared radii near 0.52, near 2.2, or near 0.2 with one in 64 near 40.
            let x = |c: u64| match (seed % 3, c % 64) {
                (0, _) => (197 << 56) + (c >> 7),
                (1, _) => (84 << 56) + (c >> 7),
                (_, 0) => (1 << 35) + (c >> 30),
                _ => (231 << 56) + (c >> 8),
            };
            let made = read(|| (x(next()), next())).0;
            assert!(!made.void() && made.matrix() == matrix(&made), "seed {seed}");
            made
        };
        if seed == 0 || seed == 641 {
            let list = |x: Vec<String>| x.join(" ") + "\n";
            let mirrors = (0..DIM).map(|t| list(made.reflection(t).iter().map(i64::to_string).collect()));
            let text =
                mirrors.collect::<String>() + &list(made.matrix().iter().map(i32::to_string).collect());
            record(&format!("matrix-{seed}.txt"), text);
        }
    });
}
