//! The block in the clear, written from lean/Graupel/Statement/Plain.lean and Table.lean under their names.
use rayon::prelude::*;
use std::array::from_fn;

pub const P: i64 = 769;
pub const P4: i64 = P * P * P * P;
/// y0 + y1 theta, where theta^2 = 7.
pub type Field = [i64; 2];
/// An array of 20 rows of 256 integers.
type Array = Vec<[i64; 256]>;

fn times(a: Field, b: Field) -> Field {
    [(a[0] * b[0] + 7 * a[1] * b[1]) % P, (a[0] * b[1] + a[1] * b[0]) % P]
}

fn power(x: Field, e: u64) -> Field {
    (0..64).rev().fold([1, 0], |y, bit| if e >> bit & 1 == 1 { times(times(y, y), x) } else { times(y, y) })
}

fn omega(order: u64) -> Field {
    power(power([7, 1], 3), 197_120 / order)
}

/// Entry (a, i) is X^i at the index a of a row of slots.
fn powers_of_x() -> Vec<[Field; 256]> {
    let five = |a: usize| (0..a).fold(1, |x, _| x * 5 % 512);
    let x = |a: usize| power(omega(512), if a < 128 { five(a) } else { 512 - five(a - 128) });
    (0..256).map(|a| from_fn(|i| power(x(a), i as u64))).collect()
}

/// slotValue, at all slots.
pub fn slot_values(parts: &[i64]) -> Vec<[Field; 256]> {
    let powers = powers_of_x();
    let row = |r: u32| {
        let y = power(omega(5), 2u64.pow(1 + 2 * (r % 20 / 10)));
        let (z, u) = (power(omega(7), 3u64.pow(2 * (r / 20))), power(omega(11), 2u64.pow(r % 20 % 10)));
        let mut sums = [[0, 0]; 256];
        for (t, v) in parts.chunks(256).enumerate() {
            let (p, t) = (t as u32 / 60, t as u32 % 60);
            let odd = times(power(z, 3u64.pow(t / 10)), power(u, 2u64.pow(t % 10)));
            let basis = times(power(y, 2u64.pow(p)), odd);
            for (sum, v) in sums.iter_mut().zip(v) {
                *sum = from_fn(|h| (sum[h] + v.rem_euclid(P) * basis[h]) % P);
            }
        }
        powers.iter().map(move |x| x.iter().zip(sums).fold([0, 0], |a, (x, s)| plus(a, times(*x, s))))
    };
    (0..60).into_par_iter().map(|r| Vec::from_iter(row(r)).try_into().unwrap()).collect()
}

fn plus(a: Field, b: Field) -> Field {
    [(a[0] + b[0]) % P, (a[1] + b[1]) % P]
}

/// The crate's Reading: 512 residues are two polynomials h0 and h1, and the value at a slot is h0(X) + 707 theta h1(X).
pub fn reading(residues: &[u16]) -> Vec<[Field; 256]> {
    let powers = powers_of_x();
    let value = |h: &[u16], x: &[Field; 256]| -> Field {
        from_fn(|c| h.iter().zip(x).map(|(&h, x)| h as i64 * x[c]).sum::<i64>() % P)
    };
    let stream = |h: &[u16]| {
        from_fn(|a| plus(value(&h[..256], &powers[a]), times([0, 707], value(&h[256..], &powers[a]))))
    };
    residues.par_chunks(512).map(stream).collect()
}

fn rotate(a: usize, i: usize) -> usize {
    128 * (a / 128) + (a + i) % 128
}

/// The seed has 60 rows for each b, and the streams are listed by i, g and r.
pub fn residue(seed: &[[Field; 256]], streams: &[[Field; 256]], i: usize, r: usize, a: usize) -> i64 {
    let mut sum = 0;
    for (g, b, d) in (0..8 * 48).map(|n| (n / 48, n % 48 / 16, n % 16)) {
        let public = streams[48 * (8 * i + g) + 16 * b + d][rotate(a, 16 * g)];
        sum += times(public, seed[60 * b + r][rotate(a, 16 * g + d)])[0];
    }
    2 * sum % P
}

const STEP0: [(i64, i64); 15] = [
    (36, 14),
    (28, 7),
    (26, 4),
    (27, 7),
    (38, 10),
    (17, 16),
    (35, 22),
    (26, 24),
    (26, 26),
    (21, 31),
    (19, 27),
    (17, 32),
    (19, 32),
    (17, 40),
    (16, 137),
];
const STEP1: [(i64, i64); 15] = [
    (40, 27),
    (36, 21),
    (32, 25),
    (32, 41),
    (28, 49),
    (28, 68),
    (24, 77),
    (24, 63),
    (20, 75),
    (20, 99),
    (20, 112),
    (16, 134),
    (16, 137),
    (16, 202),
    (16, 140),
];

/// stepMaps on residue i: step0, step1 or the quarter.
pub fn map(i: usize, phi: i64) -> i64 {
    let centred = if phi <= P / 2 { phi } else { phi - P };
    if i >= 6 {
        return (centred.abs() - 1).max(0) / 96;
    }
    let mut n = centred.abs() - 16;
    for (width, value) in if i < 3 { STEP0 } else { STEP1 } {
        if n <= width {
            return if n <= 0 { 0 } else { centred.signum() * value };
        }
        n -= width;
    }
    0
}

fn array(f: impl Fn(usize, usize) -> i64) -> Array {
    (0..20).map(|m| from_fn(|a| f(m, a))).collect()
}

fn half_mix(t0: &Array, t1: &Array) -> [Array; 2] {
    const G0: [i64; 10] = [1, 1, -1, 1, -1, 1, -1, -1, 1, 1];
    const G1: [i64; 10] = [1, 1, -1, 1, 1, 1, 1, 1, -1, -1];
    let row = |m: usize, z: usize| 10 * (m / 10) + (m + z) % 10;
    let back = |z: usize| (10 - z) % 10;
    let mut pair = [
        array(|m, a| (0..10).map(|z| G0[z] * t0[row(m, z)][a] + G1[z] * t1[row(m, z)][a]).sum()),
        array(|m, a| (0..10).map(|z| G0[back(z)] * t1[row(m, z)][a] - G1[back(z)] * t0[row(m, z)][a]).sum()),
    ];
    for k in 0..9 {
        let partner = |m: usize, a: usize| match k {
            0..7 => pair[1][m][rotate(a, 1 << k)],
            7 => pair[1][m][(a + 128) % 256],
            _ => pair[1][(m + 10) % 20][a],
        };
        pair = [1, -1].map(|sign| array(|m, a| pair[0][m][a] + sign * partner(m, a)));
    }
    pair
}

/// What the rejection test reads of one attempt.
pub struct Attempt {
    pub nonce: Vec<i64>,
    pub mask_bits: i64,
    pub noise: i64,
}

/// The seven attempts, from residue i at row r and position a.
pub fn attempts(residue: impl Fn(usize, usize, usize) -> i64 + Sync) -> Vec<Attempt> {
    let out: Vec<[i64; 256]> =
        (0..8 * 60).into_par_iter().map(|n| from_fn(|a| map(n / 60, residue(n / 60, n % 60, a)))).collect();
    let entry = |z: usize, m: usize, a: usize, i: usize| out[60 * i + 20 * z + m][a];
    let w = |n: usize| array(|m, a| entry(n % 3, m, a, n / 3) + entry(n % 3, m, a, 3 + n / 3));
    let sign = |c: i64, w: usize| if w.is_multiple_of(2) { 1 - 2 * (c / 2) } else { 1 - 2 * (c % 2) };
    let signs: [Array; 4] =
        from_fn(|w| array(|m, a| (0..3).map(|z| sign(entry(z, m, a, 6 + w / 2), w)).product()));
    let input: [Array; 4] = from_fn(|n| {
        let (x, y) = (w(2 * n), w(2 * n + 1));
        array(|m, a| x[m][a] + y[m][a])
    });
    let (low, high) = (half_mix(&input[0], &input[1]), half_mix(&input[2], &input[3]));
    let mixed = |w: usize, m: usize, a: usize| low[w % 2][m][a] + [1, -1][w / 2] * high[w % 2][m][a];
    let last =
        [(1, 5), (1, 11), (1, 17), (0, 18), (1, 18), (0, 19), (1, 19), (2, 18), (3, 18), (2, 19), (3, 19)];
    let w8 = w(8);
    let attempt = |k: usize| {
        let place = |j: usize| if k < 6 { (2 * (k / 3) + j % 2, 6 * (k % 3) + j / 2) } else { last[j] };
        let coefficient = |(w, m): (usize, usize), a: usize| mixed(w, m, a) * signs[w][m][a];
        let nonce = (0..11 * 256).map(|n| coefficient(place(n / 256), n % 256)).collect();
        let spots = [31, 63, 95, 127, 159, 10, 42, 74, 106, 138, 170, 202];
        let at = |i: usize, second: usize| {
            signs[3][[5, 11, 17, 5, 11, 17, 5][k]][rotate(spots[i], 2 * (k / 3) + second)]
        };
        let mask_bits = (0..12).map(|i| ((1 - at(i, 0) * at(i, 1)) / 2) << (11 - i)).sum();
        let square = |i: usize| w8[[0, 2, 3, 4, 6, 8, 9][k] + 10 * (i / 256)][i % 256];
        let smooth = |i: usize| w8[[5, 11, 17, 15, 1, 7][(219 * k + i) / 256]][(219 * k + i) % 256];
        let weight = |i: usize| [1, 300, 90_000, 385_727][(i / 40).min(3)];
        let noise = 17_365 * (123..346).map(square).sum::<i64>().pow(2)
            + 31_483 * (0..123).map(square).sum::<i64>().pow(2)
            + (0..219).map(|i| weight(i) * smooth(i)).sum::<i64>();
        Attempt { nonce, mask_bits, noise }
    };
    (0..7).map(attempt).collect()
}

pub fn mask(l: i64) -> i64 {
    (0..12).map(|i| (l >> (11 - i) & 1) * ((P4 + (1 << i)) >> (i + 1))).sum()
}

/// Coefficient k of a b*.
fn with_conjugate(a: &[i64], b: &[i64], k: usize) -> i64 {
    let conjugate = |m: usize| if m == 0 { b[0] } else { -b[256 - m] };
    (0..256).map(|e| (if e <= k { a[k - e] } else { -a[256 + k - e] }) * conjugate(e)).sum()
}

pub fn autocorrelation(c: &[i64]) -> [i64; 128] {
    from_fn(|k| if k == 0 { 1 } else { with_conjugate(c, c, k) })
}

pub fn log_ratio(x: &[i64], c: &[i64], s: &[i64], gamma: &[i64]) -> i64 {
    let part = |j: usize, k: usize| with_conjugate(&x[256 * j..][..256], &s[256 * j..][..256], k);
    let u = |k: usize| (0..11).map(|j| if j < 5 { part(j, k) } else { 6 * part(j, k) }).sum::<i64>();
    let tilt: i64 = autocorrelation(c).iter().zip(gamma).map(|(e, g)| e * g).sum();
    -40 * (0..256).map(|k| c[k] * u(k)).sum::<i64>() - tilt
}

pub fn window(l: i64, g: i64) -> bool {
    (5..=25).contains(&((g + 32 - l / 128) % 32))
}

/// The value v of rejectionTest, from its parts.
pub fn opened(noise: i64, ratio: i64, mask_bits: i64) -> i64 {
    (noise + ratio + mask(mask_bits) + 7_661_000_000).rem_euclid(P4)
}

pub fn value(attempt: &Attempt, c: &[i64], s: &[i64], gamma: &[i64]) -> i64 {
    opened(attempt.noise, log_ratio(&attempt.nonce, c, s, gamma), attempt.mask_bits)
}
