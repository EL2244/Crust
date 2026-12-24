//! The Reed-Solomon code: each column is a polynomial, read at 512 cosets of 8,192 points.
use alloc::vec;
use alloc::vec::Vec;
use mldsa::ring::Poly;

/// The two primes, and a generator of the units for each.
pub(crate) const Q0: u64 = 8380417;
pub(crate) const Q1: u64 = 8257537;
pub(crate) const G0: u32 = 10;
pub(crate) const G1: u32 = 5;
pub(crate) const POINTS: usize = 8192;

fn mul<const Q: u64>(a: u32, b: u32) -> u32 {
    (u64::from(a) * u64::from(b) % Q) as u32
}

fn power<const Q: u64>(a: u32, exponent: u64) -> u32 {
    let (mut out, mut square, mut rest) = (1, a, exponent);
    while rest > 0 {
        if rest % 2 == 1 {
            out = mul::<Q>(out, square);
        }
        square = mul::<Q>(square, square);
        rest /= 2;
    }
    out
}

fn reversed(y: usize) -> u64 {
    let mut out = 0;
    for i in 0..13 {
        out += ((y as u64 >> i) & 1) << (12 - i);
    }
    out
}

/// The points of one coset, and the values at which the transform splits.
pub(crate) struct Coset {
    points: Vec<u32>,
    splits: Vec<u32>,
}

fn push_splits<const Q: u64>(splits: &mut Vec<u32>, points: &[u32], level: usize) {
    let size = POINTS >> level;
    for j in 0..1 << level {
        splits.push(power::<Q>(points[j * size], (size / 2) as u64));
    }
}

/// Point y of coset k is g^(k + r (Q - 1) / 8192), where r is y with its 13 bits reversed.
pub(crate) fn coset<const Q: u64>(g: u32, k: usize) -> Coset {
    let mut points = Vec::with_capacity(POINTS);
    for y in 0..POINTS {
        points.push(power::<Q>(g, k as u64 + reversed(y) * ((Q - 1) / 8192)));
    }
    let mut splits = vec![0];
    for level in 0..13 {
        push_splits::<Q>(&mut splits, &points, level);
    }
    Coset { points, splits }
}

/// a becomes a times the factor, plus block b of the column.
fn fold<const Q: u64>(
    a: &mut [u32],
    factor: u32,
    rows: &[Poly],
    (stride, row, part): (usize, usize, usize),
    b: usize,
) {
    for j in 0..POINTS {
        let at = POINTS * b + j;
        let c = rows[at / 64 * stride + row][64 * part + at % 64];
        a[j] = ((u64::from(mul::<Q>(a[j], factor)) + u64::from(c)) % Q) as u32;
    }
}

fn split<const Q: u64>(a: &mut [u32], from: usize, half: usize, c: u32) {
    for i in from..from + half {
        let (low, high) = (u64::from(a[i]), u64::from(mul::<Q>(a[i + half], c)));
        a[i] = ((low + high) % Q) as u32;
        a[i + half] = ((low + Q - high) % Q) as u32;
    }
}

fn split_level<const Q: u64>(a: &mut [u32], splits: &[u32], level: usize) {
    let size = POINTS >> level;
    for j in 0..1 << level {
        split::<Q>(a, j * size, size / 2, splits[(1 << level) + j]);
    }
}

/// The values at the coset's points of the column whose coefficient 64 i + l is value 64 part + l of the row at index i.
fn column<const Q: u64>(
    coset: &Coset,
    rows: &[Poly],
    place: (usize, usize, usize),
    blocks: usize,
) -> Vec<u32> {
    let factor = power::<Q>(coset.points[0], 8192);
    let mut a = vec![0; POINTS];
    for b in 0..blocks {
        fold::<Q>(&mut a, factor, rows, place, blocks - 1 - b);
    }
    for level in 0..13 {
        split_level::<Q>(&mut a, &coset.splits, level);
    }
    a
}

/// Adds the four columns of each of the 'stride' rows that an index holds.
pub(crate) fn push_columns<const Q: u64>(
    out: &mut Vec<Vec<u32>>,
    coset: &Coset,
    rows: &[Poly],
    stride: usize,
    blocks: usize,
) {
    for i in 0..4 * stride {
        out.push(column::<Q>(coset, rows, (stride, i / 4, i % 4), blocks));
    }
}

fn raised<const Q: u64>(points: &[u32], exponent: u64) -> Vec<u32> {
    let mut out = Vec::with_capacity(points.len());
    for y in 0..points.len() {
        out.push(power::<Q>(points[y], exponent));
    }
    out
}

fn times<const Q: u64>(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len());
    for y in 0..a.len() {
        out.push(mul::<Q>(a[y], b[y]));
    }
    out
}

fn push_group<const Q: u64>(out: &mut Vec<Vec<u32>>, points: &[u32], step: u64, count: usize) {
    let base = raised::<Q>(points, step);
    let mut last = raised::<Q>(points, 0);
    for _ in 0..count {
        last = times::<Q>(&last, &base);
        out.push(last.clone());
    }
}

/// Adds the powers of the points that a check reads.
pub(crate) fn push_powers<const Q: u64>(out: &mut Vec<Vec<u32>>, coset: &Coset, log_size: usize) {
    let count = (1 << (log_size / 2)) - 1;
    push_group::<Q>(out, &coset.points, 1, 7);
    push_group::<Q>(out, &coset.points, 8, 7);
    push_group::<Q>(out, &coset.points, 64, count);
    push_group::<Q>(out, &coset.points, 64 << (log_size / 2), count);
}
