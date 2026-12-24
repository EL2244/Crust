//! The signed test of shortness on 391 entries. A dropped trial stays secret, its matrix too, so all steps of a trial
//! run in fixed time. Only the count of trials, the counts and places of second draws, and the count of tries of the
//! sampler of y show. The words of a row, the series and the first coin follow the private steps of joined's short.rs.
use super::values::{ROWS, TESTED};
use crate::form::Test;
use crate::short::SIZES;
use core::hint::black_box;
use glaze::draw::Draw;
use glaze::fixed;
use mldsa::keccak::Stream;
use zeroize::Zeroizing;

/// The numbers of the test, with sigma = 14 * 32 * 7651. M = 2 stands in the form of chances, and log_m is not read.
pub const TEST: Test = Test {
    rows: ROWS,
    sigma: 3_427_648,
    bound: 838_744_748_261_826,
    z_bits: 25,
    per_square: 87_629_727_456_289_083_434_027_389_325_180,
    log_m: 1 << EXPONENT,
};
/// floor(2^126 ln 2).
const LN2: i128 = 58_966_440_806_378_323_534_486_035_691_038_621_099;
/// Bits after the point of an exponent, and of a chance.
const EXPONENT: u32 = 100;
const CHANCE: u32 = 120;
const ONE: i128 = 1 << CHANCE;
/// What moves each exponent toward a keep, so that all rounding is upward.
const ROOM: i128 = 1 << (EXPONENT - 96);
/// Terms of the series of the exponential.
const TERMS: i128 = 28;

fn words(s: &mut Stream, out: &mut [u32]) {
    let mut b = Zeroizing::new(vec![0u8; 4 * out.len()]);
    s.squeeze(&mut b);
    for i in 0..out.len() {
        out[i] = u32::from_le_bytes([b[4 * i], b[4 * i + 1], b[4 * i + 2], b[4 * i + 3]]);
    }
}

fn past(word: u32) -> bool {
    word >> 1 >= SIZES[SIZES.len() - 1]
}

/// The words of a row: 391, then one more for each that lies past the table, in order and until it does not.
fn row(s: &mut Stream, w: &mut [u32; TESTED]) {
    words(s, w);
    let mut again = false;
    for i in 0..TESTED {
        again |= past(w[i]);
    }
    if ct::open(again) {
        for i in 0..TESTED {
            while ct::open(past(w[i])) {
                words(s, &mut w[i..i + 1]);
            }
        }
    }
}

fn signed(size: u32, word: u32) -> i16 {
    let sign = 0u32.wrapping_sub(word & 1);
    (size ^ sign).wrapping_sub(sign) as i16
}

/// The matrix G by rows, in fixed time.
pub fn hidden_matrix(s: &mut Stream, g: &mut [i16]) {
    let (mut w, mut size) = (Zeroizing::new([0u32; TESTED]), Zeroizing::new([0i32; TESTED]));
    for j in 0..ROWS {
        row(s, &mut w);
        size.fill(0);
        for x in 0..SIZES.len() - 1 {
            for i in 0..TESTED {
                size[i] = size[i].wrapping_add(((w[i] >> 1) as i32 >= SIZES[x] as i32) as i32);
            }
        }
        for i in 0..TESTED {
            g[j * TESTED + i] = signed(size[i] as u32, w[i]);
        }
    }
}

/// The same matrix on a public stream.
pub fn matrix(s: &mut Stream) -> Vec<i16> {
    let (mut w, mut g) = ([0u32; TESTED], Vec::with_capacity(ROWS * TESTED));
    for _ in 0..ROWS {
        row(s, &mut w);
        for i in 0..TESTED {
            let mut size = 0;
            for bit in 0..8 {
                let step = 128 >> bit;
                if size + step < SIZES.len() && w[i] >> 1 >= SIZES[size + step - 1] {
                    size += step;
                }
            }
            g.push(signed(size as u32, w[i]));
        }
    }
    g
}

/// G x, for a vector of length under 2^13.
pub fn times(g: &[i16], x: &[i32], v: &mut [i64]) {
    for j in 0..ROWS {
        let (row, mut sum) = (&g[j * TESTED..(j + 1) * TESTED], 0i32);
        for i in 0..TESTED {
            sum = sum.wrapping_add((row[i] as i32).wrapping_mul(x[i]));
        }
        v[j] = sum as i64;
    }
}

fn inner(a: &[i64], b: &[i64]) -> i64 {
    let mut sum = 0i64;
    for j in 0..a.len() {
        sum = sum.wrapping_add(a[j].wrapping_mul(b[j]));
    }
    sum
}

/// The verifier's test, on entries of 25 bits.
pub fn bounded(z: &[i64]) -> bool {
    inner(z, z) <= TEST.bound
}

/// 2^-f for f in [0, 1] with 100 bits after the point, at 120 bits and within 2^-109.
fn power(f: i128) -> i128 {
    let (t, mut acc) = (fixed::mul_shift(f << (CHANCE - EXPONENT), LN2, 126), ONE);
    for step in 0..TERMS {
        let term = fixed::mul_shift(fixed::mul_shift(t, acc, CHANCE), ONE / (TERMS - step), CHANCE);
        acc = ONE.wrapping_sub(term);
    }
    acc
}

/// x / (2 sigma^2 ln 2), for x below 2^60 in size.
fn exponent(x: i64) -> i128 {
    fixed::mul_shift((x as i128) << 14, TEST.per_square, 64)
}

/// 2^-e for e >= 0, within 2^-108. The whole part shifts by its bits.
fn small(e: i128) -> i128 {
    let (whole, mut out) = ((e >> EXPONENT) as u64, power(e & ((1 << EXPONENT) - 1)));
    for i in 0..7 {
        let take = black_box((whole >> i & 1).wrapping_neg() as i64) as i128;
        out = (out & !take) | (out >> (1 << i) & take);
    }
    out & black_box(((whole >> 7).wrapping_sub(1) as i64) >> 63) as i128
}

fn wide(d: &mut Draw) -> u128 {
    d.u64() as u128 | (d.u64() as u128) << 64
}

/// 1 with chance 2^-e: as many fair bits as the whole part of e are zero, and 120 more lie under the power of its
/// fraction. A whole part above 128 counts as 128.
fn coin(d: &mut Draw, e: i128) -> u64 {
    let (whole, bits, mut set) = ((e >> EXPONENT) as i64, wide(d), 0u64);
    for i in 0..128 {
        set |= (bits >> i) as u64 & 1 & black_box((i as i64).wrapping_sub(whole) >> 63) as u64;
    }
    let below = ((wide(d) >> (128 - CHANCE)) as i128).wrapping_sub(power(e & ((1 << EXPONENT) - 1))) >> 127;
    below as u64 & 1 & !set
}

/// The exponent of the first coin, and the inverse of the chance of the second, which lies in [1/2, 2]. With
/// a = |v|^2 and b = |<z, v>| the chance to keep is min(1, 2^-e / (1 + 2^-f)) for the exponents e of 2 b - a and f of
/// 4 b.
pub fn chances(z: &[i64], v: &[i64]) -> (i128, i128) {
    let (a, b) = (inner(v, v), inner(z, v));
    let sign = black_box(b >> 63);
    let twice = ((b ^ sign).wrapping_sub(sign)) << 1;
    let (e, half) = (exponent(twice.wrapping_sub(a)).wrapping_sub(ROOM), exponent(twice).wrapping_add(ROOM));
    let lift =
        fixed::larger(fixed::larger(e.wrapping_neg(), 0).wrapping_neg(), -(1 << EXPONENT)).wrapping_neg();
    (fixed::larger(e, 0), fixed::mul_shift(ONE.wrapping_add(small(half << 1)), power(lift), CHANCE))
}

/// Whether the trial is kept, with its chance rounded up by a factor under 1 + 2^-94, and only if z meets the bound and
/// each entry lies within 4 sigma. Entries of z and v are under 2^26 in size. The verdict is opened.
pub fn keep(d: &mut Draw, z: &[i64], v: &[i64]) -> bool {
    let mut over = TEST.bound.wrapping_sub(inner(z, z));
    for j in 0..z.len() {
        over |= (4 * TEST.sigma).wrapping_sub(z[j]) | (4 * TEST.sigma).wrapping_add(z[j]);
    }
    let (e, inverse) = chances(z, v);
    let first = coin(d, e);
    let second =
        fixed::mul_shift((wide(d) >> (128 - CHANCE)) as i128, inverse, CHANCE).wrapping_sub(ONE) >> 127;
    // The barrier keeps the tests in one bit, so that no build jumps on one of them alone.
    ct::open(black_box(first & second as u64 & !(over >> 63) as u64 & 1) == 1)
}
