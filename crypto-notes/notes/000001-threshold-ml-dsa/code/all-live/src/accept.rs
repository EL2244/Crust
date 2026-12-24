//! The local test. A party projects its nonce on its shift, adds a pad that makes this score standard normal, finds
//! the cell of the score and accepts with the chance that the table gives. All inputs but the row are secret, so the
//! test meets every edge and every entry of the table, and each comparison is a mask.
use crate::params::DENOMINATOR;
use crate::params::Row;
use crate::piece::Pair;
use core::hint::black_box;
use mldsa::SignedPoly;

/// The variance of each of the three draws of a pad.
pub const PAD_DRAW: u64 = 1 << 31;
/// The variance of a pad, which weighs its draws by 1, 2^14 and 2^28.
const PAD_VARIANCE: u128 = (1 << 31) + (1 << 59) + (1 << 87);
const LOW: u128 = (1 << 64) - 1;

/// A number below 2^256.
#[derive(Clone, Copy)]
struct Wide {
    low: u128,
    high: u128,
}

fn product(a: u128, b: u128) -> Wide {
    let low = (a & LOW).wrapping_mul(b & LOW);
    let left = (a & LOW).wrapping_mul(b >> 64);
    let right = (a >> 64).wrapping_mul(b & LOW);
    let top = (a >> 64).wrapping_mul(b >> 64);
    let middle = (low >> 64).wrapping_add(left & LOW).wrapping_add(right & LOW);
    let high = top.wrapping_add(left >> 64).wrapping_add(right >> 64).wrapping_add(middle >> 64);
    Wide { low: (low & LOW) | (middle << 64), high }
}

/// a - b, and the borrow, 0 or 1.
fn less(a: u128, b: u128) -> (u128, u128) {
    let d = a.wrapping_sub(b);
    (d, ((!a & b) | (!(a ^ b) & d)) >> 127)
}

/// All ones if a >= b, else 0, for numbers below 2^255.
fn reaches(a: Wide, b: Wide) -> u64 {
    let borrow = less(a.low, b.low).1;
    let sign = a.high.wrapping_sub(b.high).wrapping_sub(borrow) >> 127;
    (sign as u64).wrapping_sub(1)
}

/// All ones if x is negative, else 0.
fn negative(x: i64) -> u64 {
    black_box((x >> 63) as u64)
}

/// x squared.
fn square(x: i64) -> u128 {
    let sign = negative(x);
    let size = ((x as u64) ^ sign).wrapping_sub(sign) as u128;
    size.wrapping_mul(size)
}

fn dot(a: &SignedPoly, b: &SignedPoly) -> i64 {
    let mut s = 0i64;
    for i in 0..256 {
        s = s.wrapping_add((a[i] as i64).wrapping_mul(b[i] as i64));
    }
    s
}

fn dots(a: &[SignedPoly], b: &[SignedPoly]) -> i64 {
    let mut s = 0i64;
    for l in 0..a.len() {
        s = s.wrapping_add(dot(&a[l], &b[l]));
    }
    s
}

/// The inner product that weighs the second parts by 32: 32 V times the product in units of the nonce's widths.
pub(crate) fn weighed(a: &Pair, b: &Pair) -> i64 {
    dots(&a.one, &b.one).wrapping_add(dots(&a.two, &b.two).wrapping_mul(32))
}

/// The pad of three draws, below 2^52 in size.
pub fn pad(a: i32, b: i32, c: i32) -> i64 {
    (a as i64).wrapping_add((b as i64) << 14).wrapping_add((c as i64) << 28)
}

/// The entry of the table at the score (p / Z + sqrt(B^2 - s / Z) pad / sqrt(PAD_VARIANCE)) / B, where Z = 32 V, p is
/// the weighed product of nonce and shift, and s that of the shift with itself. With B = b / d and m cells a unit, the
/// score reaches the edge j / m - 10 exactly if m pad sqrt(Z (b^2 Z - d^2 s) / PAD_VARIANCE) >= gap, for
/// gap = (j - 10 m) b Z - m d p. The test compares squares and signs. It needs |p| < 2^43 and s < B^2 Z, which the
/// samplers' ranges, the test of the piece and the filter on challenges give.
pub(crate) fn entry(row: &Row, p: i64, s: i64, pad: i64) -> u64 {
    let (z, b, m) = (32 * row.variance as i64, row.bound as i64, row.cells as i64);
    let room = (b * b * z).wrapping_sub((DENOMINATOR * DENOMINATOR).wrapping_mul(s));
    // Passes and the filter keep room above zero (Lemma 1 of the proof); the clamp only keeps the product
    // in range for inputs that they exclude.
    let room = (room as u64 & !negative(room)) as u128;
    let size = product(square(pad), room.wrapping_mul((z * m * m) as u128));
    // For a negative pad the test is size <= the other side, which is the failure of size - 1 >= the other side.
    let down = negative(pad);
    let (low, borrow) = less(size.low, (down & 1) as u128);
    let size = Wide { low, high: size.high.wrapping_sub(borrow) };
    let mut gap = (-10 * m * b * z).wrapping_sub((m * DENOMINATOR).wrapping_mul(p));
    let mut found = row.table[0];
    for j in 0..row.table.len() - 1 {
        let (over, under) = (reaches(size, product(PAD_VARIANCE, square(gap))), negative(gap));
        let passed = black_box((!down & (under | over)) | (down & under & !over));
        found = found.wrapping_add(passed & row.table[j + 1].wrapping_sub(row.table[j]));
        gap = gap.wrapping_add(b * z);
    }
    found
}

/// 1 with chance entry / 2^63 over a uniform coin of 64 bits, else 0.
pub fn accept(entry: u64, coin: u64) -> u8 {
    ((coin >> 1).wrapping_sub(entry) >> 63) as u8
}

#[cfg(test)]
#[path = "../tests/unit/accept.rs"]
mod tests;
