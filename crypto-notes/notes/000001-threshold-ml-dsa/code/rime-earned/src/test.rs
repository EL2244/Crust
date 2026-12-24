//! The shift of a rest, which is scaled by den, the range test, the exponent and the rejection test. The challenge and
//! the places are public, and all else is secret.
use crate::fixed::coin;
use crate::fixed::exp_down;
use crate::fixed::mask;
use crate::params::Places;
use crate::params::Row;
use crate::wipe::Wiped;
use core::hint::black_box;
use mldsa::Poly;
use mldsa::Q;
use mldsa::SignedPoly;

/// A polynomial with coefficients of up to 63 bits.
pub(crate) type Long = [i64; 256];

/// Adds sign X^e x, for the sign 1 or -1.
#[inline(always)]
fn add_turned(sum: &mut Long, x: &Long, e: usize, sign: i64) {
    for j in 0..256 - e {
        sum[e + j] = sum[e + j].wrapping_add(x[j].wrapping_mul(sign));
    }
    for j in 256 - e..256 {
        sum[e + j - 256] = sum[e + j - 256].wrapping_sub(x[j].wrapping_mul(sign));
    }
}
fn add_product(sum: &mut Long, c: &Poly, x: &Long) {
    for e in 0..256 {
        if c[e] == 1 {
            add_turned(sum, x, e, 1);
        } else if c[e] == Q - 1 {
            add_turned(sum, x, e, -1);
        }
    }
}
/// W = c x over the integers.
pub(crate) fn shift(c: &Poly, x: &[Long]) -> Wiped<Vec<Long>> {
    let mut out = Wiped::new(vec![[0; 256]; x.len()]);
    for l in 0..x.len() {
        add_product(&mut out.0[l], c, &x[l]);
    }
    out
}
#[inline(always)]
fn wide(a: i64, b: i64) -> i128 {
    i128::from(a).wrapping_mul(i128::from(b))
}
/// The sum of the squares.
pub(crate) fn squares(w: &[Long]) -> i128 {
    let mut sum = 0i128;
    for l in 0..w.len() {
        for j in 0..256 {
            sum = sum.wrapping_add(wide(w[l][j], w[l][j]));
        }
    }
    sum
}
/// The inner product with a part of a nonce.
fn along(y: &[SignedPoly], w: &[Long]) -> i128 {
    let mut sum = 0i128;
    for l in 0..w.len() {
        for j in 0..256 {
            sum = sum.wrapping_add(wide(i64::from(y[l][j]), w[l][j]));
        }
    }
    sum
}
/// The parts of both sums on the refined places.
fn refined(n: &[SignedPoly], w: &[Long], places: &Places) -> (i128, i128) {
    let (mut square, mut inner) = (0i128, 0i128);
    for x in 0..places.at.len() {
        let (l, j) = (places.row(x), usize::from(places.at[x]));
        square = square.wrapping_add(wide(w[l][j], w[l][j]));
        inner = inner.wrapping_add(wide(i64::from(n[l][j]), w[l][j]));
    }
    (square, inner)
}
/// k x, for a public k.
#[inline(always)]
pub(crate) fn times(k: u64, x: i128) -> i128 {
    (k as i128).wrapping_mul(x)
}
/// The sum of b[p] times a term over the second part, from the sums on row 0, on the scored rows and on the set.
#[inline(always)]
fn second(row: &Row, zero: i128, two: i128, set: i128) -> i128 {
    times(row.bw, zero).wrapping_add(times(row.ba, two)).wrapping_add(times(row.bb - row.ba, set))
}
/// E = 2^60 den^2 nu^2, from |W1|^2 and these three sums of squares.
#[inline(always)]
pub(crate) fn weigh(row: &Row, one: i128, zero: i128, two: i128, set: i128) -> i128 {
    times(row.b1, one).wrapping_add(second(row, zero, two, set))
}
/// e' = -2^61 den^2 theta, for the nonce (y, n) and the shift w.
pub(crate) fn power(row: &Row, y: &[SignedPoly], n: &[SignedPoly], w: &[Long], places: &Places) -> i128 {
    let (one, two, den) = (&w[..row.l1()], &w[row.l1()..], row.den());
    let (square, inner) = refined(n, two, places);
    let rest = second(row, along(&n[..1], &two[..1]), along(&n[1..], &two[1..]), inner);
    let linear = times(row.b1, along(y, one)).wrapping_add(rest);
    let energy = weigh(row, squares(one), squares(&two[..1]), squares(&two[1..]), square);
    let fixed = times(den * den, (row.lm as i128) << 45);
    times(den << 11, linear).wrapping_add(energy).wrapping_add(fixed)
}
/// 2^64 / d + 1, which divides each x with x d below 2^64 by d exactly.
pub(crate) fn inverse(d: u64) -> u128 {
    (1 << 64) / u128::from(d) + 1
}
/// x / d, rounded down.
#[inline(always)]
pub(crate) fn over(x: u64, inverse: u128) -> u64 {
    (u128::from(x).wrapping_mul(inverse) >> 64) as u64
}
/// x / d, rounded down, for a public d below 2^16, by long division in four words.
fn divided(x: u128, d: u64) -> u128 {
    let (inv, mut out, mut left) = (inverse(d), 0u128, 0u64);
    for step in 0..4u32 {
        let word = (left << 32) | u64::from((x >> (96 - 32 * step)) as u32);
        let whole = over(word, inv);
        left = word.wrapping_sub(whole.wrapping_mul(d));
        out = (out << 32) | u128::from(whole);
    }
    out
}
/// e = 2^20 ceil(e' / den^2) if e' is positive, and else 0, where Accept gives the same verdict. The quotient lies
/// below 2^106.
pub(crate) fn reduced(row: &Row, e: i128) -> i128 {
    let (odd, den) = (row.den() >> row.den().trailing_zeros(), row.den());
    let negative = black_box((e >> 127) as u128);
    let up = (e as u128 & !negative).wrapping_add(u128::from(den * den - 1));
    (divided(divided(up >> (2 * den.trailing_zeros()), odd), odd) << 20) as i128
}
/// e for a rest, a challenge and a nonce.
pub(crate) fn exponent(
    row: &Row,
    rest: &[Long],
    c: &Poly,
    y: &[SignedPoly],
    n: &[SignedPoly],
    places: &Places,
) -> i128 {
    reduced(row, power(row, y, n, &shift(c, rest).0, places))
}

/// den times the least integer at or above 20 sqrt(R).
fn reach(row: &Row, r: u64) -> i64 {
    (((400 * r - 1).isqrt() + 1) * row.den()) as i64
}
/// Negative if a coefficient passes the bound in size, for coefficients below 2^62 in size.
fn beyond(x: &[Long], bound: i64) -> i64 {
    let mut any = 0;
    for l in 0..x.len() {
        for j in 0..256 {
            any |= bound.wrapping_sub(x[l][j]) | bound.wrapping_add(x[l][j]);
        }
    }
    any
}
/// (E2), the range test. The result is still secret.
pub(crate) fn in_range(row: &Row, x: &[Long]) -> bool {
    let (one, two) = (&x[..row.l1()], &x[row.l1()..]);
    black_box((beyond(one, reach(row, row.x1)) | beyond(two, reach(row, row.x2))) >> 63) == 0
}

/// The number of coins below 2^96 that Accept takes at 0 < e < 2^87.
fn chance(e: u128) -> u128 {
    let less = (exp_down(e << 35, 11, 7) >> 31).wrapping_sub(1 << 24);
    less & mask((less >> 127) as u64 ^ 1)
}
/// Accept, on twelve bytes. The result is still secret.
pub(crate) fn accept(e: i128, bytes: &[u8]) -> bool {
    let sure = (e.wrapping_sub(1) as u128 >> 127) as u64;
    let inside = (e.wrapping_sub(1 << 87) as u128 >> 127) as u64 & !sure;
    let threshold = chance(e as u128 & mask(inside)) & mask(inside);
    (sure | (coin(bytes, 0).wrapping_sub(threshold) >> 127) as u64) == 1
}

#[cfg(feature = "trial-rows")]
pub mod units;
