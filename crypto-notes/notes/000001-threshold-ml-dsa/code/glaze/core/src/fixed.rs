//! Fixed-point arithmetic in i128, with 64 bits after the point unless a call says otherwise: products and quotients
//! with 256-bit intermediates, and square roots. Every function is a fixed integer program, so two builds give the same
//! bits, and takes the same steps on every input, with no branch, index or division on a value.
use core::hint::black_box;

/// Bits after the point.
pub const FRAC: u32 = 64;
/// One, in fixed point.
pub const ONE: i128 = 1 << FRAC;
/// ln 2 in fixed point: floor(ln 2 * 2^64) + rounding.
pub const LN2: i128 = 12786308645202655660;

/// The product of two unsigned 128-bit values, as (high, low) words of 128 bits.
pub fn wide_mul(a: u128, b: u128) -> (u128, u128) {
    let (a0, a1) = (a as u64 as u128, a >> 64);
    let (b0, b1) = (b as u64 as u128, b >> 64);
    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;
    let mid = (p00 >> 64) + (p01 as u64 as u128) + (p10 as u64 as u128);
    let low = (p00 as u64 as u128) | (mid << 64);
    let high = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    (high, low)
}

/// All ones if the bit is set, else zero. The bit passes through black_box, a best-effort barrier that keeps the
/// compiler from turning the mask back into a branch.
pub(crate) fn mask(bit: bool) -> u128 {
    0u128.wrapping_sub(black_box(bit as u64) as u128)
}

/// The magnitude of x, and its sign as a mask.
fn split(x: i128) -> (u128, u128) {
    let s = mask(x < 0);
    ((x as u128 ^ s).wrapping_sub(s), s)
}

/// Applies a sign, given as a mask, to a magnitude that is below 2^127.
fn join(m: u128, s: u128) -> i128 {
    debug_assert!(m < 1 << 127);
    (m ^ s).wrapping_sub(s) as i128
}

/// a * b, for a product below 2^127 in magnitude, which each caller shows and tests assert. The checked product of the
/// language can take a shorter path when its operands fit 64 bits, and that jump shows their size.
#[inline]
pub fn times(a: i128, b: i128) -> i128 {
    debug_assert!(a.checked_mul(b).is_some());
    a.wrapping_mul(b)
}

/// The larger of a and b.
pub fn larger(a: i128, b: i128) -> i128 {
    let m = mask(a < b) as i128;
    (a & !m) | (b & m)
}

/// a * b / 2^64, rounded to the nearest, for a product below 2^127 in magnitude after the shift.
pub fn mul(a: i128, b: i128) -> i128 {
    let (ma, na) = split(a);
    let (mb, nb) = split(b);
    let (hi, lo) = wide_mul(ma, mb);
    let (lo, carry) = lo.overflowing_add(1 << 63);
    let hi = hi + carry as u128;
    join((hi << 64) | (lo >> 64), na ^ nb)
}

/// a * b / 2^s for 64 <= s < 128, rounded to the nearest.
pub fn mul_shift(a: i128, b: i128, s: u32) -> i128 {
    debug_assert!(s >> 6 == 1);
    let (ma, na) = split(a);
    let (mb, nb) = split(b);
    let (hi, lo) = wide_mul(ma, mb);
    let (lo, carry) = lo.overflowing_add(1 << (s - 1));
    let hi = hi + carry as u128;
    join((hi << (128 - s)) | (lo >> s), na ^ nb)
}

/// The quotient of the 256-bit value (hi, lo) by d, with the quotient below 2^128, truncated.
pub fn wide_div(hi: u128, lo: u128, d: u128) -> u128 {
    debug_assert!(d != 0 && hi < d);
    let (mut r, mut q) = (hi, 0u128);
    for i in (0..128).rev() {
        let top = r >> 127 == 1;
        r = (r << 1) | ((lo >> i) & 1);
        // Take d away when the remainder, with the bit that left it, reaches d.
        let take = mask(top | !r.overflowing_sub(d).1);
        r = r.wrapping_sub(d & take);
        q = (q << 1) | (take & 1);
    }
    q
}

/// a * 2^64 / b, truncated toward zero. The quotient must be below 2^127 in magnitude.
pub fn div(a: i128, b: i128) -> i128 {
    let (ma, na) = split(a);
    let (mb, nb) = split(b);
    join(wide_div(ma >> 64, ma << 64, mb), na ^ nb)
}

/// a * c / d, truncated toward zero, with a 256-bit intermediate. The quotient must be below 2^127 in magnitude.
pub fn mul_div(a: i128, c: i128, d: i128) -> i128 {
    let (ma, na) = split(a);
    let (mc, nc) = split(c);
    let (md, nd) = split(d);
    let (hi, lo) = wide_mul(ma, mc);
    join(wide_div(hi, lo, md), na ^ nc ^ nd)
}

/// The integer square root of the 256-bit value (hi, lo): the largest r with r^2 <= it.
pub fn isqrt_wide(hi: u128, lo: u128) -> u128 {
    let mut r = 0u128;
    for i in (0..128).rev() {
        let t = r | (1u128 << i);
        let (th, tl) = wide_mul(t, t);
        // Keep the bit unless (hi, lo) - t^2 borrows.
        let low = lo.overflowing_sub(tl).1;
        let (left, high) = hi.overflowing_sub(th);
        let over = high | left.overflowing_sub(low as u128).1;
        r |= (1u128 << i) & mask(!over);
    }
    r
}

/// The integer square root of x.
pub fn isqrt(x: u128) -> u128 {
    isqrt_wide(0, x)
}

/// The square root of a non-negative fixed-point value, truncated.
pub fn sqrt(x: i128) -> i128 {
    debug_assert!(x >= 0);
    let m = x as u128;
    isqrt_wide(m >> 64, m << 64) as i128
}

/// The Euclidean norm of v, with 32 more bits after the point than v, truncated. It must be below 2^96 as an integer.
pub fn norm(v: &[i128]) -> u128 {
    let (mut hi, mut lo) = (0u128, 0u128);
    for i in 0..v.len() {
        let (m, _) = split(v[i]);
        let (h, l) = wide_mul(m, m);
        let (sum, carry) = lo.overflowing_add(l);
        lo = sum;
        hi += h + carry as u128;
    }
    debug_assert!(hi >> 64 == 0);
    isqrt_wide((hi << 64) | (lo >> 64), lo << 64)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn f(x: i128) -> f64 {
        x as f64 / ONE as f64
    }

    fn q(x: f64) -> i128 {
        (x * ONE as f64) as i128
    }

    #[test]
    fn roots_match_floats() {
        assert!((f(LN2) - core::f64::consts::LN_2).abs() < 1e-15);
        for &x in &[1e-6f64, 0.001, 0.3, 1.0, 1.5, 2.0, 7.25, 1e6] {
            assert!((f(sqrt(q(x))) - x.sqrt()).abs() < 1e-9 * x.sqrt().max(1.0), "sqrt {x}");
        }
        assert_eq!(norm(&[3 << 90, -4 << 90]), 5 << 122);
        assert_eq!(norm(&[1, -1]), 6_074_000_999);
    }

    #[test]
    fn products_and_quotients() {
        let a = q(3.75);
        let b = q(-2.5);
        assert_eq!(mul(a, b), q(-9.375));
        assert_eq!(div(q(-9.375), b), a);
        assert_eq!(isqrt(1 << 100), 1 << 50);
        assert_eq!(isqrt((1 << 100) - 1), (1 << 50) - 1);
        assert_eq!(mul_div(q(6.0), q(4.0), q(8.0)), q(3.0));
    }

    /// (hi, lo) + x, for a sum below 2^256.
    fn plus(hi: u128, lo: u128, x: u128) -> (u128, u128) {
        let (lo, carry) = lo.overflowing_add(x);
        (hi + carry as u128, lo)
    }

    /// Roots and quotients are exact at their edges, for values of every length: r^2 - 1, r^2 and r^2 + 2 r, and q d,
    /// q d + d - 1 with divisors up to 2^128 - 1, where the remainder takes 129 bits.
    #[test]
    fn roots_and_quotients_are_exact() {
        let mut d = crate::draw::Draw::new("glaze/test", &[b"fixed"]);
        let mut wide = |bits: u32| ((d.u64() as u128) << 64 | d.u64() as u128 | 1 << 127) >> (128 - bits);
        for bits in 1..=128 {
            for other in [1, 37, 64, 65, 127, 128] {
                let (r, x) = (wide(bits), wide(other));
                let (hi, lo) = wide_mul(r, r);
                let below = (hi - (lo == 0) as u128, lo.wrapping_sub(1));
                let (h1, l1) = plus(hi, lo, r);
                let top = plus(h1, l1, r);
                assert_eq!(isqrt_wide(below.0, below.1), r - 1);
                assert_eq!((isqrt_wide(hi, lo), isqrt_wide(top.0, top.1)), (r, r));
                let (hi, lo) = wide_mul(r, x);
                let last = plus(hi, lo, x - 1);
                assert_eq!((wide_div(hi, lo, x), wide_div(last.0, last.1, x)), (r, r));
            }
        }
        assert_eq!(isqrt_wide(u128::MAX, u128::MAX), u128::MAX);
        for (a, b) in [(7i128, 3i128), (-7, 3), (7, -3), (-7, -3), (0, -3)] {
            assert_eq!((mul(a << 64, b), mul_shift(a << 70, b, 70)), (a * b, a * b));
            assert_eq!((div(a, b << 64), mul_div(a, -5, b)), (a / b, a * -5 / b));
        }
    }
}
