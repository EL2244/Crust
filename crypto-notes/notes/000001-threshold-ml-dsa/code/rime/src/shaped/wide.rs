//! Integers in constant time for shaped nonces: a product of two i128 in 256 bits, floor division by a public divisor,
//! and negacyclic products of polynomials over the integers.
use core::hint::black_box;

/// A signed integer of 256 bits, as a high and a low half.
#[derive(Clone, Copy, Default)]
pub(crate) struct I256 {
    hi: i128,
    lo: u128,
}

const HALF: u128 = (1 << 64) - 1;

/// All ones if x is negative, else zero.
fn sign(x: i128) -> u128 {
    (x >> 127) as u128
}
/// |x| as a signed value, with no branch.
pub(crate) fn abs(x: i128) -> i128 {
    let s = x >> 127;
    (x ^ s) - s
}
/// Bit b of x, counted from the top, for a public b below 128, with shifts of 64 bits alone.
fn top_bit(x: u128, b: usize) -> u128 {
    let word = if b < 64 { (x >> 64) as u64 } else { x as u64 };
    u128::from((word >> (63 - b % 64)) & 1)
}
/// |x|, for x above i128::MIN.
fn magnitude(x: i128) -> u128 {
    let s = sign(x);
    (x as u128 ^ s).wrapping_sub(s)
}
/// The 256-bit product of two unsigned 128-bit integers.
fn mul_u(a: u128, b: u128) -> (u128, u128) {
    let (a0, a1, b0, b1) = (a & HALF, a >> 64, b & HALF, b >> 64);
    let (p00, p01, p10, p11) = (a0 * b0, a0 * b1, a1 * b0, a1 * b1);
    let mid = (p00 >> 64) + (p01 & HALF) + (p10 & HALF);
    ((p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64)), (p00 & HALF) | (mid << 64))
}

impl I256 {
    #[cfg(test)]
    pub(crate) fn of(x: i128) -> Self {
        Self { hi: sign(x) as i128, lo: x as u128 }
    }
    /// a b, for a and b above i128::MIN.
    pub(crate) fn mul(a: i128, b: i128) -> Self {
        let (hi, lo) = mul_u(magnitude(a), magnitude(b));
        let s = sign(a) ^ sign(b);
        // Negation where s is all ones: the complement plus one.
        let lo2 = (lo ^ s).wrapping_sub(s);
        let carry = u128::from((lo ^ s) == s) & s & 1;
        Self { hi: ((hi ^ s).wrapping_add(carry)) as i128, lo: lo2 }
    }
    pub(crate) fn add(self, b: Self) -> Self {
        let (lo, carry) = self.lo.overflowing_add(b.lo);
        Self { hi: self.hi.wrapping_add(b.hi).wrapping_add(i128::from(carry)), lo }
    }
    pub(crate) fn high(self) -> i128 {
        self.hi
    }
    pub(crate) fn low(self) -> u128 {
        self.lo
    }
    /// self >> n, rounded down, for 0 < n < 128, where the result fits in an i128.
    pub(crate) fn shr(self, n: u32) -> i128 {
        ((self.hi << (128 - n)) as u128 | (self.lo >> n)) as i128
    }
}

/// A public divisor from 1 to 2^126, with its reciprocal, so that a division takes products alone.
pub(crate) struct By {
    d: u128,
    inverse: u128,
}
impl By {
    pub(crate) fn new(d: u128) -> Self {
        Self { d, inverse: u128::MAX / d }
    }
    /// x // d, rounded down, for x above i128::MIN. The first quotient falls short by at most 1, since the reciprocal
    /// errs by at most 1 and |x| < 2^127.
    pub(crate) fn div(&self, x: i128) -> i128 {
        let (s, m) = (sign(x), magnitude(x));
        let q = mul_u(m, self.inverse).0;
        let r = m.wrapping_sub(q.wrapping_mul(self.d));
        let more = black_box(!sign((r as i128).wrapping_sub(self.d as i128)));
        let (q, r) = (q.wrapping_add(more & 1), r.wrapping_sub(self.d & more));
        // Below zero, a remainder rounds the quotient away from zero.
        let up = s & sign((r as i128).wrapping_neg()) & 1;
        ((q.wrapping_add(up) ^ s).wrapping_sub(s)) as i128
    }
}
/// x // d for one division.
pub(crate) fn div(x: i128, d: u128) -> i128 {
    By::new(d).div(x)
}

/// x // d, rounded down, for x of 256 bits and a public 0 < d < 2^126, where the quotient fits in an i128.
pub(crate) fn div_256(x: I256, d: u128) -> i128 {
    let s = sign(x.hi);
    // |x| as two halves: the complement plus one where x is negative.
    let lo = (x.lo ^ s).wrapping_sub(s);
    let carry = u128::from((x.lo ^ s) == s) & s & 1;
    let hi = ((x.hi as u128) ^ s).wrapping_add(carry);
    let (mut q, mut r) = (0u128, 0u128);
    for bit in 0..256 {
        let next = if bit < 128 { top_bit(hi, bit) } else { top_bit(lo, bit - 128) };
        r = (r << 1) | next;
        let take = black_box(!sign((r as i128).wrapping_sub(d as i128)));
        r = r.wrapping_sub(d & take);
        q = (q << 1) | (take & 1);
    }
    let up = s & sign(-(r as i128)) & 1;
    let q = q + up;
    ((q ^ s).wrapping_sub(s)) as i128
}

/// Public integers of 320 bits, little end first, for the table of the test.
type Big = [u64; 5];
fn big_div(x: &Big, d: u128) -> (Big, bool) {
    let (mut q, mut r) = ([0u64; 5], 0u128);
    for w in (0..5).rev() {
        for b in (0..64).rev() {
            let top = r >> 127;
            r = (r << 1) | u128::from((x[w] >> b) & 1);
            if top == 1 || r >= d {
                r = r.wrapping_sub(d);
                q[w] |= 1 << b;
            }
        }
    }
    (q, r != 0)
}
fn big_add(x: &Big, y: &Big) -> Big {
    let (mut out, mut carry) = ([0u64; 5], 0u128);
    for w in 0..5 {
        let s = u128::from(x[w]) + u128::from(y[w]) + carry;
        out[w] = s as u64;
        carry = s >> 64;
    }
    out
}
fn big_sub(x: &Big, y: &Big) -> Big {
    let (mut out, mut borrow) = ([0u64; 5], 0i128);
    for w in 0..5 {
        let s = i128::from(x[w]) - i128::from(y[w]) - borrow;
        out[w] = s as u64;
        borrow = i128::from(s < 0);
    }
    out
}
/// x x >> 256, for x below 2^257.
fn big_square(x: &Big) -> Big {
    let mut full = [0u128; 11];
    for i in 0..5 {
        for j in 0..5 {
            let p = u128::from(x[i]) * u128::from(x[j]);
            full[i + j] += p & ((1 << 64) - 1);
            full[i + j + 1] += p >> 64;
        }
    }
    let mut words = [0u64; 11];
    let mut carry = 0u128;
    for k in 0..11 {
        let s = full[k] + carry;
        words[k] = s as u64;
        carry = s >> 64;
    }
    [words[4], words[5], words[6], words[7], words[8]]
}
/// Entry j is about 2^64 exp(-2^j / z), rounded down: 2^256 exp(-1 / z) by eight terms of its series, less 32, then
/// squared j times, each in units of 2^-256.
pub(crate) fn powers(z: u128) -> [u64; 70] {
    let one: Big = [0, 0, 0, 0, 1];
    let (mut p, mut u) = (one, one);
    for i in 1..9u128 {
        // u = -u // (z i): a ceiling where u was positive, and a floor where it was negative.
        let (q, rest) = big_div(&u, z * i);
        if i % 2 == 1 {
            u = if rest { big_add(&q, &[1, 0, 0, 0, 0]) } else { q };
            p = big_sub(&p, &u);
        } else {
            u = q;
            p = big_add(&p, &u);
        }
    }
    p = big_sub(&p, &[32, 0, 0, 0, 0]);
    let mut out = [0u64; 70];
    for j in 0..70 {
        out[j] = p[3];
        p = big_square(&p);
    }
    out
}

/// The negacyclic product of two polynomials over the integers, where each sum stays within an i128.
pub(crate) fn times(a: &[i128; 256], b: &[i128; 256]) -> [i128; 256] {
    let mut out = [0i128; 256];
    for i in 0..256 {
        for j in 0..256 - i {
            out[i + j] += a[i] * b[j];
        }
        for j in 256 - i..256 {
            out[i + j - 256] -= a[i] * b[j];
        }
    }
    out
}
/// -b, then b: the 256 values from place 256 - i on are the coefficients of X^i b.
fn unrolled(b: &[i32; 256]) -> [i32; 512] {
    let mut out = [0i32; 512];
    for j in 0..256 {
        out[j] = b[j].wrapping_neg();
        out[256 + j] = b[j];
    }
    out
}
/// The same where each sum stays within an i32.
pub(crate) fn times_32(a: &[i32; 256], b: &[i32; 256]) -> [i32; 256] {
    let (ext, mut out) = (unrolled(b), [0i32; 256]);
    for i in 0..256 {
        let window = &ext[256 - i..512 - i];
        for k in 0..256 {
            out[k] = out[k].wrapping_add(a[i].wrapping_mul(window[k]));
        }
    }
    out
}
/// The same where each value lies within an i64 and each sum within an i128.
pub(crate) fn times_64(a: &[i128; 256], b: &[i128; 256]) -> [i128; 256] {
    let mut out = [0i128; 256];
    for i in 0..256 {
        let x = i128::from(a[i] as i64);
        for j in 0..256 - i {
            out[i + j] = out[i + j].wrapping_add(x.wrapping_mul(i128::from(b[j] as i64)));
        }
        for j in 256 - i..256 {
            out[i + j - 256] = out[i + j - 256].wrapping_sub(x.wrapping_mul(i128::from(b[j] as i64)));
        }
    }
    out
}
/// Coefficients 0 to 127 of the negacyclic product in 256 bits, shifted down by n, where each fits in an i128.
pub(crate) fn times_shr(a: &[i128; 256], b: &[i128; 256], n: u32) -> [i128; 256] {
    let mut out = [0i128; 256];
    for k in 0..128 {
        let mut sum = I256::default();
        for i in 0..k + 1 {
            sum = sum.add(I256::mul(a[i], b[k - i]));
        }
        for i in k + 1..256 {
            sum = sum.add(I256::mul(-a[i], b[256 + k - i]));
        }
        out[k] = sum.shr(n);
    }
    out
}
/// The inner product in 256 bits, shifted down by n.
pub(crate) fn dot_shr(a: &[i128; 256], b: &[i128; 256], n: u32) -> i128 {
    let mut sum = I256::default();
    for i in 0..256 {
        sum = sum.add(I256::mul(a[i], b[i]));
    }
    sum.shr(n)
}
/// The inner product, where it fits in an i128.
pub(crate) fn dot(a: &[i128; 256], b: &[i128; 256]) -> i128 {
    let mut sum = 0;
    for i in 0..256 {
        sum += a[i] * b[i];
    }
    sum
}
/// The polynomial that keeps coefficients 0 to 127 of x, sets 128 to zero, and 256 - j to -x[j].
pub(crate) fn sym(x: &[i128; 256]) -> [i128; 256] {
    let mut out = [0i128; 256];
    out[0] = x[0];
    for j in 1..128 {
        out[j] = x[j];
        out[256 - j] = -x[j];
    }
    out
}
/// c(X^-1).
pub(crate) fn conj(c: &[i32; 256]) -> [i32; 256] {
    let mut out = [0i32; 256];
    out[0] = c[0];
    for j in 1..256 {
        out[j] = c[256 - j].wrapping_neg();
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn products_and_divisions_meet_their_plain_forms() {
        let xs = [
            0i128,
            1,
            -1,
            7,
            -7,
            (1 << 62) + 5,
            -(1 << 62) + 3,
            1 << 100,
            -(1 << 100) - 1,
            (1 << 125) + 12345,
        ];
        for &a in &xs {
            for &b in &[1i128, -1, 3, -(1 << 60) - 5] {
                if a.unsigned_abs() < 1 << 64 {
                    for n in [1u32, 40, 63] {
                        assert_eq!(I256::mul(a, b).shr(n), (a * b) >> n, "{a} {b} {n}");
                    }
                }
            }
            for d in [1u128, 2, 3, 7, 255, 1 << 40, (1 << 90) + 1] {
                assert_eq!(div(a, d), a.div_euclid(d as i128), "{a} {d}");
            }
        }
        // Multiples of a divisor and their neighbours, up to the ends of the range.
        for d in [1i128, 2, 6, 9, 14, 336_300, 384_307_200_000, (1 << 126) - 1, 1 << 126] {
            for q in [0, 1, 2, 1000, (1 << 40) + 7, i128::MAX / d - 1, i128::MAX / d] {
                let Some(x) = q.checked_mul(d) else { continue };
                for x in [x - 1, x, x.saturating_add(1), -x + 1, -x, (-x - 1).max(i128::MIN + 1)] {
                    assert_eq!(div(x, d as u128), x.div_euclid(d), "{x} {d}");
                }
            }
        }
        assert_eq!(I256::mul(1 << 100, 1 << 100).shr(100), 1 << 100);
        assert_eq!(I256::mul(-(1 << 100) - 1, 1 << 100).shr(100), -(1 << 100) - 1);
        assert_eq!(I256::mul(-(1 << 100) - 1, -(1 << 100)).shr(101), 1 << 99);
        assert_eq!(I256::mul(3, -(1 << 126)).add(I256::of(1 << 126)).shr(1), -(1 << 126));
        assert_eq!(div_256(I256::mul(-(1 << 100) - 1, 1 << 60), 1 << 60), -(1 << 100) - 1);
        assert_eq!(
            div_256(I256::mul(-(1 << 100) - 1, 1 << 60), 3 << 60),
            (-(1i128 << 100) - 1).div_euclid(3)
        );
    }
}
