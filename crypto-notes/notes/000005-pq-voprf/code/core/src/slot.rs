//! The map pi from Z[Y]/(Y^d + 1) to F_p and the lattice lift of an element of F_p.
use crate::fp::{reduce_cols, Fp, FpCtx};
use alloc::vec::Vec;
use sylvanite_ct::barrier64;

const M24: u64 = 0xff_ffff;

/// Tables for t, y0 and t' = p / t.
pub struct Slots<const L: usize> {
    pub t: Vec<i64>,
    /// y0^j * 2^87 and y0^j * 2^111.
    pub lo: Vec<Fp<L>>,
    pub hi: Vec<Fp<L>>,
    /// -2^47 times the sum of y0^j.
    pub off: Fp<L>,
    /// Limbs of t'_j * 2^128 mod p, not in Montgomery form.
    pub tq: Vec<Fp<L>>,
    /// -p^-1 mod 2^128.
    pub ninv: u128,
}

/// The value of v mod 2^128; L >= 5.
fn low128<const L: usize>(v: &[u32; L]) -> u128 {
    v[0] as u128
        + ((v[1] as u128) << 29)
        + ((v[2] as u128) << 58)
        + ((v[3] as u128) << 87)
        + (((v[4] & 0xfff) as u128) << 116)
}

/// -x^-1 mod 2^128 for odd x, by Newton iteration.
fn neg_inv128(x: u128) -> u128 {
    let mut y = 1u128;
    let mut i = 0;
    while i < 7 {
        y = y.wrapping_mul(2u128.wrapping_sub(x.wrapping_mul(y)));
        i += 1;
    }
    0u128.wrapping_sub(y)
}

/// a, a x, ..., a x^(n-1).
fn geometric<const L: usize>(ctx: &FpCtx<L>, a: &Fp<L>, x: &Fp<L>, n: usize) -> Vec<Fp<L>> {
    let mut r = alloc::vec![*a; n];
    let mut i = 1;
    while i < n {
        r[i] = ctx.mul(&r[i - 1], x);
        i += 1;
    }
    r
}

fn sum<const L: usize>(ctx: &FpCtx<L>, v: &[Fp<L>]) -> Fp<L> {
    let mut r = ctx.zero();
    let mut i = 0;
    while i < v.len() {
        r = ctx.add(&r, &v[i]);
        i += 1;
    }
    r
}

fn plain_all<const L: usize>(ctx: &FpCtx<L>, v: &mut Vec<Fp<L>>) {
    let mut i = 0;
    while i < v.len() {
        v[i] = Fp { v: ctx.plain(&v[i]) };
        i += 1;
    }
}

/// s += x * a + y * b, column by column.
#[inline(always)]
fn cols<const L: usize>(s: &mut [u64; L], x: u64, a: &[u32; L], y: u64, b: &[u32; L]) {
    let mut k = 0;
    while k < L {
        s[k] += x * a[k] as u64 + y * b[k] as u64;
        k += 1;
    }
}

/// s[i + j] += c * a[j] for j < n.
fn shift_add(s: &mut [i64], i: usize, c: i64, a: &[i64], n: usize) {
    let s = &mut s[i..i + n];
    let a = &a[..n];
    let mut j = 0;
    while j < n {
        s[j] += c * a[j];
        j += 1;
    }
}

/// t * a in Z[Y]/(Y^d + 1), d = t.len() = a.len(); t is public and |t|_1 * max |a_j| < 2^63.
pub fn mul_t(t: &[i64], a: &[i64]) -> Vec<i64> {
    let d = t.len();
    let mut s = alloc::vec![0i64; d];
    let mut i = 0;
    while i < d {
        if t[i] != 0 {
            shift_add(&mut s, i, t[i], a, d - i);
            shift_add(&mut s, 0, -t[i], &a[d - i..], i);
        }
        i += 1;
    }
    s
}

/// 2^32 k[j] plus the top 32 bits of c[j] read as a signed number.
fn fixed(c: &[u128], k: &[i64]) -> Vec<i64> {
    let n = c.len();
    let mut a = alloc::vec![0i64; n];
    let mut j = 0;
    while j < n {
        let h = (c[j] >> 96) as i64;
        let x = (k[j] - (h >> 31)) * 0x1_0000_0000 + h;
        a[j] = x;
        j += 1;
    }
    a
}

fn round32(s: &mut Vec<i64>) {
    let mut j = 0;
    while j < s.len() {
        s[j] = (s[j] + 0x8000_0000) >> 32;
        j += 1;
    }
}

impl<const L: usize> Slots<L> {
    /// d = t.len() <= 512; y0^d = -1; tp0 is the constant coefficient of t'.
    pub fn new(ctx: &FpCtx<L>, t: &[i64], y0: &Fp<L>, tp0: &Fp<L>) -> Slots<L> {
        let d = t.len();
        let lo = geometric(ctx, &ctx.from_wide(&[0, 1 << 23]), y0, d);
        let hi = geometric(ctx, &ctx.from_wide(&[0, 1 << 47]), y0, d);
        let off = ctx.neg(&sum(ctx, &geometric(ctx, &ctx.from_wide(&[1 << 47]), y0, d)));
        let yinv = ctx.neg(&ctx.pow_pub(y0, &[d as u64 - 1]));
        let mut tq = geometric(ctx, &ctx.mul(tp0, &ctx.from_wide(&[0, 0, 1])), &yinv, d);
        plain_all(ctx, &mut tq);
        Slots { t: t.to_vec(), lo, hi, off, tq, ninv: neg_inv128(low128(&ctx.p)) }
    }

    /// The sum of a[off + stride * j] * y0^j over j < d, for |a| < 2^47.
    pub fn pi(&self, ctx: &FpCtx<L>, a: &[i64], off: usize, stride: usize) -> Fp<L> {
        let mut s = [0u64; L];
        let mut j = 0;
        while j < self.lo.len() {
            let u = (a[off + stride * j] + 0x8000_0000_0000) as u64;
            cols(&mut s, u & M24, &self.lo[j].v, (u >> 24) & M24, &self.hi[j].v);
            j += 1;
        }
        ctx.add(&Fp { v: reduce_cols(ctx, &s) }, &self.off)
    }

    /// floor(2^128 ((mu t'_j) mod p) / p) for j < d. mu = 0 marks a dummy slot, and products of field elements by zero
    /// can take less time (Zen 4, Zen 5). They then use 1, and the last factor, a product of words, is zero.
    pub fn centre(&self, ctx: &FpCtx<L>, mu: &Fp<L>) -> Vec<u128> {
        let d = self.tq.len();
        let mut c = alloc::vec![0u128; d];
        let z = ctx.is_zero(mu);
        let x = ctx.select(z, &ctx.one, mu);
        let w = self.ninv & (barrier64(z) as u128).wrapping_sub(1);
        let mut j = 0;
        while j < d {
            c[j] = low128(&ctx.mul(&x, &self.tq[j]).v).wrapping_mul(w);
            j += 1;
        }
        c
    }

    /// t * (k + x - round(x)) for x = mu t' / p and c = centre(mu), rounding half up.
    /// |k_j| <= 2^16 and |t|_1 <= 2^14.
    pub fn lift_with(&self, c: &[u128], k: &[i64]) -> Vec<i64> {
        let mut s = mul_t(&self.t, &fixed(c, k));
        round32(&mut s);
        s
    }

    /// t * (x - round(x)) for x = mu t' / p.
    pub fn round_lift(&self, ctx: &FpCtx<L>, mu: &Fp<L>) -> Vec<i64> {
        self.lift_with(&self.centre(ctx, mu), &alloc::vec![0i64; self.tq.len()])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fixed_point_steps() {
        let top = |h: u32| (h as u128) << 96 | 12345;
        assert_eq!(fixed(&[top(5), top(u32::MAX), top(1 << 31)], &[3, 3, -2]), [(3 << 32) + 5, (3 << 32) - 1, (-2 << 32) - (1 << 31)]);
        let mut s = alloc::vec![(1 << 31) - 1, 1 << 31, -(1 << 31) - 1, -(1 << 31)];
        round32(&mut s);
        assert_eq!(s, [0, 1, -1, 0]);
    }

    #[test]
    fn products_wrap_with_a_sign() {
        assert_eq!(mul_t(&[2, 0, -1], &[1, 5, 7]), [2 + 5, 10 + 7, 14 - 1]);
    }
}
