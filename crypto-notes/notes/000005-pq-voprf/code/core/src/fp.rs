//! Arithmetic modulo an odd p with 2^64 < p < 2^(29 L - 2) on L limbs of 29 bits, L a multiple of 3, 6 <= L <= 30.
//! An Fp holds x * 2^(29 L) mod p, fully reduced. Branches depend on lengths, public exponents and the validity of an encoding only.
use crate::zq::inv32;
use alloc::vec::Vec;
use sylvanite_ct::{barrier32, public_bool, wasm_barrier64};

const M29: u64 = 0x1fff_ffff;

#[derive(Clone, Copy)]
pub struct Fp<const L: usize> {
    pub v: [u32; L],
}

#[derive(Clone, Copy)]
pub struct FpCtx<const L: usize> {
    pub p: [u32; L],
    /// -p^-1 mod 2^29.
    pub ninv: u64,
    /// The elements 1, 2^64 and 2^(29 L).
    pub one: Fp<L>,
    pub c64: Fp<L>,
    pub r: Fp<L>,
    /// p - 2 in 64-bit words; the first nwords are used.
    pub pm2: [u64; L],
    pub nwords: usize,
    /// Bytes in an encoded element.
    pub nbytes: usize,
}

/// v * m + a, for m, a <= 2^32 and a result below 2^(29 L).
fn mul_add<const L: usize>(v: &[u32; L], m: u64, a: u64) -> [u32; L] {
    let mut r = [0u32; L];
    let mut c = a;
    let mut i = 0;
    while i < L {
        let t = v[i] as u64 * m + c;
        r[i] = (t & M29) as u32;
        c = t >> 29;
        i += 1;
    }
    r
}

/// v >> 8.
fn shr8<const L: usize>(v: &[u32; L]) -> [u32; L] {
    let mut r = [0u32; L];
    let mut c = 0u32;
    let mut i = L;
    while i > 0 {
        i -= 1;
        r[i] = (v[i] >> 8) + (c << 21);
        c = v[i] & 0xff;
    }
    r
}

/// (a - b mod 2^(29 L), 1 if a < b else 0). Out of line, so that fp_mul of bench/ct passes on Zen 4 in the default build with AVX2.
#[inline(never)]
fn sub_borrow<const L: usize>(a: &[u32; L], b: &[u32; L]) -> ([u32; L], u32) {
    let mut r = [0u32; L];
    let mut c = 0u32;
    let mut i = 0;
    while i < L {
        let t = a[i] + 0x2000_0000 - b[i] - c;
        r[i] = t & 0x1fff_ffff;
        c = 1 - (t >> 29);
        i += 1;
    }
    (r, c)
}

/// a + b, for a sum below 2^(29 L).
fn add_limbs<const L: usize>(a: &[u32; L], b: &[u32; L]) -> [u32; L] {
    let mut r = [0u32; L];
    let mut c = 0u32;
    let mut i = 0;
    while i < L {
        let t = a[i] + b[i] + c;
        r[i] = t & 0x1fff_ffff;
        c = t >> 29;
        i += 1;
    }
    r
}

/// a if bit is 1, b if bit is 0.
#[inline(always)]
fn pick<const L: usize>(bit: u32, a: &[u32; L], b: &[u32; L]) -> [u32; L] {
    let m = 0u32.wrapping_sub(barrier32(bit));
    let mut r = [0u32; L];
    let mut i = 0;
    while i < L {
        r[i] = (a[i] & m) | (b[i] & !m);
        i += 1;
    }
    r
}

/// a mod p for a < 2p.
#[inline(always)]
pub fn csub<const L: usize>(p: &[u32; L], a: &[u32; L]) -> [u32; L] {
    let (d, c) = sub_borrow(a, p);
    pick(c, a, &d)
}

/// Limbs of the value of the columns t, which is below 2^(29 L).
#[inline(always)]
fn carry<const L: usize>(t: &[u64; L]) -> [u32; L] {
    let mut r = [0u32; L];
    let mut c = 0u64;
    let mut i = 0;
    while i < L {
        let s = t[i] + c;
        r[i] = (s & M29) as u32;
        c = s >> 29;
        i += 1;
    }
    r
}

/// Columns 3 .. L of t + x b + m p, moved down by three places; x and m have three limbs.
/// The barrier keeps wasm code scalar, which is faster there.
#[inline(always)]
fn shift<const L: usize>(t: &mut [u64; L], p: &[u32; L], b: &[u32; L], x: [u64; 3], m: [u64; 3]) {
    let mut j = 3;
    while j < L {
        let u = wasm_barrier64(t[j]) + x[0] * b[j] as u64 + m[0] * p[j] as u64;
        let v = u + x[1] * b[j - 1] as u64 + m[1] * p[j - 1] as u64;
        t[j - 3] = v + x[2] * b[j - 2] as u64 + m[2] * p[j - 2] as u64;
        j += 1;
    }
}

/// t <- (t + (x + y 2^29 + z 2^58) b + m p) / 2^87, with m < 2^87 chosen to make the division exact.
#[inline(always)]
fn step<const L: usize>(p: &[u32; L], ninv: u64, t: &mut [u64; L], x: u64, y: u64, z: u64, b: &[u32; L]) {
    let t0 = t[0] + x * b[0] as u64;
    let m = ((t0 & M29) * ninv) & M29;
    let c0 = (t0 + m * p[0] as u64) >> 29;
    let t1 = t[1] + c0 + x * b[1] as u64 + m * p[1] as u64 + y * b[0] as u64;
    let n = ((t1 & M29) * ninv) & M29;
    let c1 = (t1 + n * p[0] as u64) >> 29;
    let s2 = t[2] + c1 + x * b[2] as u64 + m * p[2] as u64 + y * b[1] as u64;
    let t2 = s2 + n * p[1] as u64 + z * b[0] as u64;
    let o = ((t2 & M29) * ninv) & M29;
    let c2 = (t2 + o * p[0] as u64) >> 29;
    shift(t, p, b, [x, y, z], [m, n, o]);
    let top = z * b[L - 2] as u64 + o * p[L - 2] as u64;
    t[L - 3] = top + y * b[L - 1] as u64 + n * p[L - 1] as u64;
    t[L - 2] = z * b[L - 1] as u64 + o * p[L - 1] as u64;
    t[L - 1] = 0;
    t[0] += c2;
}

/// a * b / 2^(29 L) mod p, below 2p, for a * b <= 2^(29 L) p.
fn mont_lazy<const L: usize>(p: &[u32; L], ninv: u64, a: &[u32; L], b: &[u32; L]) -> [u32; L] {
    sylvanite_ct::avx2! { _ =>
        let mut t = [0u64; L];
        let mut i = 0;
        while i < L {
            step(p, ninv, &mut t, a[i] as u64, a[i + 1] as u64, a[i + 2] as u64, b);
            i += 3;
        }
        carry(&t)
    }
}

/// a * b / 2^(29 L) mod p, for a < 2^(29 L) and b < p.
fn mont<const L: usize>(p: &[u32; L], ninv: u64, a: &[u32; L], b: &[u32; L]) -> [u32; L] {
    csub(p, &mont_lazy(p, ninv, a, b))
}

/// t / 2^87 mod p, for columns below 2^63 and t < 2^87 p.
pub fn reduce_cols<const L: usize>(ctx: &FpCtx<L>, t: &[u64; L]) -> [u32; L] {
    let mut s = *t;
    step(&ctx.p, ctx.ninv, &mut s, 0, 0, 0, &ctx.p);
    csub(&ctx.p, &carry(&s))
}

/// v * 2^k mod p for v < p.
fn double<const L: usize>(p: &[u32; L], v: &[u32; L], k: usize) -> [u32; L] {
    let mut r = *v;
    let mut i = 0;
    while i < k {
        r = csub(p, &add_limbs(&r, &r));
        i += 1;
    }
    r
}

fn word<const L: usize>(v: &[u32; L], w: u64) -> [u32; L] {
    mul_add(&mul_add(v, 1 << 32, w >> 32), 1 << 32, w & 0xffff_ffff)
}

/// The little-endian value of w, which is below 2^(29 L).
fn from_words_raw<const L: usize>(w: &[u64]) -> [u32; L] {
    let mut r = [0u32; L];
    let mut i = w.len();
    while i > 0 {
        i -= 1;
        r = word(&r, w[i]);
    }
    r
}

fn from_bytes_raw<const L: usize>(b: &[u8]) -> [u32; L] {
    let mut r = [0u32; L];
    let mut i = b.len();
    while i > 0 {
        i -= 1;
        r = mul_add(&r, 256, b[i] as u64);
    }
    r
}

fn copy_words<const L: usize>(w: &[u64]) -> [u64; L] {
    let mut r = [0u64; L];
    let mut i = 0;
    while i < w.len() {
        r[i] = w[i];
        i += 1;
    }
    r
}

impl<const L: usize> FpCtx<L> {
    /// p is given in little-endian words, at most L of them, and p mod 2^64 >= 2.
    /// Elements are encoded in nbytes bytes: p <= 2^(8 nbytes) <= 2^(29 L).
    pub fn new(p: &[u64], nbytes: usize) -> FpCtx<L> {
        let pl: [u32; L] = from_words_raw(p);
        let ninv = 0u64.wrapping_sub(inv32(pl[0] as u64)) & M29;
        let unit = mul_add(&[0u32; L], 1, 1);
        let one = double(&pl, &unit, 29 * L);
        let c64 = double(&pl, &one, 64);
        let r = double(&pl, &one, 29 * L);
        let mut pm2: [u64; L] = copy_words(p);
        pm2[0] -= 2;
        FpCtx { p: pl, ninv, one: Fp { v: one }, c64: Fp { v: c64 }, r: Fp { v: r }, pm2, nwords: p.len(), nbytes }
    }

    pub fn zero(&self) -> Fp<L> {
        Fp { v: [0u32; L] }
    }

    pub fn add(&self, a: &Fp<L>, b: &Fp<L>) -> Fp<L> {
        Fp { v: csub(&self.p, &add_limbs(&a.v, &b.v)) }
    }

    pub fn neg(&self, a: &Fp<L>) -> Fp<L> {
        let (d, _) = sub_borrow(&self.p, &a.v);
        Fp { v: csub(&self.p, &d) }
    }

    pub fn mul(&self, a: &Fp<L>, b: &Fp<L>) -> Fp<L> {
        Fp { v: mont(&self.p, self.ninv, &a.v, &b.v) }
    }

    pub fn sqr(&self, a: &Fp<L>) -> Fp<L> {
        self.mul(a, a)
    }

    /// a if bit is 1, b if bit is 0.
    pub fn select(&self, bit: u64, a: &Fp<L>, b: &Fp<L>) -> Fp<L> {
        Fp { v: pick(bit as u32, &a.v, &b.v) }
    }

    /// 1 if a = b, else 0.
    pub fn eq(&self, a: &Fp<L>, b: &Fp<L>) -> u64 {
        let (_, x) = sub_borrow(&a.v, &b.v);
        let (_, y) = sub_borrow(&b.v, &a.v);
        (1 - x - y) as u64
    }

    /// 1 if a = 0, else 0.
    pub fn is_zero(&self, a: &Fp<L>) -> u64 {
        self.eq(a, &self.zero())
    }

    /// The limbs of the representative of a in [0, p).
    pub fn plain(&self, a: &Fp<L>) -> [u32; L] {
        mont(&self.p, self.ninv, &a.v, &mul_add(&[0u32; L], 1, 1))
    }

    /// The little-endian value of w, of any length, mod p.
    pub fn from_wide(&self, w: &[u64]) -> Fp<L> {
        let mut r = [0u32; L];
        let mut i = w.len();
        while i > 0 {
            i -= 1;
            let h = mont(&self.p, self.ninv, &r, &self.c64.v);
            r = csub(&self.p, &add_limbs(&h, &word(&[0u32; L], w[i])));
        }
        Fp { v: mont(&self.p, self.ninv, &r, &self.r.v) }
    }

    /// The element with little-endian encoding b; None unless b has nbytes bytes and its value is below p.
    pub fn from_bytes(&self, b: &[u8]) -> Option<Fp<L>> {
        if b.len() != self.nbytes {
            return None;
        }
        let v: [u32; L] = from_bytes_raw(b);
        let (_, c) = sub_borrow(&v, &self.p);
        // Whether the encoding is valid is public: the caller reports it.
        if public_bool(c == 0) {
            return None;
        }
        Some(Fp { v: mont(&self.p, self.ninv, &v, &self.r.v) })
    }

    /// The little-endian encoding of a in nbytes bytes.
    pub fn to_bytes(&self, a: &Fp<L>) -> Vec<u8> {
        let mut v = self.plain(a);
        let mut r = alloc::vec![0u8; self.nbytes];
        let mut i = 0;
        while i < self.nbytes {
            r[i] = (v[0] & 0xff) as u8;
            v = shr8(&v);
            i += 1;
        }
        r
    }

    /// The product of values below 2p, below 2p.
    fn mul_lazy(&self, a: &Fp<L>, b: &Fp<L>) -> Fp<L> {
        Fp { v: mont_lazy(&self.p, self.ninv, &a.v, &b.v) }
    }

    fn sqr_lazy(&self, a: &Fp<L>) -> Fp<L> {
        self.mul_lazy(a, a)
    }

    fn table(&self, x: &Fp<L>) -> [Fp<L>; 16] {
        let mut t = [self.one; 16];
        let mut i = 1;
        while i < 16 {
            t[i] = self.mul(&t[i - 1], x);
            i += 1;
        }
        t
    }

    /// r^(2^64) * x^w for t[i] = x^i. fresh says that r = 1; the second result says so of the first. r and the result are below 2p.
    fn pow_word(&self, t: &[Fp<L>; 16], r: &Fp<L>, fresh: bool, w: u64) -> (Fp<L>, bool) {
        let mut r = *r;
        let mut fresh = fresh;
        let mut s = 64u32;
        while s > 0 {
            s -= 4;
            if !fresh {
                r = self.sqr_lazy(&self.sqr_lazy(&self.sqr_lazy(&self.sqr_lazy(&r))));
            }
            let n = ((w >> s) & 15) as usize;
            if n != 0 {
                r = self.mul_lazy(&r, &t[n]);
                fresh = false;
            }
        }
        (r, fresh)
    }

    /// x^e for a public exponent e in little-endian words.
    pub fn pow_pub(&self, x: &Fp<L>, e: &[u64]) -> Fp<L> {
        let t = self.table(x);
        let mut r = self.one;
        let mut fresh = true;
        let mut i = e.len();
        while i > 0 {
            i -= 1;
            let (a, f) = self.pow_word(&t, &r, fresh, e[i]);
            r = a;
            fresh = f;
        }
        Fp { v: csub(&self.p, &r.v) }
    }

    /// x^(p-2): the inverse of x when p is prime, and 0 for x = 0.
    pub fn inv(&self, x: &Fp<L>) -> Fp<L> {
        self.pow_pub(x, &self.pm2[..self.nwords])
    }

    /// The product of z[i]^(2^i).
    pub fn fold(&self, z: &[Fp<L>]) -> Fp<L> {
        let mut r = self.one;
        let mut i = z.len();
        while i > 0 {
            i -= 1;
            r = self.mul(&self.sqr(&r), &z[i]);
        }
        r
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shift_by_a_byte() {
        assert_eq!(shr8(&[0x1234, 0xff, 0, 0, 1, 0x100]), [0xff << 21 | 0x12, 0, 0, 1 << 21, 0, 1]);
    }

    /// The modulus 2^694 - 1 is the widest for 24 limbs.
    #[test]
    fn table_holds_reduced_powers() {
        let mut p = [u64::MAX; 11];
        p[10] >>= 10;
        let f = FpCtx::<24>::new(&p, 87);
        for i in 2..40u64 {
            let x = f.from_wide(&[i.wrapping_mul(0x9e37_79b9_7f4a_7c15); 11]);
            let mut p = f.one;
            for t in f.table(&x) {
                assert_eq!(t.v, p.v);
                p = f.mul(&p, &x);
            }
        }
    }
}
