//! Arithmetic modulo q, for odd 2^27 < q < 2^32 and for q = c * 2^32 + 1 < 2^48.
//! Elements are u64 below q unless a comment says otherwise. Past the setup, only 32 x 32 -> 64 products are used.
//! Branches depend on q, lengths and public exponents only.
use alloc::vec::Vec;
use sylvanite_ct::{if_top_bit64, wasm_barrier64};

const M32: u64 = 0xffff_ffff;
const M26: u64 = 0x3ff_ffff;
const M24: u64 = 0xff_ffff;

/// A prepared multiplier for w: a = w * 2^32 and b = w * 2^58, mod q.
#[derive(Clone, Copy)]
pub struct Tw {
    pub a: u64,
    pub b: u64,
}

/// The modulus and constants derived from it.
#[derive(Clone, Copy)]
pub struct Zq {
    pub q: u64,
    /// Bit length of q.
    pub bits: u32,
    /// q < 2^32.
    pub small: bool,
    /// q >> 32.
    pub c: u64,
    /// q^-1 mod 2^32.
    pub qi: u64,
    /// floor(2^(bits + 10) / q).
    pub mu: u64,
    /// Multipliers for 2^24, 2^32, 2^58 and 2^64.
    pub t24: Tw,
    pub t32: Tw,
    pub t58: Tw,
    pub t64: Tw,
}

/// 2^k mod q.
fn pow2(q: u64, k: u32) -> u64 {
    let mut r = 1;
    let mut i = 0;
    while i < k {
        r = (2 * r) % q;
        i += 1;
    }
    r
}

fn tw2(q: u64, k: u32) -> Tw {
    Tw { a: pow2(q, k + 32), b: pow2(q, k + 58) }
}

/// q^-1 mod 2^32 for odd q, by Newton iteration.
pub fn inv32(q: u64) -> u64 {
    let mut x = 1u64;
    let mut i = 0;
    while i < 5 {
        x = x.wrapping_mul(2u64.wrapping_sub(q.wrapping_mul(x))) & M32;
        i += 1;
    }
    x
}

fn bitlen(q: u64) -> u32 {
    let mut b = 0;
    let mut x = q;
    while x > 0 {
        x >>= 1;
        b += 1;
    }
    b
}

/// x mod q for x < 2q and q < 2^63.
#[inline(always)]
pub fn csub(q: u64, x: u64) -> u64 {
    let t = x.wrapping_sub(q);
    t.wrapping_add(if_top_bit64(t, q))
}

impl Zq {
    pub fn new(q: u64) -> Zq {
        let bits = bitlen(q);
        Zq {
            q,
            bits,
            small: q >> 32 == 0,
            c: q >> 32,
            qi: inv32(q),
            mu: (1u64 << (bits + 10)) / q,
            t24: tw2(q, 24),
            t32: tw2(q, 32),
            t58: tw2(q, 58),
            t64: tw2(q, 64),
        }
    }

    #[inline(always)]
    pub fn add(&self, a: u64, b: u64) -> u64 {
        csub(self.q, a + b)
    }

    #[inline(always)]
    pub fn sub(&self, a: u64, b: u64) -> u64 {
        csub(self.q, a + self.q - b)
    }

    #[inline(always)]
    pub fn neg(&self, a: u64) -> u64 {
        csub(self.q, self.q - a)
    }

    /// t * 2^-32 mod q for any t; the result is at most q + (t >> 32).
    #[inline(always)]
    pub fn redc(&self, t: u64) -> u64 {
        if self.small {
            let m = ((t & M32) * (self.qi & M32)) & M32;
            (t >> 32) + self.q - ((m * (self.q & M32)) >> 32)
        } else {
            (t >> 32) + self.q - (t & M32) * (self.c & M32)
        }
    }

    /// w * x mod q for x < 2^53; the result is below 2q.
    #[inline(always)]
    pub fn mul_lazy(&self, w: Tw, x: u64) -> u64 {
        // wasm's vector multiplication is slower than the scalar one; the barrier keeps this scalar.
        let x0 = wasm_barrier64(x & M26);
        let x1 = (x >> 26) & M32;
        let lo = x0 * (w.a & M32) + x1 * (w.b & M32);
        if self.small {
            self.redc(lo)
        } else {
            self.redc(lo) + x0 * (w.a >> 32) + x1 * (w.b >> 32)
        }
    }

    /// w * x mod q for x < 2^53.
    #[inline(always)]
    pub fn mul_tw(&self, w: Tw, x: u64) -> u64 {
        csub(self.q, self.mul_lazy(w, x))
    }

    /// The prepared multiplier for w < 2^53.
    #[inline(always)]
    pub fn tw(&self, w: u64) -> Tw {
        Tw { a: self.mul_tw(self.t32, w), b: self.mul_tw(self.t58, w) }
    }

    /// x mod q up to one multiple of q, for x < 32q; the result is below 2q.
    #[inline(always)]
    pub fn trim(&self, x: u64) -> u64 {
        let k = ((((x >> (self.bits - 8)) & M32) * (self.mu & M32)) >> 18) & M32;
        if self.small {
            x - k * (self.q & M32)
        } else {
            x - k - ((k * ((self.q >> 16) & M32)) << 16)
        }
    }

    /// x mod q for any x.
    #[inline(always)]
    pub fn reduce(&self, x: u64) -> u64 {
        self.mul_tw(self.t32, self.redc(x))
    }

    /// x mod q for any signed x.
    #[inline(always)]
    pub fn from_i64(&self, x: i64) -> u64 {
        let u = x as u64;
        let mask = wasm_barrier64(0u64.wrapping_sub(u >> 63));
        let r = self.reduce((u ^ mask).wrapping_sub(mask));
        (r & !mask) | (self.neg(r) & mask)
    }

    /// The representative of a in [-(q-1)/2, (q-1)/2].
    #[inline(always)]
    pub fn centre(&self, a: u64) -> i64 {
        a as i64 - if_top_bit64((self.q >> 1).wrapping_sub(a), self.q) as i64
    }

    /// s + a * b, unreduced. At most 2^15 products may be added to one accumulator.
    #[inline(always)]
    pub fn mac(&self, s: Acc, a: u64, b: u64) -> Acc {
        if self.small {
            let p = (a & M32) * (b & M32);
            Acc { lo: s.lo + (p & M32), mid: s.mid + (p >> 32), hi: s.hi }
        } else {
            let a0 = wasm_barrier64(a & M24);
            let a1 = (a >> 24) & M32;
            let b0 = b & M24;
            let b1 = (b >> 24) & M32;
            Acc { lo: s.lo + a0 * b0, mid: s.mid + a0 * b1 + a1 * b0, hi: s.hi + a1 * b1 }
        }
    }

    /// The value of an accumulator, reduced.
    #[inline(always)]
    pub fn fin(&self, s: Acc) -> u64 {
        if self.small {
            self.mul_tw(self.t32, s.mid + self.redc(s.lo))
        } else {
            let l = s.lo + ((s.mid & 0xff) << 24);
            let m = (s.mid >> 8) + ((s.hi & 0xffff) << 16);
            let u = m + self.redc(l);
            self.mul_tw(self.t64, (s.hi >> 16) + self.redc(u))
        }
    }

    #[inline(always)]
    pub fn mul(&self, a: u64, b: u64) -> u64 {
        self.fin(self.mac(ACC0, a, b))
    }

    /// a^e; e is public.
    pub fn pow(&self, a: u64, e: u64) -> u64 {
        let mut r = 1;
        let mut x = a;
        let mut k = e;
        while k > 0 {
            if k & 1 == 1 {
                r = self.mul(r, x);
            }
            x = self.mul(x, x);
            k >>= 1;
        }
        r
    }

    /// a^(q-2): the inverse of a nonzero a when q is prime.
    pub fn inv(&self, a: u64) -> u64 {
        self.pow(a, self.q - 2)
    }

    /// sum a[i] * b[i] over i < a.len() <= 2^15; b is at least as long as a.
    pub fn dot(&self, a: &[u64], b: &[u64]) -> u64 {
        sylvanite_ct::avx2! { _ =>
            let n = a.len();
            let b = &b[..n];
            let mut s = ACC0;
            let mut i = 0;
            while i < n {
                s = self.mac(s, a[i], b[i]);
                i += 1;
            }
            self.fin(s)
        }
    }

    /// a[i] += b[i]; b is at least as long as a.
    pub fn vadd(&self, a: &mut [u64], b: &[u64]) {
        let n = a.len();
        let b = &b[..n];
        let mut i = 0;
        while i < n {
            a[i] = self.add(a[i], b[i]);
            i += 1;
        }
    }

    /// a[i] -= b[i]; b is at least as long as a.
    pub fn vsub(&self, a: &mut [u64], b: &[u64]) {
        let n = a.len();
        let b = &b[..n];
        let mut i = 0;
        while i < n {
            a[i] = self.sub(a[i], b[i]);
            i += 1;
        }
    }

    /// a[i] *= x, for entries below 2^53.
    pub fn vscale(&self, a: &mut [u64], x: u64) {
        sylvanite_ct::avx2! { a =>
            let w = self.tw(x);
            let mut i = 0;
            while i < a.len() {
                a[i] = self.mul_tw(w, a[i]);
                i += 1;
            }
        }
    }

    /// The entries of a mod q.
    pub fn vfrom_i64(&self, a: &[i64]) -> Vec<u64> {
        let n = a.len();
        let mut r = alloc::vec![0u64; n];
        let mut i = 0;
        while i < n {
            r[i] = self.from_i64(a[i]);
            i += 1;
        }
        r
    }

    /// The centred representatives of the entries of a.
    pub fn vcentre(&self, a: &[u64]) -> Vec<i64> {
        let n = a.len();
        let mut r = alloc::vec![0i64; n];
        let mut i = 0;
        while i < n {
            r[i] = self.centre(a[i]);
            i += 1;
        }
        r
    }

    /// 1, x, ..., x^(n-1).
    pub fn powers(&self, x: u64, n: usize) -> Vec<u64> {
        let w = self.tw(x);
        let mut r = alloc::vec![0u64; n];
        let mut p = 1;
        let mut i = 0;
        while i < n {
            r[i] = p;
            p = self.mul_tw(w, p);
            i += 1;
        }
        r
    }
}

/// An unreduced sum of products: lo + mid * 2^32 if q < 2^32, else lo + mid * 2^24 + hi * 2^48.
#[derive(Clone, Copy)]
pub struct Acc {
    pub lo: u64,
    pub mid: u64,
    pub hi: u64,
}

pub const ACC0: Acc = Acc { lo: 0, mid: 0, hi: 0 };

/// A vector of accumulators. At most 2^15 calls of axpy and mac in all.
pub struct AccVec {
    pub lo: Vec<u64>,
    pub mid: Vec<u64>,
    pub hi: Vec<u64>,
}

#[inline(always)]
fn prod_small(lo: &mut [u64], mid: &mut [u64], a: &[u64], b: &[u64]) {
    let n = a.len();
    let b = &b[..n];
    let lo = &mut lo[..n];
    let mid = &mut mid[..n];
    let mut i = 0;
    while i < n {
        let p = (a[i] & M32) * (b[i] & M32);
        lo[i] += p & M32;
        mid[i] += p >> 32;
        i += 1;
    }
}

#[inline(always)]
fn prod_big(lo: &mut [u64], mid: &mut [u64], hi: &mut [u64], a: &[u64], b: &[u64]) {
    let n = a.len();
    let b = &b[..n];
    let lo = &mut lo[..n];
    let mid = &mut mid[..n];
    let hi = &mut hi[..n];
    let mut i = 0;
    while i < n {
        let a0 = wasm_barrier64(a[i] & M24);
        let a1 = (a[i] >> 24) & M32;
        let b0 = b[i] & M24;
        let b1 = (b[i] >> 24) & M32;
        lo[i] += a0 * b0;
        mid[i] += a0 * b1 + a1 * b0;
        hi[i] += a1 * b1;
        i += 1;
    }
}

#[inline(always)]
fn axpy_small(lo: &mut [u64], mid: &mut [u64], x: u64, a: &[u64]) {
    let n = a.len();
    let lo = &mut lo[..n];
    let mid = &mut mid[..n];
    let mut i = 0;
    while i < n {
        let p = (a[i] & M32) * (x & M32);
        lo[i] += p & M32;
        mid[i] += p >> 32;
        i += 1;
    }
}

/// y is x * 2^24 mod q.
#[inline(always)]
fn axpy_big(lo: &mut [u64], mid: &mut [u64], x: u64, y: u64, a: &[u64]) {
    let n = a.len();
    let lo = &mut lo[..n];
    let mid = &mut mid[..n];
    let mut i = 0;
    while i < n {
        let a0 = wasm_barrier64(a[i] & M24);
        let a1 = (a[i] >> 24) & M32;
        lo[i] += a0 * (x & M24) + a1 * (y & M24);
        mid[i] += a0 * ((x >> 24) & M32) + a1 * ((y >> 24) & M32);
        i += 1;
    }
}

impl AccVec {
    pub fn new(n: usize) -> AccVec {
        AccVec { lo: alloc::vec![0u64; n], mid: alloc::vec![0u64; n], hi: alloc::vec![0u64; n] }
    }

    /// self[i] += x * a[i] for i < a.len(), which is at most the length of self.
    pub fn axpy(&mut self, z: &Zq, x: u64, a: &[u64]) {
        sylvanite_ct::avx2! { _ =>
            if z.small {
                axpy_small(&mut self.lo, &mut self.mid, x, a);
            } else {
                let y = z.mul_tw(z.t24, x);
                axpy_big(&mut self.lo, &mut self.mid, x, y, a);
            }
        }
    }

    /// self[i] += a[i] * b[i] for i < a.len(), which is at most the lengths of self and b.
    pub fn mac(&mut self, z: &Zq, a: &[u64], b: &[u64]) {
        sylvanite_ct::avx2! { _ =>
            if z.small {
                prod_small(&mut self.lo, &mut self.mid, a, b);
            } else {
                prod_big(&mut self.lo, &mut self.mid, &mut self.hi, a, b);
            }
        }
    }

    /// The reduced sums.
    pub fn finish(&self, z: &Zq) -> Vec<u64> {
        sylvanite_ct::avx2! { _ =>
            let n = self.lo.len();
            let mid = &self.mid[..n];
            let hi = &self.hi[..n];
            let mut r = alloc::vec![0u64; n];
            let mut i = 0;
            while i < n {
                r[i] = z.fin(Acc { lo: self.lo[i], mid: mid[i], hi: hi[i] });
                i += 1;
            }
            r
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matches_u128() {
        for q in [(1u64 << 27) + 1, 1073479681, (1 << 32) - 5, (1 << 32) + 1, 8185 << 32 | 1, 32767 << 32 | 1, 65535 << 32 | 1] {
            let z = Zq::new(q);
            let mut s = 1u64;
            let mut next = || {
                s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                [s ^ (s >> 29), 0, u64::MAX, 1 << 63, q - 1][if s >> 60 < 12 { 0 } else { (s >> 60) as usize - 11 }]
            };
            for _ in 0..20000 {
                let (x, a, b) = (next(), next() % q, next() % q);
                assert_eq!(z.mul(a, b) as u128, a as u128 * b as u128 % q as u128);
                assert_eq!(z.reduce(x), x % q);
                assert_eq!(z.from_i64(x as i64) as i128, (x as i64 as i128).rem_euclid(q as i128));
                assert!(z.centre(a).unsigned_abs() <= q / 2 && z.from_i64(z.centre(a)) == a);
                let y = x % (32 * q);
                assert!(z.trim(y) < 2 * q && z.trim(y) % q == y % q);
                assert_eq!(z.mul_tw(z.tw(a), x >> 11) as u128, a as u128 * (x >> 11) as u128 % q as u128);
            }
            let top = alloc::vec![q - 1; 1 << 15];
            assert_eq!(z.dot(&top, &top), 1 << 15);
            let mut acc = AccVec::new(3);
            for _ in 0..1 << 15 {
                acc.axpy(&z, q - 1, &top[..3]);
            }
            assert_eq!(acc.finish(&z), [1 << 15; 3]);
            let (x, mut acc) = ([q - 2; 3], AccVec::new(3));
            for _ in 0..1 << 15 {
                acc.mac(&z, &x, &x);
            }
            assert_eq!(acc.finish(&z), [1 << 17; 3]);
            assert_eq!(z.dot(&alloc::vec![q - 2; 1 << 15], &alloc::vec![q - 2; 1 << 15]), 1 << 17);
        }
    }
}
