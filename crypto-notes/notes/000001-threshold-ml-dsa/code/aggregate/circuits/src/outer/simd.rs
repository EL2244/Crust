//! The fields of aggregate-proof-system.md, section 1, eight values at once in 512-bit registers.
//!
//! K8 holds eight words of K, and E8 eight elements of E with limb l of the eight in register l. K8W and E8W hold
//! unreduced products, so that a sum of products is reduced once. E8 is also the memory form of long vectors.
use crate::outer::field::*;
use aggregate_simd::isa::*;
use core::ops::Add;
use core::ops::AddAssign;
use core::ops::Mul;

/// Eight words of K.
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct K8(pub __m512i);
/// Eight unreduced products in K: the even lanes in the first register, the odd lanes in the second.
#[derive(Clone, Copy)]
pub struct K8W(pub __m512i, pub __m512i);

impl K8 {
    /// Eight zeros.
    #[inline(always)]
    pub fn zero() -> Self {
        Self(_mm512_setzero_si512())
    }
    /// Eight copies of k.
    #[inline(always)]
    pub fn splat(k: u64) -> Self {
        Self(_mm512_set1_epi64(k as i64))
    }
    /// The first eight words of s. Panics if s is shorter.
    #[inline(always)]
    pub fn load(s: &[u64]) -> Self {
        assert!(s.len() >= 8);
        // SAFETY: the assert keeps the 64 bytes read inside s, and an unaligned load needs no alignment.
        unsafe { Self(_mm512_loadu_si512(s.as_ptr() as *const _)) }
    }
    /// Writes the eight words to the start of s. Panics if s is shorter.
    #[inline(always)]
    pub fn store(self, s: &mut [u64]) {
        assert!(s.len() >= 8);
        // SAFETY: the assert keeps the 64 bytes written inside s, which is borrowed mutably, and an unaligned store
        // needs no alignment.
        unsafe { _mm512_storeu_si512(s.as_mut_ptr() as *mut _, self.0) }
    }
    /// The eight words.
    #[inline(always)]
    pub fn to_array(self) -> [u64; 8] {
        // SAFETY: __m512i and [u64; 8] have one size, and every bit pattern is a value of both.
        unsafe { core::mem::transmute(self.0) }
    }
    /// The register of eight words.
    #[inline(always)]
    pub fn from_array(a: [u64; 8]) -> Self {
        // SAFETY: as in to_array.
        unsafe { Self(core::mem::transmute::<[u64; 8], __m512i>(a)) }
    }
    /// The eight products, unreduced.
    #[inline(always)]
    pub fn mul_wide(self, o: Self) -> K8W {
        K8W(_mm512_clmulepi64_epi128::<0x00>(self.0, o.0), _mm512_clmulepi64_epi128::<0x11>(self.0, o.0))
    }
    /// The product with X.
    #[inline(always)]
    pub fn mul_x(self) -> Self {
        Self(_mm512_ternarylogic_epi64::<0x78>(
            _mm512_add_epi64(self.0, self.0),
            _mm512_srai_epi64::<63>(self.0),
            _mm512_set1_epi64(0x1b),
        ))
    }
    /// The square. Bit i moves to bit 2 i: each nibble spreads over a byte, and the nibbles of the upper half are
    /// reduced on the way.
    #[inline(always)]
    pub fn sq(self) -> Self {
        const fn mat(f: [u8; 8]) -> i64 {
            let (mut m, mut i) = (0u64, 0);
            while i < 64 {
                m |= ((f[i % 8] >> (i / 8) & 1) as u64) << (8 * (7 - i / 8) + i % 8);
                i += 1
            }
            m as i64
        }
        {
            let lo = _mm512_and_si512(
                _mm512_multishift_epi64_epi8(_mm512_set1_epi64(0x1814100c0804003c), self.0),
                _mm512_set1_epi64(0xf0f0f0f0f0f0f0ffu64 as i64),
            );
            let hi = _mm512_and_si512(
                _mm512_multishift_epi64_epi8(_mm512_set1_epi64(0x3834302c2824201c), self.0),
                _mm512_set1_epi64(!0x0f),
            );
            Self(_mm512_xor_si512(
                _mm512_gf2p8affine_epi64_epi8::<0>(
                    lo,
                    _mm512_set1_epi64(const { mat([0, 0, 0x1b, 0x5a, 1, 4, 0x10, 0x40]) }),
                ),
                _mm512_gf2p8affine_epi64_epi8::<0>(
                    hi,
                    _mm512_set1_epi64(const { mat([0, 0, 1, 6, 0x1b, 0x6c, 0xb0, 0xc0]) }),
                ),
            ))
        }
    }
    /// The sum of the eight words.
    #[inline(always)]
    pub fn hsum(self) -> u64 {
        self.to_array().iter().fold(0, |a, b| a ^ b)
    }
}
impl K8W {
    /// Eight zeros.
    #[inline(always)]
    pub fn zero() -> Self {
        Self(K8::zero().0, K8::zero().0)
    }
    /// The eight reduced products.
    #[inline(always)]
    pub fn reduce(self) -> K8 {
        self.reduce_add(K8::zero())
    }
    /// a plus the reduced products, of degree at most 127, or 126 in the cubic builds, which have no `mul_x`.
    /// X^4 + X^3 + X + 1 is (X + 1)(X^3 + 1), so the bits above degree 123 take a table and the rest two shifts.
    #[inline(always)]
    pub fn reduce_add(self, a: K8) -> K8 {
        let lo = _mm512_unpacklo_epi64(self.0, self.1);
        let hi = _mm512_unpackhi_epi64(self.0, self.1);
        let tab = _mm512_set_epi64(0x6c, 0x77, 0x41, 0x5a, 0x36, 0x2d, 0x1b, 0x0);
        let top = if ED != 3 {
            _mm512_permutex2var_epi64(
                tab,
                _mm512_srli_epi64::<60>(hi),
                _mm512_xor_si512(tab, _mm512_set1_epi64(0xaf)),
            )
        } else {
            _mm512_permutexvar_epi64(_mm512_srli_epi64::<60>(hi), tab)
        };
        let v = _mm512_xor_si512(hi, _mm512_add_epi64(hi, hi));
        let x = _mm512_ternarylogic_epi64::<0x96>(lo, a.0, top);
        K8(_mm512_ternarylogic_epi64::<0x96>(x, v, _mm512_slli_epi64::<3>(v)))
    }
    /// The product with X of values of degree at most 126.
    #[cfg(any(all(feature = "wide", not(feature = "small")), all(feature = "small", not(feature = "wide"))))]
    #[inline(always)]
    pub fn mul_x(self) -> Self {
        let f = |x: __m512i| _mm512_shldi_epi64::<1>(x, _mm512_bslli_epi128::<8>(x));
        Self(f(self.0), f(self.1))
    }
    /// a + b + c.
    #[inline(always)]
    pub fn xor3(a: Self, b: Self, c: Self) -> Self {
        Self(
            _mm512_ternarylogic_epi64::<0x96>(a.0, b.0, c.0),
            _mm512_ternarylogic_epi64::<0x96>(a.1, b.1, c.1),
        )
    }
}
impl Add for K8 {
    type Output = Self;
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        Self(_mm512_xor_si512(self.0, o.0))
    }
}
impl Mul for K8 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, o: Self) -> Self {
        self.mul_wide(o).reduce()
    }
}
impl Add for K8W {
    type Output = Self;
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        Self(_mm512_xor_si512(self.0, o.0), _mm512_xor_si512(self.1, o.1))
    }
}

/// The operands of one Karatsuba product in E: 3, 6 or 9 for 2, 3 or 4 limbs.
pub const KAR: usize = match ED {
    2 => 3,
    3 => 6,
    _ => 9,
};
/// Eight elements of E: limb l of the eight in register l.
#[derive(Clone, Copy)]
#[repr(C, align(64))]
pub struct E8(pub [K8; ED]);
/// Eight elements of E with unreduced limbs.
#[derive(Clone, Copy)]
pub struct E8W(pub [K8W; ED]);
impl E8 {
    /// Eight zeros.
    #[inline(always)]
    pub fn zero() -> Self {
        Self([K8::zero(); ED])
    }
    /// Eight copies of e.
    #[inline(always)]
    pub fn splat(e: E) -> Self {
        Self(crate::outer::arr::map(e.0, K8::splat))
    }
    /// Eight elements of K as elements of E.
    #[inline(always)]
    pub fn from_k8(k: K8) -> Self {
        let mut e = Self::zero();
        e.0[0] = k;
        e
    }
    /// The first eight elements of e.
    pub fn from_slice(e: &[E]) -> Self {
        Self(crate::outer::arr::from_fn(|l| K8::from_array(crate::outer::arr::from_fn(|i| e[i].0[l]))))
    }
    /// Element i.
    pub fn get(&self, i: usize) -> E {
        E(crate::outer::arr::from_fn(|l| self.0[l].to_array()[i]))
    }
    /// Sets element i.
    pub fn set(&mut self, i: usize, e: E) {
        for l in 0..ED {
            let mut a = self.0[l].to_array();
            a[i] = e.0[l];
            self.0[l] = K8::from_array(a)
        }
    }
    /// The eight elements.
    pub fn to_array(&self) -> [E; 8] {
        let a = crate::outer::arr::map(self.0, |k| k.to_array());
        crate::outer::arr::from_fn(|i| E(crate::outer::arr::from_fn(|l| a[l][i])))
    }
    /// The sum of the eight elements.
    #[inline(always)]
    pub fn hsum(&self) -> E {
        E(crate::outer::arr::map(self.0, |k| k.hsum()))
    }
    /// The eight products, with limbs unreduced.
    #[cfg(all(feature = "wide", not(feature = "small")))]
    #[inline(always)]
    pub fn mul_wide(self, o: Self) -> E8W {
        let ([a0, a1, a2, a3], [b0, b1, b2, b3]) = (self.0, o.0);
        let kar = |x0: K8, x1: K8, y0: K8, y1: K8| {
            let (p, q) = (x0.mul_wide(y0), x1.mul_wide(y1));
            [p, K8W::xor3((x0 + x1).mul_wide(y0 + y1), p, q), q]
        };
        let (l, h, m) = (kar(a0, a1, b0, b1), kar(a2, a3, b2, b3), kar(a0 + a2, a1 + a3, b0 + b2, b1 + b3));
        let (e, t) = (l[2] + h[0], h[1] + h[2]);
        let c4 = K8W::xor3(m[2], h[2], e);
        let u = c4 + t;
        E8W([
            l[0] + u,
            K8W::xor3(l[1], c4, u.mul_x()),
            K8W::xor3(K8W::xor3(e, m[0], l[0]), h[1], t.mul_x()),
            K8W::xor3(m[1] + l[1], c4, h[2].mul_x()),
        ])
    }
    /// The eight squares, with limbs unreduced.
    #[cfg(all(feature = "wide", not(feature = "small")))]
    #[inline(always)]
    pub fn sq_wide(self) -> E8W {
        let s = crate::outer::arr::map(self.0, |k| k.mul_wide(k));
        let (u, x) = (s[2] + s[3], s[3].mul_x());
        E8W([s[0] + u, s[2] + u.mul_x(), s[1] + x, s[2] + x])
    }
    /// The product with Y.
    #[cfg(all(feature = "wide", not(feature = "small")))]
    #[inline(always)]
    pub fn mul_y(self) -> Self {
        let a = self.0;
        Self([a[3], a[0] + a[3] + a[3].mul_x(), a[1], a[2] + a[3]])
    }
    /// The eight products, with limbs unreduced.
    #[cfg(any(all(feature = "small", feature = "wide"), not(any(feature = "small", feature = "wide"))))]
    #[inline(always)]
    pub fn mul_wide(self, o: Self) -> E8W {
        let ([a0, a1, a2], [b0, b1, b2]) = (self.0, o.0);
        let (p0, p1, p2) = (a0.mul_wide(b0), a1.mul_wide(b1), a2.mul_wide(b2));
        let m01 = (a0 + a1).mul_wide(b0 + b1);
        let m02 = (a0 + a2).mul_wide(b0 + b2);
        let m12 = (a1 + a2).mul_wide(b1 + b2);
        let c3 = K8W::xor3(m12, p1, p2);
        E8W([p0 + c3, K8W::xor3(m01, p0, m12), K8W::xor3(m02, p0, p1)])
    }
    /// The eight squares.
    #[cfg(any(all(feature = "small", feature = "wide"), not(any(feature = "small", feature = "wide"))))]
    #[inline(always)]
    pub fn sq(self) -> Self {
        let s = crate::outer::arr::map(self.0, |k| k.sq());
        Self([s[0], s[2], s[1] + s[2]])
    }
    /// The eight squares.
    #[cfg(all(feature = "wide", not(feature = "small")))]
    #[inline(always)]
    pub fn sq(self) -> Self {
        let s = crate::outer::arr::map(self.0, |k| k.sq());
        let (u, x) = (s[2] + s[3], s[3].mul_x());
        Self([s[0] + u, s[2] + u.mul_x(), s[1] + x, s[2] + x])
    }
    /// The eight products, with limbs unreduced.
    #[cfg(all(feature = "small", not(feature = "wide")))]
    #[inline(always)]
    pub fn mul_wide(self, o: Self) -> E8W {
        let ([a0, a1], [b0, b1]) = (self.0, o.0);
        let (p0, p1, m) = (a0.mul_wide(b0), a1.mul_wide(b1), (a0 + a1).mul_wide(b0 + b1));
        E8W([p0 + p1, K8W::xor3(m, p0, p1) + p1.mul_x()])
    }
    /// The eight squares.
    #[cfg(all(feature = "small", not(feature = "wide")))]
    #[inline(always)]
    pub fn sq(self) -> Self {
        let [s0, s1] = self.0.map(|k| k.sq());
        Self([s0 + s1, s1.mul_x()])
    }
    /// The eight squares, with limbs unreduced.
    #[cfg(all(feature = "small", not(feature = "wide")))]
    #[inline(always)]
    pub fn sq_wide(self) -> E8W {
        let [s0, s1] = self.0.map(|k| k.mul_wide(k));
        E8W([s0 + s1, s1.mul_x()])
    }
    /// The operands of a Karatsuba product: the limbs and their sums. Products of two such arrays, term by term, give
    /// kar_end's input.
    #[cfg(all(feature = "wide", not(feature = "small")))]
    #[inline(always)]
    pub fn kar(self) -> [K8; KAR] {
        let [a, b, c, d] = self.0;
        [a, b, a + b, c, d, c + d, a + c, b + d, a + c + b + d]
    }
    /// The product from its Karatsuba terms, with limbs unreduced.
    #[cfg(all(feature = "wide", not(feature = "small")))]
    #[inline(always)]
    pub fn kar_end(p: [K8W; KAR]) -> E8W {
        let f = |i: usize| [p[i], K8W::xor3(p[i + 2], p[i], p[i + 1]), p[i + 1]];
        let (l, h, m) = (f(0), f(3), f(6));
        let (e, t) = (l[2] + h[0], h[1] + h[2]);
        let c4 = K8W::xor3(m[2], h[2], e);
        let u = c4 + t;
        E8W([
            l[0] + u,
            K8W::xor3(l[1], c4, u.mul_x()),
            K8W::xor3(K8W::xor3(e, m[0], l[0]), h[1], t.mul_x()),
            K8W::xor3(m[1] + l[1], c4, h[2].mul_x()),
        ])
    }
    /// The products with eight elements of K, with limbs unreduced.
    #[inline(always)]
    pub fn mul_k_wide(self, k: K8) -> E8W {
        E8W(crate::outer::arr::map(self.0, |a| a.mul_wide(k)))
    }
    /// The products with eight elements of K.
    #[inline(always)]
    pub fn mul_k(self, k: K8) -> Self {
        self.mul_k_wide(k).reduce()
    }
    /// The eight squares, with limbs unreduced.
    #[cfg(any(all(feature = "small", feature = "wide"), not(any(feature = "small", feature = "wide"))))]
    #[inline(always)]
    pub fn sq_wide(self) -> E8W {
        let s = crate::outer::arr::map(self.0, |k| k.mul_wide(k));
        E8W([s[0], s[2], s[1] + s[2]])
    }
}
impl E8W {
    /// Eight zeros.
    #[inline(always)]
    pub fn zero() -> Self {
        Self([K8W::zero(); ED])
    }
    /// The reduced elements.
    #[inline(always)]
    pub fn reduce(self) -> E8 {
        E8(crate::outer::arr::map(self.0, |a| a.reduce()))
    }
}
impl Add for E8 {
    type Output = Self;
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        Self(crate::outer::arr::from_fn(|i| self.0[i] + o.0[i]))
    }
}
impl AddAssign for E8 {
    #[inline(always)]
    fn add_assign(&mut self, o: Self) {
        *self = *self + o
    }
}
impl Mul for E8 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, o: Self) -> Self {
        self.mul_wide(o).reduce()
    }
}
impl Add for E8W {
    type Output = Self;
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        Self(crate::outer::arr::from_fn(|i| self.0[i] + o.0[i]))
    }
}
impl AddAssign for E8W {
    #[inline(always)]
    fn add_assign(&mut self, o: Self) {
        *self = *self + o
    }
}

/// Packs a slice whose length is a multiple of eight.
pub fn pack(v: &[E]) -> Vec<E8> {
    v.as_chunks::<8>().0.iter().map(|x| E8::from_slice(x)).collect()
}
/// The elements of v in order.
pub fn unpack(v: &[E8]) -> Vec<E> {
    v.iter().flat_map(|x| x.to_array()).collect()
}
/// scale eq(r, i) for all i < 2^len(r), packed; r has at least three coordinates.
pub fn eq_table8(r: &[E], scale: E) -> Vec<E8> {
    use rayon::prelude::*;
    let lo_n = r.len().min(3.max(r.len() / 2 + 1));
    let lo = pack(&eq_table(&r[..lo_n]));
    let hi = eq_table(&r[lo_n..]);
    let mut out = vec![E8::zero(); lo.len() * hi.len()];
    out.par_chunks_mut(lo.len()).zip(hi.par_iter()).for_each(|(o, &h)| {
        let h = E8::splat(h * scale);
        for (x, &l) in o.iter_mut().zip(&lo) {
            *x = l * h
        }
    });
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outer::field::CheckRng;
    use crate::outer::field::eq_table;
    use crate::outer::field::kmul;

    #[test]
    fn eight_values_as_one() {
        let mut rng = CheckRng::new(3);
        let (a, b) = (rng.es(8), rng.es(8));
        let (x, y) = (E8::from_slice(&a), E8::from_slice(&b));
        let k: Vec<u64> = a.iter().map(|e| e.0[0]).collect();
        let kk = K8::load(&k);
        for i in 0..8 {
            assert_eq!((x * y).get(i), a[i] * b[i]);
            assert_eq!(x.sq().get(i), a[i].sq());
            assert_eq!((x + y).get(i), a[i] + b[i]);
            assert_eq!(y.mul_k(kk).get(i), b[i].mul_k(k[i]));
            assert_eq!(kk.sq().to_array()[i], kmul(k[i], k[i]));
            assert_eq!(kk.mul_wide(kk).reduce_add(kk).to_array()[i], kmul(k[i], k[i]) ^ k[i]);
        }
        assert_eq!(unpack(&pack(&a)), a);
        let r = rng.es(5);
        let (s, t) = (rng.e(), eq_table(&r));
        assert_eq!(unpack(&eq_table8(&r, s)), t.iter().map(|&e| e * s).collect::<Vec<_>>());
    }
}
