//! The small field F = GF(2^L), L <= 28, and polynomials over it.
//! An element is a u32 in the polynomial basis. Position x of a word is the element with the bits of x.
//! The *novel basis* of Lin, Chung and Han, X_j = prod_b s_b^(bit b of j), has deg X_j = j. Here s_b vanishes on the positions
//! below 2^b and s_b(2^b) = 1.
use crate::field::clmul;
use std::arch::x86_64::*;

type Z = __m512i;
pub struct Small {
    pub l: u32,
    /// the modulus is x^l + tail: the irreducible one with the least tail
    pub tail: u32,
    /// sub[b][i] = s_b(2^i)
    pub sub: Vec<Vec<u32>>,
    /// lin[b][i] = the coefficient of X^(2^i) in s_b
    lin: Vec<Vec<u32>>,
}
impl Small {
    pub fn new(l: u32) -> Small {
        let mk = |tail| Small { l, tail, sub: vec![], lin: vec![] };
        let prime = |f: &Small| {
            (2..1u64 << (l / 2 + 1)).all(|d| {
                let (mut a, n) = (1u64 << l | f.tail as u64, d.leading_zeros());
                while a.leading_zeros() <= n {
                    a ^= d << (n - a.leading_zeros());
                }
                a != 0
            })
        };
        let mut f = (1..).step_by(2).map(mk).find(prime).unwrap();
        assert!(l <= 28 && 2 * (32 - f.tail.leading_zeros()) <= l);
        let (mut val, mut co): (Vec<u32>, Vec<u32>) = ((0..l).map(|i| 1 << i).collect(), vec![1]);
        for b in 0..l as usize {
            let c = f.inv(val[b]);
            for x in val.iter_mut().chain(co.iter_mut()) {
                *x = f.mul(*x, c);
            }
            f.sub.push(val.clone());
            f.lin.push(co.clone());
            // s_{b+1} is proportional to s_b (s_b + 1)
            for x in val.iter_mut() {
                *x ^= f.mul(*x, *x);
            }
            co = (0..=co.len()).map(|i| co.get(i).unwrap_or(&0) ^ if i > 0 { f.mul(co[i - 1], co[i - 1]) } else { 0 }).collect();
        }
        f
    }
    #[inline]
    pub fn red(&self, p: u64) -> u32 {
        let m = (1u64 << self.l) - 1;
        let t = clmul(p >> self.l, self.tail as u64) as u64;
        ((p ^ t ^ clmul(t >> self.l, self.tail as u64) as u64) & m) as u32
    }
    #[inline]
    pub fn mul(&self, a: u32, b: u32) -> u32 {
        self.red(clmul(a as u64, b as u64) as u64)
    }
    pub fn inv(&self, a: u32) -> u32 {
        let (mut r, mut x) = (1, a);
        for _ in 1..self.l {
            x = self.mul(x, x);
            r = self.mul(r, x);
        }
        r
    }
    /// eight unreduced products of 64-bit lanes
    #[inline(always)]
    unsafe fn mul8(a: Z, b: Z) -> Z {
        _mm512_unpacklo_epi64(_mm512_clmulepi64_epi128::<0>(a, b), _mm512_clmulepi64_epi128::<17>(a, b))
    }
    #[inline(always)]
    unsafe fn red8(&self, p: Z) -> __m256i {
        let (l, tail) = (_mm_cvtsi32_si128(self.l as i32), _mm512_set1_epi64(self.tail as i64));
        let t = Self::mul8(_mm512_srl_epi64(p, l), tail);
        let u = Self::mul8(_mm512_srl_epi64(t, l), tail);
        _mm512_cvtepi64_epi32(_mm512_and_si512(_mm512_ternarylogic_epi64::<0x96>(p, t, u), _mm512_set1_epi64((1 << self.l) - 1)))
    }
    #[inline(always)]
    unsafe fn ld8(a: &[u32], i: usize, m: u8) -> Z {
        _mm512_cvtepu32_epi64(_mm256_maskz_loadu_epi32(m, a.as_ptr().add(i) as *const i32))
    }
    #[inline(always)]
    fn mask(n: usize) -> u8 {
        if n >= 8 {
            255
        } else {
            (1 << n) - 1
        }
    }
    /// dst[i] ^= c * src[i]
    pub fn mul_add(&self, dst: &mut [u32], src: &[u32], c: u32) {
        let n = dst.len().min(src.len());
        unsafe {
            let c = _mm512_set1_epi64(c as i64);
            for i in (0..n).step_by(8) {
                let (m, p) = (Self::mask(n - i), dst.as_mut_ptr().add(i) as *mut i32);
                _mm256_mask_storeu_epi32(
                    p,
                    m,
                    _mm256_xor_si256(_mm256_maskz_loadu_epi32(m, p), self.red8(Self::mul8(Self::ld8(src, i, m), c))),
                );
            }
        }
    }
    /// dst[i] ^= c * src[i], unreduced
    #[inline]
    pub fn mul_add_wide(&self, dst: &mut [u64], src: &[u32], c: u32) {
        let n = dst.len().min(src.len());
        unsafe {
            let c = _mm512_set1_epi64(c as i64);
            for i in (0..n).step_by(8) {
                let (m, p) = (Self::mask(n - i), dst.as_mut_ptr().add(i) as *mut i64);
                _mm512_mask_storeu_epi64(p, m, _mm512_xor_si512(_mm512_maskz_loadu_epi64(m, p), Self::mul8(Self::ld8(src, i, m), c)));
            }
        }
    }
    pub fn red_all(&self, a: &[u64]) -> Vec<u32> {
        let mut o = vec![0u32; a.len()];
        unsafe {
            for i in (0..a.len()).step_by(8) {
                let m = Self::mask(a.len() - i);
                _mm256_mask_storeu_epi32(
                    o.as_mut_ptr().add(i) as *mut i32,
                    m,
                    self.red8(_mm512_maskz_loadu_epi64(m, a.as_ptr().add(i) as *const i64)),
                );
            }
        }
        o
    }
    /// dst[i] ^= a[i] * b[i], unreduced
    pub fn mul_add_vec(&self, dst: &mut [u64], a: &[u32], b: &[u32]) {
        let n = dst.len();
        assert!(a.len() >= n && b.len() >= n);
        unsafe {
            for i in (0..n).step_by(8) {
                let (m, p) = (Self::mask(n - i), dst.as_mut_ptr().add(i) as *mut i64);
                _mm512_mask_storeu_epi64(
                    p,
                    m,
                    _mm512_xor_si512(_mm512_maskz_loadu_epi64(m, p), Self::mul8(Self::ld8(a, i, m), Self::ld8(b, i, m))),
                );
            }
        }
    }
    pub fn dot(&self, a: &[u32], b: &[u32]) -> u32 {
        let n = a.len().min(b.len());
        unsafe {
            let mut s = _mm512_setzero_si512();
            for i in (0..n).step_by(8) {
                let m = Self::mask(n - i);
                let (x, y) = (Self::ld8(a, i, m), Self::ld8(b, i, m));
                s = _mm512_ternarylogic_epi64::<0x96>(s, _mm512_clmulepi64_epi128::<0>(x, y), _mm512_clmulepi64_epi128::<17>(x, y));
            }
            let v: [u64; 8] = std::mem::transmute(s);
            self.red(v[0] ^ v[2] ^ v[4] ^ v[6])
        }
    }
    /// unreduced product of two polynomials in the monomial basis, by Karatsuba's method above 64 coefficients
    fn poly_mul_wide(&self, a: &[u32], b: &[u32], o: &mut [u64]) {
        let h = a.len().max(b.len()).div_ceil(2);
        if a.len().min(b.len()) <= h.max(64) {
            let (a, b) = if a.len() < b.len() { (a, b) } else { (b, a) };
            for (i, c) in a.iter().enumerate() {
                if *c != 0 {
                    self.mul_add_wide(&mut o[i..], b, *c);
                }
            }
            return;
        }
        let sum = |x: &[u32]| {
            let mut s = x[..h].to_vec();
            for (p, q) in s.iter_mut().zip(&x[h..]) {
                *p ^= q;
            }
            s
        };
        let (mut lo, mut hi) = (vec![0; 2 * h - 1], vec![0; a.len() + b.len() - 2 * h - 1]);
        self.poly_mul_wide(&a[..h], &b[..h], &mut lo);
        self.poly_mul_wide(&a[h..], &b[h..], &mut hi);
        let mut mid = lo.clone();
        self.poly_mul_wide(&sum(a), &sum(b), &mut mid);
        for (i, x) in hi.iter().enumerate() {
            mid[i] ^= x;
            o[2 * h + i] ^= x;
        }
        for (i, x) in lo.iter().enumerate() {
            o[i] ^= x;
        }
        for (p, q) in o[h..].iter_mut().zip(&mid) {
            *p ^= q;
        }
    }
    /// product of two polynomials in the monomial basis (length a + b - 1)
    pub fn poly_mul(&self, a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut o = vec![0; a.len() + b.len() - 1];
        self.poly_mul_wide(a, b, &mut o);
        self.red_all(&o)
    }
    /// s_b(x)
    pub fn s(&self, b: usize, mut x: u32) -> u32 {
        let mut y = 0;
        while x != 0 {
            y ^= self.sub[b][x.trailing_zeros() as usize];
            x &= x - 1;
        }
        y
    }
    /// X_j(x) for j < n
    pub fn novel_at(&self, x: u32, n: usize) -> Vec<u32> {
        let mut o = vec![0; n.next_power_of_two()];
        o[0] = 1;
        for b in 0..o.len().trailing_zeros() as usize {
            let (p, q) = o.split_at_mut(1 << b);
            self.mul_add(&mut q[..1 << b], p, self.s(b, x));
        }
        o.truncate(n);
        o
    }
    pub fn powers(&self, x: u32, n: usize) -> Vec<u32> {
        let mut p = 1;
        (0..n)
            .map(|_| {
                let y = p;
                p = self.mul(p, x);
                y
            })
            .collect()
    }
    /// in place, any length: divide by s_b, top down
    pub fn monomial_to_novel(&self, f: &mut [u32]) {
        if f.len() < 2 {
            return;
        }
        let b = (f.len() - 1).ilog2() as usize;
        let (n, c) = (1 << b, self.inv(self.lin[b][b]));
        // the quotient's coefficients are found in runs of n / 2, which do not affect one another
        let mut hi = f.len();
        while hi > n {
            let lo = (hi - n.div_ceil(2)).max(n);
            let q = f[lo..hi].to_vec();
            f[lo..hi].fill(0);
            self.mul_add(&mut f[lo..hi], &q, c);
            let q = f[lo..hi].to_vec();
            for i in 0..b {
                self.mul_add(&mut f[lo - n + (1 << i)..], &q, self.lin[b][i]);
            }
            hi = lo;
        }
        let (p, q) = f.split_at_mut(n);
        self.monomial_to_novel(p);
        self.monomial_to_novel(q);
    }
    /// novel coefficients (length 2^m) to values at the positions 0..2^m, in place
    pub fn fft(&self, f: &mut [u32]) {
        for b in (0..f.len().ilog2() as usize).rev() {
            for (t, c) in f.chunks_mut(2 << b).enumerate() {
                let (lo, hi) = c.split_at_mut(1 << b);
                let w = self.s(b, (t as u32) << (b + 1));
                if b < 2 {
                    for (x, y) in lo.iter_mut().zip(&*hi) {
                        *x ^= self.mul(*y, w);
                    }
                } else {
                    self.mul_add(lo, hi, w);
                }
                for (x, y) in lo.iter().zip(hi) {
                    *y ^= x;
                }
            }
        }
    }
    pub fn ifft(&self, f: &mut [u32]) {
        for b in 0..f.len().ilog2() as usize {
            for (t, c) in f.chunks_mut(2 << b).enumerate() {
                let (lo, hi) = c.split_at_mut(1 << b);
                for (x, y) in lo.iter().zip(hi.iter_mut()) {
                    *y ^= x;
                }
                let w = self.s(b, (t as u32) << (b + 1));
                if b < 2 {
                    for (x, y) in lo.iter_mut().zip(&*hi) {
                        *x ^= self.mul(*y, w);
                    }
                } else {
                    self.mul_add(lo, hi, w);
                }
            }
        }
    }
    /// solves a x = b for a square matrix (rows), None if singular
    pub fn solve(&self, mut a: Vec<Vec<u32>>, b: &[u32]) -> Option<Vec<u32>> {
        let n = b.len();
        for (r, x) in a.iter_mut().zip(b) {
            r.push(*x);
        }
        for i in 0..n {
            let p = (i..n).find(|p| a[*p][i] != 0)?;
            a.swap(i, p);
            let (c, r) = (self.inv(a[i][i]), a[i].clone());
            for j in 0..n {
                if j != i {
                    let t = self.mul(a[j][i], c);
                    self.mul_add(&mut a[j], &r, t);
                }
            }
        }
        Some((0..n).map(|i| self.mul(a[i][n], self.inv(a[i][i]))).collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn bases_agree() {
        for l in [20, 23, 24, 25, 27, 28] {
            let f = Small::new(l);
            let p: Vec<u32> = (0..300u32).map(|i| i.wrapping_mul(2654435761) >> (32 - l)).collect();
            let mut q = p.clone();
            f.monomial_to_novel(&mut q);
            assert_eq!(f.dot(&p, &f.powers(54321, 300)), f.dot(&q, &f.novel_at(54321, 300)));
            q.resize(512, 0);
            let c = q.clone();
            f.fft(&mut q);
            assert_eq!(q[401], f.dot(&p, &f.powers(401, 300)));
            f.ifft(&mut q);
            assert_eq!(q, c);
            let m = f.poly_mul(&p, &p[3..290]);
            assert_eq!(f.dot(&m, &f.powers(99, m.len())), f.mul(f.dot(&p, &f.powers(99, 300)), f.dot(&p[3..290], &f.powers(99, 300))));
        }
    }
}
