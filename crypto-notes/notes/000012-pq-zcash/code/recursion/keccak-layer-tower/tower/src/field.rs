//! E = GF(2^s) and K = GF(2^kappa), 80 <= s <= 128, in the polynomial basis b_i = x^i; maps that are linear over F_2; K over F.
use crate::small::Small;
use std::arch::x86_64::*;

pub type El = u128;
type Z = __m512i;

pub fn clmul(a: u64, b: u64) -> u128 {
    unsafe { std::mem::transmute(_mm_clmulepi64_si128(_mm_cvtsi64_si128(a as i64), _mm_cvtsi64_si128(b as i64), 0)) }
}

/// The modulus is x^s + tail, with the least tail that makes it irreducible. Products are formed as (a x^(128-s)) b,
/// so that the part to be reduced is the upper 128 bits.
pub struct Gf {
    pub s: u32,
    pub mask: El,
    pub tail: u64,
    /// the trace-dual basis
    pub dual: Vec<El>,
    cdual: El,
}

/// four unreduced products
#[derive(Clone, Copy)]
pub struct Wide4(Z, Z, Z);

impl Gf {
    fn raw(s: u32, tail: u64) -> Gf {
        Gf { s, mask: u128::MAX >> (128 - s), tail, dual: vec![], cdual: 0 }
    }
    pub fn new(s: u32) -> Gf {
        assert!((80..=128).contains(&s));
        let mut f = (1..).step_by(2).map(|t| Gf::raw(s, t)).find(|f| f.irreducible()).unwrap();
        assert!((f.tail as u128) << (128 - s) >> 63 == 0);
        // b_i^* = beta_i / p'(x), where p(X) / (X + x) = sum beta_i X^i
        let odd = 0xaaaa_aaaa_aaaa_aaaau64;
        let dp = ((f.tail & odd) >> 1) as El ^ if s & 1 == 1 { 1 << (s - 1) } else { 0 };
        f.cdual = f.inv(dp);
        f.dual = (0..s)
            .map(|i| {
                let y = 1u128 << (s - 1 - i);
                f.mul(f.cdual, y ^ ((f.tail as u128) >> i >> 1))
            })
            .collect();
        f
    }
    /// Rabin's test
    fn irreducible(&self) -> bool {
        let s = self.s;
        if self.frob_raw(2, s) != 2 {
            return false;
        }
        (2..=s).filter(|p| s % p == 0 && (2..*p).all(|q| p % q != 0)).all(|p| {
            let (mut a, mut b) = (self.frob_raw(2, s / p) ^ 2, 0u128);
            if a == 0 {
                return false;
            }
            // gcd(a, modulus): one step of reduction by hand, since the modulus has s + 1 bits
            let da = 127 - a.leading_zeros();
            let mut hi = 1u128;
            for _ in 0..s {
                hi <<= 1;
                if hi >> da & 1 == 1 {
                    hi ^= a;
                }
            }
            b ^= hi ^ self.tail as u128;
            while b != 0 {
                while a != 0 && a.leading_zeros() <= b.leading_zeros() {
                    a ^= b << (b.leading_zeros() - a.leading_zeros());
                }
                std::mem::swap(&mut a, &mut b);
            }
            a == 1
        })
    }
    #[inline]
    pub fn mul(&self, a: El, b: El) -> El {
        let k = 128 - self.s;
        let a = a << k;
        let (a0, a1, b0, b1) = (a as u64, (a >> 64) as u64, b as u64, (b >> 64) as u64);
        let mid = clmul(a0, b1) ^ clmul(a1, b0);
        let (lo, hi) = (clmul(a0, b0) ^ mid << 64, clmul(a1, b1) ^ mid >> 64);
        let r = self.tail << k;
        let t = clmul((hi >> 64) as u64, r);
        (lo ^ t << 64 ^ clmul(hi as u64 ^ (t >> 64) as u64, r)) >> k
    }
    fn frob_raw(&self, mut a: El, t: u32) -> El {
        for _ in 0..t {
            a = self.mul(a, a);
        }
        a
    }
    /// a^(2^t)
    pub fn frob(&self, a: El, t: u32) -> El {
        self.frob_raw(a, t % self.s)
    }
    pub fn inv(&self, a: El) -> El {
        // a^(2^n - 1) by the addition chain on n = s - 1, then one squaring
        let n = self.s - 1;
        let (mut x, mut m) = (a, 1);
        for i in (0..31 - n.leading_zeros()).rev() {
            x = self.mul(self.frob_raw(x, m), x);
            m *= 2;
            if n >> i & 1 == 1 {
                x = self.mul(self.mul(x, x), a);
                m += 1;
            }
        }
        self.mul(x, x)
    }
    /// inverses of nonzero elements, in place
    pub fn inv_all(&self, a: &mut [El]) {
        let mut pre = Vec::with_capacity(a.len());
        let mut p = 1;
        for x in a.iter() {
            pre.push(p);
            p = self.mul(p, *x);
        }
        p = self.inv(p);
        for (x, q) in a.iter_mut().zip(pre).rev() {
            let y = self.mul(p, q);
            p = self.mul(p, *x);
            *x = y;
        }
    }
    pub fn cdual(&self) -> El {
        self.cdual
    }

    #[inline(always)]
    pub unsafe fn up4(&self, a: Z) -> Z {
        _mm512_shldv_epi64(a, _mm512_bslli_epi128::<8>(a), _mm512_set1_epi64((128 - self.s) as i64))
    }
    #[inline(always)]
    pub unsafe fn zero4() -> Wide4 {
        let z = _mm512_setzero_si512();
        Wide4(z, z, z)
    }
    /// w += a b, where a has been through up4
    #[inline(always)]
    pub unsafe fn mac4(w: &mut Wide4, a: Z, b: Z) {
        w.0 = _mm512_xor_si512(w.0, _mm512_clmulepi64_epi128::<0>(a, b));
        w.1 = _mm512_ternarylogic_epi64::<0x96>(w.1, _mm512_clmulepi64_epi128::<1>(a, b), _mm512_clmulepi64_epi128::<16>(a, b));
        w.2 = _mm512_xor_si512(w.2, _mm512_clmulepi64_epi128::<17>(a, b));
    }
    #[inline(always)]
    pub unsafe fn red4(&self, w: Wide4) -> Z {
        let k = 128 - self.s;
        let r = _mm512_set1_epi64((self.tail << k) as i64);
        let hi = _mm512_xor_si512(w.2, _mm512_bsrli_epi128::<8>(w.1));
        let t = _mm512_clmulepi64_epi128::<1>(hi, r);
        let u = _mm512_clmulepi64_epi128::<0>(_mm512_xor_si512(hi, _mm512_bsrli_epi128::<8>(t)), r);
        let lo = _mm512_ternarylogic_epi64::<0x96>(w.0, _mm512_bslli_epi128::<8>(_mm512_xor_si512(w.1, t)), u);
        _mm512_shrdv_epi64(lo, _mm512_bsrli_epi128::<8>(lo), _mm512_set1_epi64(k as i64))
    }
    /// a has been through up4
    #[inline(always)]
    pub unsafe fn mul4(&self, a: Z, b: Z) -> Z {
        let mut w = Self::zero4();
        Self::mac4(&mut w, a, b);
        self.red4(w)
    }
    #[inline(always)]
    pub unsafe fn splat(c: El) -> Z {
        _mm512_broadcast_i32x4(std::mem::transmute(c))
    }
    #[inline(always)]
    pub unsafe fn sum4(x: Z) -> El {
        let v: [El; 4] = std::mem::transmute(x);
        v[0] ^ v[1] ^ v[2] ^ v[3]
    }

    pub fn dot(&self, a: &[El], b: &[El]) -> El {
        let n = a.len().min(b.len());
        unsafe {
            let mut w = Self::zero4();
            for i in (0..n).step_by(4) {
                let m = lanes(n - i);
                Self::mac4(&mut w, self.up4(ld(a, i, m)), ld(b, i, m));
            }
            Self::sum4(self.red4(w))
        }
    }
    /// dst[i] = c * dst[i]
    pub fn scale(&self, dst: &mut [El], c: El) {
        unsafe {
            let (c, n) = (self.up4(Self::splat(c)), dst.len());
            for i in (0..n).step_by(4) {
                let m = lanes(n - i);
                let x = self.mul4(c, ld(dst, i, m));
                st(dst, i, m, x);
            }
        }
    }
    /// dst[i] ^= c * src[i]
    pub fn mul_add(&self, dst: &mut [El], src: &[El], c: El) {
        unsafe {
            let (c, n) = (self.up4(Self::splat(c)), dst.len().min(src.len()));
            for i in (0..n).step_by(4) {
                let m = lanes(n - i);
                let x = _mm512_xor_si512(ld(dst, i, m), self.mul4(c, ld(src, i, m)));
                st(dst, i, m, x);
            }
        }
    }
    /// dst[i] = dst[i] * b[i]
    pub fn mul_vec(&self, dst: &mut [El], b: &[El]) {
        unsafe {
            let n = dst.len().min(b.len());
            for i in (0..n).step_by(4) {
                let m = lanes(n - i);
                let x = self.mul4(self.up4(ld(dst, i, m)), ld(b, i, m));
                st(dst, i, m, x);
            }
        }
    }
    /// out[j] with  sum_i (bit j of vals[i]) b_i^* = cdual() * out[j],  for at most s values
    pub fn transpose_dual(&self, vals: &[El], out: &mut [El; 128]) {
        assert!(vals.len() <= self.s as usize);
        unsafe {
            let (pa, pb) = (plane_index(0), plane_index(8));
            let unit = _mm512_set1_epi64(0x8040201008040201u64 as i64);
            let order: Z = std::mem::transmute::<[u8; 64], Z>(std::array::from_fn(|i| (4 * (i % 16) + i / 16) as u8));
            let mut r = [[_mm512_setzero_si512(); 16]; 2];
            for g in 0..vals.len().div_ceil(8) {
                let n = vals.len() - 8 * g;
                let (x, y) = (ld(vals, 8 * g, lanes(n)), if n > 4 { ld(vals, 8 * g + 4, lanes(n - 4)) } else { _mm512_setzero_si512() });
                for (h, p) in [pa, pb].into_iter().enumerate() {
                    // byte 8j + b holds bit 8(j + 8h) + b of the eight values, the first value in the top bit
                    r[h][15 - g] =
                        _mm512_permutexvar_epi8(order, _mm512_gf2p8affine_epi64_epi8::<0>(unit, _mm512_permutex2var_epi8(x, p, y)));
                }
            }
            let (k, tail) = (_mm512_set1_epi64((128 - self.s) as i64), _mm512_set1_epi64(self.tail as i64));
            for h in 0..2 {
                let mut a = r[h];
                for _ in 0..4 {
                    let mut t = a;
                    for i in 0..8 {
                        t[2 * i] = _mm512_unpacklo_epi8(a[i], a[i + 8]);
                        t[2 * i + 1] = _mm512_unpackhi_epi8(a[i], a[i + 8]);
                    }
                    a = t;
                }
                for (m, y) in a.into_iter().enumerate() {
                    let x = _mm512_shrdv_epi64(y, _mm512_bsrli_epi128::<8>(y), k);
                    let x = _mm512_xor_si512(x, _mm512_bsrli_epi128::<8>(_mm512_clmulepi64_epi128::<1>(y, tail)));
                    _mm512_storeu_si512(out.as_mut_ptr().add(64 * h + 4 * m) as *mut _, x);
                }
            }
        }
    }
}

#[inline(always)]
fn lanes(n: usize) -> u8 {
    if n >= 4 {
        255
    } else {
        (1 << (2 * n)) - 1
    }
}
#[inline(always)]
unsafe fn ld(a: &[El], i: usize, m: u8) -> Z {
    _mm512_maskz_loadu_epi64(m, a.as_ptr().add(i) as *const i64)
}
#[inline(always)]
unsafe fn st(a: &mut [El], i: usize, m: u8, x: Z) {
    _mm512_mask_storeu_epi64(a.as_mut_ptr().add(i) as *mut i64, m, x)
}
/// gathers byte j + from of eight elements into the 64-bit word j
unsafe fn plane_index(from: usize) -> Z {
    std::mem::transmute::<[u8; 64], Z>(std::array::from_fn(|i| (16 * (i % 8) + from + i / 8) as u8))
}

/// a map on at most 128 bits that is linear over F_2
pub struct LinMap {
    pub img: Vec<El>,
    mats: [[[Z; 8]; 2]; 2],
}
impl LinMap {
    pub fn new(img: &[El]) -> LinMap {
        let mut cols = [0u128; 128];
        cols[..img.len()].copy_from_slice(img);
        // block (k, j) takes byte j to byte k; its row for bit i is byte 7 - i
        let mut blk = [[0u64; 16]; 16];
        for j in 0..16 {
            for k in 0..16 {
                let x = (0..8).fold(0u64, |s, c| s | ((cols[8 * j + c] >> (8 * k)) as u8 as u64) << (8 * (7 - c)));
                let t = unsafe {
                    _mm_cvtsi128_si64(_mm_gf2p8affine_epi64_epi8::<0>(
                        _mm_cvtsi64_si128(0x8040201008040201u64 as i64),
                        _mm_cvtsi64_si128(x as i64),
                    ))
                } as u64;
                blk[k][j] = t.swap_bytes();
            }
        }
        let mats = std::array::from_fn(|o| {
            std::array::from_fn(|i| {
                std::array::from_fn(|r| unsafe {
                    std::mem::transmute::<[u64; 8], Z>(std::array::from_fn(|q| blk[8 * o + q][8 * i + (q + r) % 8]))
                })
            })
        });
        LinMap { img: img.to_vec(), mats }
    }
    pub fn ap(&self, mut x: El) -> El {
        let mut y = 0;
        while x != 0 {
            y ^= self.img[x.trailing_zeros() as usize];
            x &= x - 1;
        }
        y
    }
    #[inline(always)]
    pub unsafe fn ap8(&self, x: Z, y: Z) -> (Z, Z) {
        let p = [_mm512_permutex2var_epi8(x, plane_index(0), y), _mm512_permutex2var_epi8(x, plane_index(8), y)];
        let mut o = [_mm512_setzero_si512(); 2];
        let mut idx = _mm512_set_epi64(7, 6, 5, 4, 3, 2, 1, 0);
        for r in 0..8 {
            let (a, b) = (_mm512_permutexvar_epi64(idx, p[0]), _mm512_permutexvar_epi64(idx, p[1]));
            for k in 0..2 {
                o[k] = _mm512_ternarylogic_epi64::<0x96>(
                    o[k],
                    _mm512_gf2p8affine_epi64_epi8::<0>(a, self.mats[k][0][r]),
                    _mm512_gf2p8affine_epi64_epi8::<0>(b, self.mats[k][1][r]),
                );
            }
            idx = _mm512_add_epi64(idx, _mm512_set1_epi64(1));
        }
        let back = |h: usize| std::mem::transmute::<[u8; 64], Z>(std::array::from_fn(|i| (8 * (i % 16) + 4 * h + i / 16) as u8));
        (_mm512_permutex2var_epi8(o[0], back(0), o[1]), _mm512_permutex2var_epi8(o[0], back(1), o[1]))
    }
    pub fn ap_slice(&self, x: &mut [El]) {
        unsafe {
            let n = x.len();
            for i in (0..n).step_by(8) {
                let (m, m2) = (lanes(n - i), lanes((n - i).saturating_sub(4)));
                let (a, b) = self.ap8(ld(x, i, m), if m2 > 0 { ld(x, i + 4, m2) } else { _mm512_setzero_si512() });
                st(x, i, m, a);
                if m2 > 0 {
                    st(x, i + 4, m2, b);
                }
            }
        }
    }
}

/// K as an extension of F of degree d
pub struct Ext {
    pub f: Small,
    pub k: Gf,
    pub d: usize,
    emb: Vec<El>,
    tr: LinMap,
}
impl Ext {
    pub fn new(l: u32, d: usize) -> Ext {
        let (f, k) = (Small::new(l), Gf::new(l * d as u32));
        let mut m: Vec<El> = (0..l).map(|i| (f.tail >> i & 1) as El).collect();
        m.push(1);
        let root = root_of(&k, m);
        let mut emb = vec![1];
        for i in 1..l as usize {
            emb.push(k.mul(emb[i - 1], root));
        }
        // invert the embedding by elimination
        let mut rows: Vec<(El, u32)> = vec![];
        for (i, e) in emb.iter().enumerate() {
            let mut x = (*e, 1u32 << i);
            for r in &rows {
                if x.0 >> (127 - r.0.leading_zeros()) & 1 == 1 {
                    x = (x.0 ^ r.0, x.1 ^ r.1);
                }
            }
            let top = 127 - x.0.leading_zeros();
            for r in rows.iter_mut() {
                if r.0 >> top & 1 == 1 {
                    *r = (r.0 ^ x.0, r.1 ^ x.1);
                }
            }
            rows.push(x);
        }
        let img: Vec<El> = (0..k.s)
            .map(|i| {
                let t = (0..d as u32).fold(0, |s, j| s ^ k.frob(1 << i, l * j));
                rows.iter().fold(0, |s, r| if t >> (127 - r.0.leading_zeros()) & 1 == 1 { s ^ r.1 } else { s }) as El
            })
            .collect();
        Ext { f, k, d, emb, tr: LinMap::new(&img) }
    }
    pub fn embed(&self, mut a: u32) -> El {
        let mut y = 0;
        while a != 0 {
            y ^= self.emb[a.trailing_zeros() as usize];
            a &= a - 1;
        }
        y
    }
    /// the trace from K to F
    pub fn trace(&self, x: El) -> u32 {
        self.tr.ap(x) as u32
    }
    pub fn trace_slice(&self, x: &mut [El]) {
        self.tr.ap_slice(x)
    }
    pub fn conjugates(&self, x: El) -> Vec<El> {
        (0..self.d as u32).map(|j| self.k.frob(x, self.f.l * j)).collect()
    }
    pub fn full_degree(&self, x: El) -> bool {
        self.conjugates(x)[1..].iter().all(|y| *y != x)
    }
}

/// a root in K of a monic polynomial that splits there into distinct linear factors
fn root_of(k: &Gf, mut m: Vec<El>) -> El {
    let rem = |mut a: Vec<El>, b: &[El]| {
        let c = k.inv(*b.last().unwrap());
        while a.len() >= b.len() {
            let (t, o) = (k.mul(a.pop().unwrap(), c), a.len() + 1 - b.len());
            for i in 0..b.len() - 1 {
                a[o + i] ^= k.mul(t, b[i]);
            }
        }
        while a.last() == Some(&0) {
            a.pop();
        }
        a
    };
    let mut delta = 2;
    while m.len() > 2 {
        delta = k.mul(delta, 3);
        let (mut p, mut t) = (rem(vec![0, delta], &m), vec![0; m.len() - 1]);
        for _ in 0..k.s {
            for (x, y) in t.iter_mut().zip(&p) {
                *x ^= y;
            }
            p = rem(p.iter().flat_map(|x| [k.mul(*x, *x), 0]).collect(), &m);
        }
        let (mut a, mut b) = (m.clone(), rem(t, &m));
        while !b.is_empty() {
            let r = rem(a, &b);
            a = b;
            b = r;
        }
        if a.len() > 1 && a.len() < m.len() {
            m = a;
        }
    }
    k.mul(m[0], k.inv(m[1]))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn rnd(n: usize, f: &Gf, seed: u128) -> Vec<El> {
        let mut x = seed;
        (0..n)
            .map(|_| {
                x = x.wrapping_mul(0x2360ed051fc65da44385df649fccf645).wrapping_add(77);
                (x ^ x >> 64 ^ x << 37) & f.mask
            })
            .collect()
    }
    #[test]
    fn field_laws() {
        for s in [80, 100, 106, 108, 115, 120, 125, 127, 128] {
            let f = Gf::new(s);
            let (a, b) = (rnd(23, &f, 1), rnd(23, &f, 2));
            assert_eq!(f.mul(a[0], f.inv(a[0])), 1);
            assert_eq!(f.dot(&a, &b), a.iter().zip(&b).fold(0, |s, (x, y)| s ^ f.mul(*x, *y)));
            let tr = |x: El| (0..s).fold(0, |t, i| t ^ f.frob(x, i));
            for i in [0, 1, 5, s - 1] {
                for j in [0, 1, 2, 5, 7, s - 2, s - 1] {
                    assert_eq!(tr(f.mul(f.dual[i as usize], 1 << j)), (i == j) as El);
                }
            }
            let v = rnd(s as usize - 3, &Gf::new(128), 3);
            let mut o = [0; 128];
            f.transpose_dual(&v, &mut o);
            for j in 0..128 {
                assert_eq!(f.mul(o[j], f.cdual()), v.iter().zip(&f.dual).fold(0, |s, (x, d)| if x >> j & 1 == 1 { s ^ d } else { s }));
            }
            let m = LinMap::new(&rnd(s as usize, &f, 4));
            let mut c = a.clone();
            m.ap_slice(&mut c);
            for i in 0..a.len() {
                assert_eq!(c[i], m.ap(a[i]));
            }
        }
    }
    #[test]
    fn extension() {
        for (l, d) in [(24, 5), (25, 5), (27, 4), (23, 5)] {
            let x = Ext::new(l, d);
            assert_eq!(x.embed(x.f.mul(12345, 99999)), x.k.mul(x.embed(12345), x.embed(99999)));
            let y = rnd(1, &x.k, 5)[0];
            assert_eq!(x.trace(x.k.mul(y, x.embed(777))), x.f.mul(777, x.trace(y)));
            assert_eq!(x.embed(x.trace(y)), x.conjugates(y).iter().fold(0, |s, c| s ^ c));
        }
    }
}
