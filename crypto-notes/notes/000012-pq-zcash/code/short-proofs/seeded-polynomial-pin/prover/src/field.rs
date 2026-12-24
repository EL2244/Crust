//! B=GF(2^32) (span of the first 32 Cantor elements) < K=GF(2^64) < F=K[y]/(y^2+Xy+1)=GF(2^128)
use std::arch::x86_64::*;
use std::ops::{Add, AddAssign, Mul};
use std::sync::OnceLock;
#[inline(always)]
unsafe fn red2(lo: __m128i, hi: __m128i) -> __m128i {
    let h = _mm_xor_si128(
        _mm_ternarylogic_epi64(hi, _mm_srli_epi64(hi, 61), _mm_srli_epi64(hi, 60), 0x96),
        _mm_srli_epi64(hi, 63),
    );
    let u = _mm_ternarylogic_epi64(_mm_slli_epi64(h, 1), _mm_slli_epi64(h, 3), _mm_slli_epi64(h, 4), 0x96);
    _mm_ternarylogic_epi64(lo, h, u, 0x96)
}
#[inline(always)]
pub fn kred(p: __m128i) -> u64 {
    unsafe { _mm_cvtsi128_si64(red2(p, _mm_unpackhi_epi64(p, p))) as u64 }
}
#[inline(always)]
pub unsafe fn kred2(p: __m128i, q: __m128i) -> __m128i {
    red2(_mm_unpacklo_epi64(p, q), _mm_unpackhi_epi64(p, q))
}
#[inline(always)]
pub fn kwide(a: u64, b: u64) -> __m128i {
    unsafe { _mm_clmulepi64_si128(_mm_cvtsi64_si128(a as i64), _mm_cvtsi64_si128(b as i64), 0) }
}
#[inline(always)]
pub fn kmul(a: u64, b: u64) -> u64 {
    kred(kwide(a, b))
}
pub fn kinv(a: u64) -> u64 {
    let mut r = 1;
    let mut s = a;
    for _ in 1..64 {
        s = kmul(s, s);
        r = kmul(r, s);
    }
    r
}
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct F(pub __m128i);
impl PartialEq for F {
    fn eq(&self, o: &F) -> bool {
        self.u() == o.u()
    }
}
impl Eq for F {}
impl std::fmt::Debug for F {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{:032x}", self.u())
    }
}
#[derive(Clone, Copy)]
pub struct Wide(__m128i, __m128i, __m128i);
impl Wide {
    #[inline(always)]
    pub fn z() -> Wide {
        unsafe { Wide(_mm_setzero_si128(), _mm_setzero_si128(), _mm_setzero_si128()) }
    }
    #[inline(always)]
    pub fn mac(&mut self, a: F, b: F) {
        unsafe {
            self.0 = _mm_xor_si128(self.0, _mm_clmulepi64_si128(a.0, b.0, 0));
            self.2 = _mm_xor_si128(self.2, _mm_clmulepi64_si128(a.0, b.0, 0x11));
            self.1 = _mm_ternarylogic_epi64(
                self.1,
                _mm_clmulepi64_si128(a.0, b.0, 1),
                _mm_clmulepi64_si128(a.0, b.0, 0x10),
                0x96,
            );
        }
    }
    /// b in K
    #[inline(always)]
    pub fn mack(&mut self, a: F, b: u64) {
        unsafe {
            let b = _mm_cvtsi64_si128(b as i64);
            self.0 = _mm_xor_si128(self.0, _mm_clmulepi64_si128(a.0, b, 0));
            self.1 = _mm_xor_si128(self.1, _mm_clmulepi64_si128(a.0, b, 1));
        }
    }
    #[inline(always)]
    pub fn red(self) -> F {
        unsafe {
            let c1 = _mm_ternarylogic_epi64(
                self.1,
                _mm_slli_epi64(self.2, 1),
                _mm_srli_epi64(_mm_bslli_si128(self.2, 8), 63),
                0x96,
            );
            F(kred2(_mm_xor_si128(self.0, self.2), c1))
        }
    }
}
impl F {
    pub const O: F = unsafe { std::mem::transmute(0u128) };
    pub const I: F = unsafe { std::mem::transmute(1u128) };
    #[inline(always)]
    pub fn n(a: u128) -> F {
        unsafe { std::mem::transmute(a) }
    }
    #[inline(always)]
    pub fn u(&self) -> u128 {
        unsafe { std::mem::transmute(*self) }
    }
    #[inline(always)]
    pub fn k(a: u64) -> F {
        F::n(a as u128)
    }
    pub fn lo(&self) -> u64 {
        self.u() as u64
    }
    pub fn hi(&self) -> u64 {
        (self.u() >> 64) as u64
    }
    pub fn w(x: &[u32]) -> F {
        F::n(x[0] as u128 | (x[1] as u128) << 32 | (x[2] as u128) << 64 | (x[3] as u128) << 96)
    }
    pub fn ws(&self) -> [u32; 4] {
        unsafe { std::mem::transmute(*self) }
    }
    #[inline(always)]
    pub fn mulk(self, k: u64) -> F {
        let mut w = Wide::z();
        w.mack(self, k);
        unsafe { F(kred2(w.0, w.1)) }
    }
    #[inline(always)]
    pub fn sq(self) -> F {
        self * self
    }
    pub fn frob(self, n: usize) -> F {
        let mut r = self;
        for _ in 0..n % 128 {
            r = r.sq();
        }
        r
    }
    pub fn pow(self, mut e: usize) -> F {
        let (mut r, mut s) = (F::I, self);
        while e > 0 {
            if e & 1 == 1 {
                r = r * s;
            }
            s = s.sq();
            e >>= 1;
        }
        r
    }
    pub fn inv(self) -> F {
        let mut r = F::I;
        let mut s = self;
        for _ in 1..128 {
            s = s.sq();
            r = r * s;
        }
        r
    }
}
impl Add for F {
    type Output = F;
    #[inline(always)]
    fn add(self, o: F) -> F {
        unsafe { F(_mm_xor_si128(self.0, o.0)) }
    }
}
impl AddAssign for F {
    #[inline(always)]
    fn add_assign(&mut self, o: F) {
        *self = *self + o;
    }
}
impl Mul for F {
    type Output = F;
    #[inline(always)]
    fn mul(self, o: F) -> F {
        let mut w = Wide::z();
        w.mac(self, o);
        w.red()
    }
}
pub fn dot(a: &[F], b: &[F]) -> F {
    let mut w = Wide::z();
    for (x, y) in a.iter().zip(b) {
        w.mac(*x, *y);
    }
    w.red()
}
pub struct Tb {
    pub c: [u64; 64],
    enc: Vec<u64>,
    dec: Vec<u64>,
    pub dual: [u64; 32],
    pub th: [F; 4],
    pub ie: u64,
    pub gam: [u8; 256],
}
/// solve sum x_i rows[i] = unit vectors (F2): returns inv with inv[j] = mask of rows giving bit j
pub fn inv2(rows: &[u128]) -> Option<Vec<u128>> {
    let n = rows.len();
    let mut a: Vec<(u128, u128)> = rows.iter().enumerate().map(|(i, r)| (*r, 1u128 << i)).collect();
    for j in 0..n {
        let p = (j..n).find(|&i| a[i].0 >> j & 1 == 1)?;
        a.swap(j, p);
        let x = a[j];
        for i in 0..n {
            if i != j && a[i].0 >> j & 1 == 1 {
                a[i].0 ^= x.0;
                a[i].1 ^= x.1;
            }
        }
    }
    Some(a.iter().map(|x| x.1).collect())
}
pub fn tb() -> &'static Tb {
    static C: OnceLock<Tb> = OnceLock::new();
    C.get_or_init(|| {
        let mut piv: Vec<(u64, u64)> = vec![];
        for i in 0..64 {
            let mut v = kmul(1 << i, 1 << i) ^ (1 << i);
            let mut p = 1u64 << i;
            for &(w, q) in &piv {
                if v ^ w < v {
                    v ^= w;
                    p ^= q;
                }
            }
            if v != 0 {
                piv.push((v, p));
                piv.sort_by(|a, b| b.0.cmp(&a.0));
            }
        }
        let mut c = [1u64; 64];
        for i in 1..64 {
            let mut v = c[i - 1];
            let mut p = 0;
            for &(w, q) in &piv {
                if v ^ w < v {
                    v ^= w;
                    p ^= q;
                }
            }
            assert_eq!(v, 0);
            c[i] = p & !1;
        }
        let eta = c[32];
        let bs: Vec<u64> = (0..64).map(|i| if i < 32 { c[i] } else { kmul(eta, c[i - 32]) }).collect();
        let iv: Vec<u64> =
            inv2(&bs.iter().map(|x| *x as u128).collect::<Vec<_>>()).unwrap().iter().map(|x| *x as u64).collect();
        let t = |im: &[u64]| {
            let mut t = vec![0u64; 2048];
            for g in 0..8 {
                for v in 1..256usize {
                    t[g * 256 + v] = t[g * 256 + (v & (v - 1))] ^ im[g * 8 + v.trailing_zeros() as usize];
                }
            }
            t
        };
        let tr = |a: u64| {
            let (mut s, mut x) = (0, a);
            for _ in 0..32 {
                s ^= x;
                x = kmul(x, x);
            }
            assert!(s < 2);
            s
        };
        let g = inv2(
            &(0..32).map(|u| (0..32).fold(0u128, |m, v| m | (tr(kmul(c[u], c[v])) as u128) << v)).collect::<Vec<_>>(),
        )
        .unwrap();
        let dual = std::array::from_fn(|v| (0..32).fold(0, |m, u| if g[v] >> u & 1 == 1 { m ^ c[u] } else { m }));
        let dec = t(&iv);
        let mut gam = [0u8; 256];
        let om = |x: usize| (0..8).fold(0, |m, i| if x >> i & 1 == 1 { m ^ c[i] } else { m });
        for g in 128..256 {
            let mut a = 1;
            let mut ok = true;
            for e in 0..255 {
                gam[e] = (0..8).fold(0, |m, i| m ^ dec[i * 256 + (a >> (8 * i) & 255) as usize]) as u8;
                if e > 0 && a == 1 {
                    ok = false;
                }
                a = kmul(a, om(g));
            }
            if ok {
                break;
            }
        }
        Tb {
            c,
            enc: t(&bs),
            dec,
            dual,
            th: [F::I, F::k(eta), F::n(1 << 64), F::n((eta as u128) << 64)],
            ie: kinv(eta ^ F::k(eta).frob(32).lo()),
            gam,
        }
    })
}
#[inline(always)]
fn lk(t: &[u64], w: u64) -> u64 {
    let mut r = 0;
    for i in 0..8 {
        r ^= unsafe { *t.get_unchecked(i * 256 + (w >> (8 * i) & 255) as usize) };
    }
    r
}
/// two 32-bit words (coordinates) -> b0+eta*b1 in K, and back
#[inline]
pub fn enc(w: u64) -> u64 {
    lk(&tb().enc, w)
}
#[inline]
pub fn dec(k: u64) -> u64 {
    lk(&tb().dec, k)
}
pub fn comps(k: u64) -> [u64; 2] {
    let d = dec(k);
    [enc(d & 0xffffffff), enc(d >> 32)]
}
/// byte tables of an F2-linear map
pub struct Lin(pub Vec<F>);
impl Lin {
    pub fn new(im: &[F]) -> Lin {
        let n = (im.len() + 7) / 8;
        let mut t = vec![F::O; n * 256];
        for g in 0..n {
            let o = &mut t[g * 256..g * 256 + 256];
            for b in 0..8 {
                let e = *im.get(g * 8 + b).unwrap_or(&F::O);
                let h = 1 << b;
                for v in 0..h {
                    o[h + v] = o[v] + e;
                }
            }
        }
        Lin(t)
    }
    #[inline(always)]
    pub fn ap(&self, b: &[u8]) -> F {
        unsafe {
            let p = self.0.as_ptr();
            let (mut r, mut s) = (F::O, F::O);
            let n = b.len();
            let mut i = 0;
            while i + 1 < n {
                r += *p.add(i * 256 + *b.get_unchecked(i) as usize);
                s += *p.add(i * 256 + 256 + *b.get_unchecked(i + 1) as usize);
                i += 2;
            }
            if i < n {
                r += *p.add(i * 256 + b[i] as usize);
            }
            r + s
        }
    }
}
pub fn rank2(v: &[F]) -> usize {
    let mut p = [0u128; 128];
    let mut r = 0;
    for e in v {
        let mut x = e.u();
        while x != 0 {
            let t = 127 - x.leading_zeros() as usize;
            if p[t] == 0 {
                p[t] = x;
                r += 1;
                break;
            }
            x ^= p[t];
        }
    }
    r
}
/// tensor table; kind 0: r^i, 1: r^(R-1-i), 2: nodes 0,1,inf (1+r, r, r+r^2); first n entries
pub fn tens(r: &[F], rad: &[usize], kind: u8, s: F, n: usize) -> Vec<F> {
    let mut t = Vec::with_capacity(n.min(1 << 20) + 8);
    t.push(s);
    for (x, &q) in r.iter().zip(rad) {
        let h = t.len();
        let p = [F::I, *x, x.sq()];
        let f = |i: usize| match kind {
            0 => p[i],
            1 => p[q - 1 - i],
            _ => [F::I + *x, *x, *x + p[2]][i],
        };
        for i in 1..q {
            let e = f(i);
            let m = h.min(n.saturating_sub(i * h));
            if e == F::I {
                t.extend_from_within(0..m);
            } else {
                for j in 0..m {
                    let v = t[j] * e;
                    t.push(v);
                }
            }
        }
        if kind > 0 {
            let e = f(0);
            for j in 0..h {
                t[j] = t[j] * e;
            }
        }
    }
    t
}
pub const R3: [usize; 12] = [3; 12];
// additive NTT over K on points of B
#[inline(always)]
unsafe fn mul4(p: *const u64, t: __m128i) -> __m256i {
    let (x0, x1) = (_mm_loadu_si128(p as _), _mm_loadu_si128(p.add(2) as _));
    let a = _mm256_set_m128i(_mm_clmulepi64_si128(x1, t, 0), _mm_clmulepi64_si128(x0, t, 0));
    let b = _mm256_set_m128i(_mm_clmulepi64_si128(x1, t, 1), _mm_clmulepi64_si128(x0, t, 1));
    let (lo, hi) = (_mm256_unpacklo_epi64(a, b), _mm256_unpackhi_epi64(a, b));
    let h = _mm256_ternarylogic_epi64(hi, _mm256_srli_epi64(hi, 61), _mm256_srli_epi64(hi, 60), 0x96);
    _mm256_ternarylogic_epi64(
        _mm256_ternarylogic_epi64(lo, h, _mm256_add_epi64(h, h), 0x96),
        _mm256_slli_epi64(h, 3),
        _mm256_slli_epi64(h, 4),
        0x96,
    )
}
#[inline(always)]
unsafe fn bfly(dl: *mut u64, dh: *mut u64, sl: *const u64, sh: *const u64, n: usize, tw: u64) {
    let t = _mm_cvtsi64_si128(tw as i64);
    let mut i = 0;
    while i + 4 <= n {
        let r = _mm256_xor_si256(mul4(sh.add(i), t), _mm256_loadu_si256(sl.add(i) as _));
        let s = _mm256_xor_si256(r, _mm256_loadu_si256(sh.add(i) as _));
        _mm256_storeu_si256(dl.add(i) as _, r);
        _mm256_storeu_si256(dh.add(i) as _, s);
        i += 4;
    }
    while i < n {
        let h = *sh.add(i);
        let r = *sl.add(i) ^ kmul(h, tw);
        *dl.add(i) = r;
        *dh.add(i) = r ^ h;
        i += 1;
    }
}
/// nz = number of nonzero leading positions of src
pub unsafe fn ntt(dst: *mut u64, src: *const u64, w: usize, m: usize, x0: u64, nz: usize) {
    if m == 0 {
        return;
    }
    let hp = 1usize << (m - 1);
    let h = w * hp;
    let a = nz.saturating_sub(hp) * w;
    bfly(dst, dst.add(h), src, src.add(h), a, enc(x0 >> (m - 1)));
    if a < h {
        std::ptr::copy(src.add(a), dst.add(a), h - a);
        std::ptr::copy_nonoverlapping(src.add(a), dst.add(h + a), h - a);
    }
    ntt(dst, dst, w, m - 1, x0, nz.min(hp));
    ntt(dst.add(h), dst.add(h), w, m - 1, x0 + hp as u64, nz.min(hp));
}
/// monomial -> Cantor basis, in place, additions only
pub fn to_novel(a: &mut [u64], w: usize, m: usize) {
    if m < 2 {
        return;
    }
    let h = 1usize << (m - 1);
    let i = m - 1;
    for d in (h..2 * h).rev() {
        for j in 0..i {
            if j & i == j {
                let e = d - h + (1 << j);
                let (x, y) = a.split_at_mut(d * w);
                for q in 0..w {
                    x[e * w + q] ^= y[q];
                }
            }
        }
    }
    let (x, y) = a.split_at_mut(h * w);
    to_novel(x, w, m - 1);
    to_novel(&mut y[..h * w], w, m - 1);
}
pub fn axpy(d: &mut [u64], s: &[u64], c: u64) {
    unsafe {
        let t = _mm_cvtsi64_si128(c as i64);
        for i in (0..d.len()).step_by(4) {
            let x = _mm256_loadu_si256(s.as_ptr().add(i) as _);
            if _mm256_testz_si256(x, x) == 0 {
                let p = d.as_mut_ptr().add(i);
                _mm256_storeu_si256(p as _, _mm256_xor_si256(mul4(s.as_ptr().add(i), t), _mm256_loadu_si256(p as _)));
            }
        }
    }
}
