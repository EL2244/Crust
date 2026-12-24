//! Binary fields. K = GF(2^64) = F2[X]/(X^64+X^4+X^3+X+1); F256 = K[y]/(y^4+y^3+(X+1)y+1); F16 toy; C<F> counts
//! operations.
use std::arch::x86_64::*;
use std::cell::Cell;
use std::fmt::Debug;
use std::ops::{Add, AddAssign, Mul};
use std::sync::OnceLock;
pub type Dg = [u64; 4];

pub trait Fld: Copy + Eq + Debug + Send + Sync + Add<Output = Self> + AddAssign + Mul<Output = Self> + 'static {
    const BITS: usize;
    const KBITS: usize;
    const ZERO: Self;
    const ONE: Self;
    fn from_w(w: Dg) -> Self;
    fn to_w(&self) -> Dg;
    /// Product with an element of the subfield that holds the evaluation domains (one word).
    fn mulk(self, k: u64) -> Self;
    fn tabs() -> &'static Tabs;
    fn words(s: &[Self]) -> std::borrow::Cow<'_, [Dg]> {
        s.iter().map(|x| x.to_w()).collect::<Vec<_>>().into()
    }
    fn dot(a: &[Self], b: &[Self]) -> Self {
        let mut s = Self::ZERO;
        for (x, y) in a.iter().zip(b) {
            s += *x * *y;
        }
        s
    }
    fn k(k: u64) -> Self {
        Self::from_w([k, 0, 0, 0])
    }
    fn sqrt(self) -> Self {
        let mut r = self;
        for _ in 1..Self::BITS {
            r = r * r;
        }
        r
    }
    /// 0 maps to 0.
    fn inv(self) -> Self {
        let (mut r, mut s) = (Self::ONE, self);
        for _ in 1..Self::BITS {
            s = s * s;
            r = r * s;
        }
        r
    }
    fn pow(self, mut e: u64) -> Self {
        let (mut r, mut s) = (Self::ONE, self);
        while e > 0 {
            if e & 1 == 1 {
                r = r * s;
            }
            e >>= 1;
            if e > 0 {
                s = s * s;
            }
        }
        r
    }
    /// Domain point w_x = sum x_i b_i (Cantor basis); s_b(w_x) = w_(x >> b).
    #[inline(always)]
    fn omega(x: u64) -> u64 {
        let t = &Self::tabs().om;
        t[x as usize & 1023] ^ t[1024 + (x as usize >> 10 & 1023)] ^ t[2048 + (x as usize >> 20 & 1023)]
    }
    fn dom(x: u64) -> Self {
        Self::k(Self::omega(x))
    }
    fn tr(self) -> bool {
        let (w, m) = (self.to_w(), Self::tabs().trm);
        (0..4).fold(0, |s, i| s ^ (w[i] & m[i])).count_ones() & 1 == 1
    }
    /// u with u^2 + u = self, valid when the trace is 0.
    fn as_root(self) -> Self {
        let (w, t) = (self.to_w(), &Self::tabs().asr);
        let mut r = [0u64; 4];
        for g in 0..Self::BITS / 8 {
            let e = t[g * 256 + (w[g / 8] >> (8 * (g % 8)) & 255) as usize];
            for i in 0..4 {
                r[i] ^= e[i];
            }
        }
        Self::from_w(r)
    }
    fn tr_one() -> Self {
        Self::from_w(Self::tabs().one)
    }
}
pub struct Tabs {
    om: Vec<u64>,
    trm: Dg,
    asr: Vec<Dg>,
    one: Dg,
}
pub fn bit(i: usize) -> Dg {
    let mut w = [0; 4];
    w[i / 64] = 1 << (i % 64);
    w
}
pub fn xor(a: Dg, b: Dg) -> Dg {
    [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]]
}
pub fn top(a: &Dg) -> Option<usize> {
    (0..4).rev().find(|&i| a[i] != 0).map(|i| 64 * i + 63 - a[i].leading_zeros() as usize)
}
fn tabs<F: Fld>() -> Tabs {
    let n = F::BITS;
    let mut trm = [0; 4];
    for i in 0..n {
        let (mut s, mut t) = (F::from_w(bit(i)), F::ZERO);
        for _ in 0..n {
            t += s;
            s = s * s;
        }
        if t == F::ONE {
            trm = xor(trm, bit(i));
        } else {
            assert!(t == F::ZERO);
        }
    }
    let one = bit(top(&trm).unwrap());
    let mut piv: Vec<Option<(Dg, Dg)>> = vec![None; n];
    let red = |piv: &Vec<Option<(Dg, Dg)>>, mut v: Dg, mut p: Dg| {
        while let Some(t) = top(&v) {
            if let Some((w, q)) = piv[t] {
                v = xor(v, w);
                p = xor(p, q);
            } else {
                break;
            }
        }
        (v, p)
    };
    for i in 0..n {
        let e = F::from_w(bit(i));
        let (v, p) = red(&piv, (e * e + e).to_w(), bit(i));
        if let Some(t) = top(&v) {
            piv[t] = Some((v, p));
        }
    }
    let img: Vec<Dg> = (0..n)
        .map(|i| {
            let v = if trm[i / 64] >> (i % 64) & 1 == 1 { xor(bit(i), one) } else { bit(i) };
            let (v, p) = red(&piv, v, [0; 4]);
            assert!(v == [0; 4]);
            p
        })
        .collect();
    let mut asr = vec![[0; 4]; n / 8 * 256];
    for g in 0..n / 8 {
        for v in 1..256usize {
            asr[g * 256 + v] = xor(asr[g * 256 + (v & (v - 1))], img[g * 8 + v.trailing_zeros() as usize]);
        }
    }
    let mut c = [0u64; 30];
    c[0] = 1;
    for i in 1..F::KBITS.min(30) {
        let (v, p) = red(&piv, [c[i - 1], 0, 0, 0], [0; 4]);
        assert!(v == [0; 4] && p[1..] == [0; 3]);
        c[i] = p[0] & !1;
    }
    let om =
        (0..3072usize).map(|i| (0..10).filter(|b| i >> b & 1 == 1).fold(0, |s, b| s ^ c[b + 10 * (i >> 10)])).collect();
    Tabs { om, trm, asr, one }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct F256(pub Dg);
#[inline(always)]
unsafe fn wide(a: &F256, b: &F256) -> [__m128i; 9] {
    let l = |p: &F256, i: usize| _mm_loadu_si128(p.0.as_ptr().add(i) as *const _);
    let (a0, a1, b0, b1) = (l(a, 0), l(a, 2), l(b, 0), l(b, 2));
    let (a2, b2) = (_mm_xor_si128(a0, a1), _mm_xor_si128(b0, b1));
    macro_rules! m {
        ($a:expr, $b:expr) => {
            (
                _mm_clmulepi64_si128($a, $b, 0),
                _mm_xor_si128(_mm_clmulepi64_si128($a, $b, 1), _mm_clmulepi64_si128($a, $b, 0x10)),
                _mm_clmulepi64_si128($a, $b, 0x11),
            )
        };
    }
    let (p, q, r) = (m!(a0, b0), m!(a1, b1), m!(a2, b2));
    [p.0, p.1, p.2, q.0, q.1, q.2, r.0, r.1, r.2]
}
#[inline(always)]
unsafe fn red4(lo: __m256i, hi: __m256i) -> F256 {
    let h = _mm256_ternarylogic_epi64(
        _mm256_xor_si256(hi, _mm256_srli_epi64(hi, 63)),
        _mm256_srli_epi64(hi, 61),
        _mm256_srli_epi64(hi, 60),
        0x96,
    );
    std::mem::transmute(_mm256_ternarylogic_epi64(
        _mm256_ternarylogic_epi64(lo, h, _mm256_add_epi64(h, h), 0x96),
        _mm256_slli_epi64(h, 3),
        _mm256_slli_epi64(h, 4),
        0x96,
    ))
}
#[inline(always)]
unsafe fn red(w: [__m128i; 9]) -> F256 {
    let x = |a, b| _mm_xor_si128(a, b);
    let t = |a, b, c| _mm_ternarylogic_epi64(a, b, c, 0x96);
    let (c0, c1, c2, c3) = (w[0], w[1], x(w[2], t(w[6], w[0], w[3])), t(w[7], w[1], w[4]));
    let (c4, c5, e3) = (x(w[3], t(w[8], w[2], w[5])), w[4], w[5]);
    let e2 = x(c5, e3);
    let e1 = x(c4, e2);
    let (a, b) = (_mm256_set_m128i(x(c2, c5), x(c0, e1)), _mm256_set_m128i(t(c3, e3, e1), x(c1, c4)));
    let (ea, eb) = (_mm256_set_m128i(e2, _mm_setzero_si128()), _mm256_set_m128i(e3, e1));
    let (el, eh) = (_mm256_unpacklo_epi64(ea, eb), _mm256_unpackhi_epi64(ea, eb));
    red4(
        _mm256_xor_si256(_mm256_unpacklo_epi64(a, b), _mm256_add_epi64(el, el)),
        _mm256_ternarylogic_epi64(
            _mm256_unpackhi_epi64(a, b),
            _mm256_add_epi64(eh, eh),
            _mm256_srli_epi64(el, 63),
            0x96,
        ),
    )
}
impl Add for F256 {
    type Output = Self;
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        unsafe { std::mem::transmute(_mm256_xor_si256(std::mem::transmute(self), std::mem::transmute(o))) }
    }
}
impl AddAssign for F256 {
    #[inline(always)]
    fn add_assign(&mut self, o: Self) {
        *self = *self + o;
    }
}
impl Mul for F256 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, o: Self) -> Self {
        unsafe { red(wide(&self, &o)) }
    }
}
impl Fld for F256 {
    const BITS: usize = 256;
    const KBITS: usize = 64;
    const ZERO: Self = F256([0; 4]);
    const ONE: Self = F256([1, 0, 0, 0]);
    #[inline(always)]
    fn from_w(w: Dg) -> Self {
        F256(w)
    }
    #[inline(always)]
    fn to_w(&self) -> Dg {
        self.0
    }
    #[inline(always)]
    fn mulk(self, k: u64) -> Self {
        unsafe {
            let t = _mm_cvtsi64_si128(k as i64);
            let p = self.0.as_ptr();
            let (x0, x1) = (_mm_loadu_si128(p as *const _), _mm_loadu_si128(p.add(2) as *const _));
            let a = _mm256_set_m128i(_mm_clmulepi64_si128(x1, t, 0), _mm_clmulepi64_si128(x0, t, 0));
            let b = _mm256_set_m128i(_mm_clmulepi64_si128(x1, t, 1), _mm_clmulepi64_si128(x0, t, 1));
            red4(_mm256_unpacklo_epi64(a, b), _mm256_unpackhi_epi64(a, b))
        }
    }
    fn tabs() -> &'static Tabs {
        static T: OnceLock<Tabs> = OnceLock::new();
        T.get_or_init(tabs::<F256>)
    }
    fn words(s: &[Self]) -> std::borrow::Cow<'_, [Dg]> {
        unsafe { std::slice::from_raw_parts(s.as_ptr() as *const Dg, s.len()) }.into()
    }
    fn dot(a: &[Self], b: &[Self]) -> Self {
        unsafe {
            let mut s = [_mm_setzero_si128(); 9];
            for (x, y) in a.iter().zip(b) {
                let w = wide(x, y);
                for i in 0..9 {
                    s[i] = _mm_xor_si128(s[i], w[i]);
                }
            }
            red(s)
        }
    }
}

/// GF(2^16) = F2[X]/(X^16+X^5+X^3+X+1), for measuring field-size error terms.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct F16(pub u16);
impl Add for F16 {
    type Output = Self;
    fn add(self, o: Self) -> Self {
        F16(self.0 ^ o.0)
    }
}
impl AddAssign for F16 {
    fn add_assign(&mut self, o: Self) {
        self.0 ^= o.0;
    }
}
impl Mul for F16 {
    type Output = Self;
    #[inline]
    fn mul(self, o: Self) -> Self {
        let c = |a: u64, b: u64| unsafe {
            _mm_cvtsi128_si64(_mm_clmulepi64_si128(_mm_cvtsi64_si128(a as i64), _mm_cvtsi64_si128(b as i64), 0)) as u64
        };
        let p = c(self.0 as u64, o.0 as u64);
        let p = (p & 0xffff) ^ c(p >> 16, 0x2b);
        F16(((p & 0xffff) ^ c(p >> 16, 0x2b)) as u16)
    }
}
impl Fld for F16 {
    const BITS: usize = 16;
    const KBITS: usize = 16;
    const ZERO: Self = F16(0);
    const ONE: Self = F16(1);
    fn from_w(w: Dg) -> Self {
        F16(w[0] as u16)
    }
    fn to_w(&self) -> Dg {
        [self.0 as u64, 0, 0, 0]
    }
    fn mulk(self, k: u64) -> Self {
        self * F16(k as u16)
    }
    fn tabs() -> &'static Tabs {
        static T: OnceLock<Tabs> = OnceLock::new();
        T.get_or_init(tabs::<F16>)
    }
}

thread_local! { pub static CNT: Cell<[u64; 6]> = const { Cell::new([0; 6]) }; }
#[inline]
pub fn tick(i: usize, n: u64) {
    CNT.with(|c| {
        let mut v = c.get();
        v[i] += n;
        c.set(v)
    })
}
/// Runs f and returns [compressions, F x F, F x K, inversions, 256-bit cap selects, path swaps] made on this thread
/// (field counts need C<F>).
pub fn counted<R>(f: impl FnOnce() -> R) -> (R, [u64; 6]) {
    let a = CNT.with(|c| c.get());
    let r = f();
    let b = CNT.with(|c| c.get());
    (r, std::array::from_fn(|i| b[i] - a[i]))
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(transparent)]
pub struct C<F>(pub F);
impl<F: Fld> Add for C<F> {
    type Output = Self;
    #[inline]
    fn add(self, o: Self) -> Self {
        C(self.0 + o.0)
    }
}
impl<F: Fld> AddAssign for C<F> {
    #[inline]
    fn add_assign(&mut self, o: Self) {
        self.0 += o.0;
    }
}
impl<F: Fld> Mul for C<F> {
    type Output = Self;
    #[inline]
    fn mul(self, o: Self) -> Self {
        tick(1, 1);
        C(self.0 * o.0)
    }
}
impl<F: Fld> Fld for C<F> {
    const BITS: usize = F::BITS;
    const KBITS: usize = F::KBITS;
    const ZERO: Self = C(F::ZERO);
    const ONE: Self = C(F::ONE);
    fn from_w(w: Dg) -> Self {
        C(F::from_w(w))
    }
    fn to_w(&self) -> Dg {
        self.0.to_w()
    }
    fn mulk(self, k: u64) -> Self {
        tick(2, 1);
        C(self.0.mulk(k))
    }
    fn tabs() -> &'static Tabs {
        F::tabs()
    }
    fn inv(self) -> Self {
        tick(3, 1);
        C(self.0.inv())
    }
    fn words(s: &[Self]) -> std::borrow::Cow<'_, [Dg]> {
        F::words(unsafe { std::slice::from_raw_parts(s.as_ptr() as *const F, s.len()) })
    }
}
pub fn batch_inv<F: Fld>(v: &mut [F]) {
    let mut p = Vec::with_capacity(v.len());
    let mut a = F::ONE;
    for x in v.iter() {
        p.push(a);
        a = a * *x;
    }
    a = a.inv();
    for (x, q) in v.iter_mut().zip(p).rev() {
        let t = a * *x;
        *x = a * q;
        a = t;
    }
}
/// Test and prover randomness (BLAKE3 XOF).
pub struct Rng(blake3::OutputReader);
impl Rng {
    pub fn new(s: u64) -> Self {
        Rng(blake3::Hasher::new().update(&s.to_le_bytes()).finalize_xof())
    }
    pub fn w(&mut self) -> Dg {
        let mut b = [0u8; 32];
        self.0.fill(&mut b);
        unsafe { std::mem::transmute(b) }
    }
    pub fn f<F: Fld>(&mut self) -> F {
        F::from_w(self.w())
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.w()[0] % n as u64) as usize
    }
    pub fn fs<F: Fld>(&mut self, n: usize) -> Vec<F> {
        let mut b = vec![[0u64; 4]; n];
        self.0.fill(unsafe { std::slice::from_raw_parts_mut(b.as_mut_ptr() as *mut u8, 32 * n) });
        b.into_iter().map(F::from_w).collect()
    }
}
