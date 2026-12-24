//! K = GF(2^128) = F2[x]/(x^128 + x^7 + x^2 + x + 1), the field of the seal's challenges.
use std::arch::x86_64::*;
use std::ops::{Add, AddAssign, Mul, MulAssign};
use std::sync::OnceLock;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default, Hash)]
#[repr(C, align(16))]
pub struct K(pub u128);

impl K {
    pub const ZERO: K = K(0);
    pub const ONE: K = K(1);
    pub fn is_zero(self) -> bool {
        self.0 == 0
    }
    #[inline(always)]
    pub fn sq(self) -> K {
        self * self
    }
    /// The power 2^n.
    pub fn frob(self, n: usize) -> K {
        (0..n).fold(self, |x, _| x.sq())
    }
    /// The inverse, with 0 mapped to 0.
    pub fn inv(self) -> K {
        let (mut r, mut s) = (K::ONE, self);
        for _ in 1..128 {
            s = s.sq();
            r *= s;
        }
        r
    }
    pub fn bytes(self) -> [u8; 16] {
        self.0.to_le_bytes()
    }
}

impl Add for K {
    type Output = K;
    #[inline(always)]
    fn add(self, o: K) -> K {
        K(self.0 ^ o.0)
    }
}
impl AddAssign for K {
    #[inline(always)]
    fn add_assign(&mut self, o: K) {
        self.0 ^= o.0
    }
}
impl Mul for K {
    type Output = K;
    #[inline(always)]
    fn mul(self, o: K) -> K {
        unsafe {
            let (a, b): (__m128i, __m128i) = (std::mem::transmute(self), std::mem::transmute(o));
            let m = _mm_xor_si128(_mm_clmulepi64_si128(a, b, 1), _mm_clmulepi64_si128(a, b, 16));
            let lo = _mm_xor_si128(_mm_clmulepi64_si128(a, b, 0), _mm_slli_si128(m, 8));
            let hi = _mm_xor_si128(_mm_clmulepi64_si128(a, b, 17), _mm_srli_si128(m, 8));
            let p = _mm_set_epi64x(0, 0x87);
            let t = _mm_clmulepi64_si128(hi, p, 1);
            let hi = _mm_xor_si128(hi, _mm_srli_si128(t, 8));
            let lo = _mm_xor_si128(lo, _mm_slli_si128(t, 8));
            std::mem::transmute(_mm_xor_si128(lo, _mm_clmulepi64_si128(hi, p, 0)))
        }
    }
}
impl MulAssign for K {
    #[inline(always)]
    fn mul_assign(&mut self, o: K) {
        *self = *self * o
    }
}
impl std::iter::Sum for K {
    fn sum<I: Iterator<Item = K>>(i: I) -> K {
        i.fold(K::ZERO, |a, b| a + b)
    }
}

pub fn dot(a: &[K], b: &[K]) -> K {
    a.iter().zip(b).map(|(x, y)| *x * *y).sum()
}
/// eq(r, .) with the first coordinate on the top bit of the index.
pub fn eq_top(r: &[K]) -> Vec<K> {
    let mut t = vec![K::ONE];
    for x in r {
        let mut u = Vec::with_capacity(2 * t.len());
        for e in &t {
            let p = *e * *x;
            u.extend([*e + p, p]);
        }
        t = u;
    }
    t
}
/// eq(r, .) with the first coordinate on the low bit of the index.
pub fn eq_low(r: &[K]) -> Vec<K> {
    eq_top(&r.iter().rev().copied().collect::<Vec<_>>())
}
/// At least the first n entries of eq_low(r).
pub fn eq_prefix(r: &[K], n: usize) -> Vec<K> {
    let m = (n.next_power_of_two().trailing_zeros() as usize).min(r.len());
    let s = r[m..].iter().fold(K::ONE, |s, x| s * (*x + K::ONE));
    eq_low(&r[..m]).into_iter().map(|x| x * s).collect()
}
/// Inverses of nonzero elements.
pub fn inverses(v: &[K]) -> Vec<K> {
    let mut p: Vec<K> = v
        .iter()
        .scan(K::ONE, |s, x| {
            let o = *s;
            *s *= *x;
            Some(o)
        })
        .collect();
    let mut a = v.iter().fold(K::ONE, |s, x| s * *x).inv();
    for (o, x) in p.iter_mut().zip(v).rev() {
        *o *= a;
        a *= *x;
    }
    p
}
pub fn powers(x: K, n: usize) -> Vec<K> {
    std::iter::successors(Some(K::ONE), |p| Some(*p * x)).take(n).collect()
}
/// The value at r of a quadratic sum round with claim v and message (h0, h2).
pub fn quadratic(v: K, m: &[K], r: K) -> K {
    m[0] + r * (v + m[1] + r * m[1])
}

/// Solves linear systems over F2: an echelon basis of images, each with its preimage.
#[derive(Default)]
pub struct Solver(Vec<(u128, u128)>);
impl Solver {
    fn reduce(&self, mut t: u128, mut a: u128) -> (u128, u128) {
        for &(x, p) in &self.0 {
            if t ^ x < t {
                t ^= x;
                a ^= p;
            }
        }
        (t, a)
    }
    pub fn add(&mut self, image: u128, preimage: u128) {
        let (x, p) = self.reduce(image, preimage);
        if x != 0 {
            self.0.push((x, p));
            self.0.sort_by(|a, b| b.0.cmp(&a.0));
        }
    }
    pub fn solve(&self, t: u128) -> Option<u128> {
        let (r, a) = self.reduce(t, 0);
        (r == 0).then_some(a)
    }
}
/// The root of x^2 + x = c whose constant coefficient is zero.
pub fn artin_schreier(c: K) -> K {
    static S: OnceLock<Solver> = OnceLock::new();
    let s = S.get_or_init(|| {
        let mut s = Solver::default();
        for i in 1..128 {
            s.add((K(1 << i).sq() + K(1 << i)).0, 1 << i);
        }
        s
    });
    K(s.solve(c.0).expect("trace zero"))
}
/// The Cantor basis: b_0 = 1 and b_i^2 + b_i = b_(i-1). The first 2^k elements span GF(2^(2^k)).
pub fn cantor() -> &'static [K; 128] {
    static C: OnceLock<[K; 128]> = OnceLock::new();
    C.get_or_init(|| {
        let mut c = [K::ONE; 128];
        for i in 1..128 {
            c[i] = artin_schreier(c[i - 1]);
        }
        c
    })
}
/// The point with index x in the span of the Cantor basis.
pub fn point(x: u64) -> K {
    (0..64).filter(|i| x >> i & 1 == 1).map(|i| cantor()[i]).sum()
}

#[test]
fn field() {
    let a = K(0x1234_5678_9abc_def0_0fed_cba9_8765_4321);
    assert_eq!(a * a.inv(), K::ONE);
    assert_eq!(a.frob(128), a);
    assert_eq!(cantor()[63].frob(64), cantor()[63]);
    assert_eq!(eq_top(&[a, a.sq()]).into_iter().sum::<K>(), K::ONE);
}
