//! K = GF(2^64), F = K[y]/(y^3 + y + 1), the Cantor basis and the two readings of a vector as a polynomial (G.1).
use std::ops::{Add, AddAssign, Mul, MulAssign};
use std::sync::OnceLock;

/// Carry-less product by shifts.
pub fn clmul_portable(a: u64, b: u64) -> u128 {
    let mut r = 0u128;
    for i in 0..64 {
        r ^= ((a as u128) << i) & 0u128.wrapping_sub((b >> i & 1) as u128);
    }
    r
}

#[cfg(all(target_arch = "x86_64", target_feature = "pclmulqdq"))]
#[inline(always)]
fn clmul(a: u64, b: u64) -> u128 {
    use std::arch::x86_64::*;
    unsafe { std::mem::transmute(_mm_clmulepi64_si128(_mm_cvtsi64_si128(a as i64), _mm_cvtsi64_si128(b as i64), 0)) }
}
#[cfg(not(all(target_arch = "x86_64", target_feature = "pclmulqdq")))]
#[inline(always)]
fn clmul(a: u64, b: u64) -> u128 {
    clmul_portable(a, b)
}

/// Reduction modulo x^64 + x^4 + x^3 + x + 1.
#[inline(always)]
pub fn reduce(p: u128) -> u64 {
    let fold = |h: u64| { let h = h as u128; h ^ h << 1 ^ h << 3 ^ h << 4 };
    let q = fold((p >> 64) as u64);
    p as u64 ^ q as u64 ^ fold((q >> 64) as u64) as u64
}
#[inline(always)]
pub fn kmul(a: u64, b: u64) -> u64 {
    reduce(clmul(a, b))
}
/// a^(2^64 - 2): the inverse, and 0 at 0.
pub fn kinv(a: u64) -> u64 {
    let (mut r, mut s) = (1, a);
    for _ in 1..64 {
        s = kmul(s, s);
        r = kmul(r, s);
    }
    r
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct F(pub [u64; 3]);
impl F {
    pub const ZERO: F = F([0; 3]);
    pub const ONE: F = F([1, 0, 0]);
    pub const Y: F = F([0, 1, 0]);
    pub fn k(a: u64) -> F { F([a, 0, 0]) }
    pub fn at(w: &[u64]) -> F { F([w[0], w[1], w[2]]) }
    pub fn is_zero(self) -> bool { self == F::ZERO }
    #[inline(always)]
    pub fn scale(self, k: u64) -> F { F(self.0.map(|a| kmul(a, k))) }
    #[inline(always)]
    pub fn square(self) -> F {
        let [a, b, c] = self.0.map(|x| kmul(x, x));
        F([a, c, b ^ c]) // y^4 = y^2 + y
    }
    /// self^(2^n)
    pub fn frob(self, n: usize) -> F { (0..n).fold(self, |x, _| x.square()) }
    pub fn pow(self, n: usize) -> F { (0..n).fold(F::ONE, |x, _| x * self) }
    /// The inverse, and 0 at 0: the two conjugates over K divided by the norm.
    pub fn inv(self) -> F {
        let c1 = self.frob(64);
        let t = c1 * c1.frob(64);
        t.scale(kinv((self * t).0[0]))
    }
}
impl Add for F {
    type Output = F;
    #[inline(always)]
    fn add(self, o: F) -> F { F([self.0[0] ^ o.0[0], self.0[1] ^ o.0[1], self.0[2] ^ o.0[2]]) }
}
impl AddAssign for F {
    #[inline(always)]
    fn add_assign(&mut self, o: F) { *self = *self + o }
}
impl Mul for F {
    type Output = F;
    #[inline(always)]
    fn mul(self, o: F) -> F {
        let (a, b) = (self.0, o.0);
        let mut c = [0u128; 5];
        for i in 0..3 { for j in 0..3 { c[i + j] ^= clmul(a[i], b[j]); } }
        F([reduce(c[0] ^ c[3]), reduce(c[1] ^ c[3] ^ c[4]), reduce(c[2] ^ c[4])]) // y^3 = y + 1
    }
}
impl MulAssign for F {
    #[inline(always)]
    fn mul_assign(&mut self, o: F) { *self = *self * o }
}
impl std::iter::Sum for F {
    fn sum<I: Iterator<Item = F>>(i: I) -> F { i.fold(F::ZERO, |a, b| a + b) }
}
impl std::iter::Product for F {
    fn product<I: Iterator<Item = F>>(i: I) -> F { i.fold(F::ONE, |a, b| a * b) }
}

/// eq(r, p) for one index p, low bit first; bits of p above r must be zero.
pub fn eq(r: &[F], p: usize) -> F {
    debug_assert!(p >> r.len() == 0);
    r.iter().enumerate().map(|(b, x)| if p >> b & 1 == 1 { *x } else { F::ONE + *x }).product()
}
/// eq(r, p) for all p.
pub fn eq_table(r: &[F]) -> Vec<F> {
    let mut t = vec![F::ONE];
    for x in r {
        let hi: Vec<F> = t.iter().map(|e| *e * *x).collect();
        for (e, h) in t.iter_mut().zip(&hi) { *e += *h; }
        t.extend(hi);
    }
    t
}
/// eq(a, b) for two points.
pub fn eq_points(a: &[F], b: &[F]) -> F {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(x, y)| F::ONE + *x + *y).product()
}
pub fn inner(a: &[F], b: &[F]) -> F { a.iter().zip(b).map(|(x, y)| *x * *y).sum() }
/// The multilinear extension at r of a vector extended by zeros.
pub fn extension(v: &[F], r: &[F]) -> F {
    assert!(v.len() <= 1 << r.len());
    inner(v, &eq_table(r))
}
/// Fixes the lowest variable of a table.
pub fn fold_low(v: &[F], x: F) -> Vec<F> {
    v.chunks(2).map(|p| { let q = *p.get(1).unwrap_or(&F::ZERO); p[0] + x * (p[0] + q) }).collect()
}

/// omega_(2^i): the root of Z^2 + Z = omega_(2^(i-1)) whose bit 0 is clear.
fn cantor() -> &'static [u64; 64] {
    static C: OnceLock<[u64; 64]> = OnceLock::new();
    C.get_or_init(|| {
        // Z^2 + Z = c by elimination on the images of the basis x^1..x^63
        let mut pivot = [(0u64, 0u64); 64];
        for i in 1..64 {
            let (mut v, mut z) = (kmul(1 << i, 1 << i) ^ 1 << i, 1u64 << i);
            while v != 0 {
                let t = 63 - v.leading_zeros() as usize;
                if pivot[t].0 == 0 { pivot[t] = (v, z); break; }
                (v, z) = (v ^ pivot[t].0, z ^ pivot[t].1);
            }
        }
        let mut c = [1u64; 64];
        for i in 1..64 {
            let (mut v, mut z) = (c[i - 1], 0);
            while v != 0 {
                let p = pivot[63 - v.leading_zeros() as usize];
                assert!(p.0 != 0);
                (v, z) = (v ^ p.0, z ^ p.1);
            }
            c[i] = z;
        }
        c
    })
}
/// The evaluation point with index i.
pub fn omega(i: u64) -> u64 { (0..64).filter(|b| i >> b & 1 == 1).fold(0, |s, b| s ^ cantor()[b]) }
/// s_0(z), ..., s_(n-1)(z), with s_0 = Z and s_(i+1) = s_i^2 + s_i.
pub fn subspace(z: F, n: usize) -> Vec<F> {
    let mut s = vec![];
    let mut x = z;
    for _ in 0..n { s.push(x); x = x.square() + x; }
    s
}
/// X_p for p < 2^len(s), from the values s_b.
pub fn basis_table(s: &[F]) -> Vec<F> {
    let mut t = vec![F::ONE];
    for x in s { let hi: Vec<F> = t.iter().map(|e| *e * *x).collect(); t.extend(hi); }
    t
}
/// The Lagrange basis on the first 64 points. The denominators are 1, since s_6 has derivative 1.
pub fn lagrange(z: F) -> Vec<F> {
    (0..64).map(|i| (0..64).filter(|j| *j != i).map(|j| z + F::k(omega(j))).product()).collect()
}
/// Coefficients in K of v in the basis 1, z, z^2, by Cramer's rule; zeros if z lies in K.
pub fn coordinates(z: F, v: F) -> [u64; 3] {
    let det = |c: [F; 3]| {
        let m = |i: usize, j: usize, k: usize| kmul(c[0].0[i], kmul(c[1].0[j], c[2].0[k]));
        m(0, 1, 2) ^ m(0, 2, 1) ^ m(1, 0, 2) ^ m(1, 2, 0) ^ m(2, 0, 1) ^ m(2, 1, 0)
    };
    let b = [F::ONE, z, z * z];
    let d = kinv(det(b));
    [0, 1, 2].map(|i| { let mut c = b; c[i] = v; kmul(det(c), d) })
}

/// f(0), ..., f(n - 1), on all cores.
pub fn parallel<T: Send>(n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let threads = std::thread::available_parallelism().map_or(1, |x| x.get()).min(n.max(1));
    let mut parts: Vec<Vec<(usize, T)>> = std::thread::scope(|s| {
        let jobs: Vec<_> = (0..threads).map(|t| { let f = &f; s.spawn(move || (t..n).step_by(threads).map(|i| (i, f(i))).collect()) }).collect();
        jobs.into_iter().map(|j| j.join().unwrap()).collect()
    });
    let mut all: Vec<(usize, T)> = parts.drain(..).flatten().collect();
    all.sort_by_key(|x| x.0);
    all.into_iter().map(|x| x.1).collect()
}

#[test]
fn laws() {
    let mut s = 1u64;
    let mut n = || { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); s ^ s >> 29 };
    for _ in 0..50 {
        let (x, y) = (n(), n());
        assert_eq!(clmul(x, y), clmul_portable(x, y));
        let (a, b, c) = (F([n(), n(), n()]), F([n(), n(), n()]), F([n(), n(), n()]));
        assert_eq!(a * (b + c), a * b + a * c);
        assert_eq!((a * b) * c, a * (b * c));
        assert_eq!(a.square(), a * a);
        assert_eq!(a * a.inv(), F::ONE);
        let v = coordinates(a, b);
        assert_eq!(F::k(v[0]) + a.scale(v[1]) + (a * a).scale(v[2]), b);
        assert_eq!(lagrange(a).into_iter().sum::<F>(), F::ONE);
    }
    assert_eq!(kmul(1 << 63, 2), 0x1b);
    assert_eq!(F::Y * F::Y * F::Y, F::Y + F::ONE);
    for i in 1..64 { let c = omega(1 << i); assert!(c & 1 == 0 && kmul(c, c) ^ c == omega(1 << (i - 1))); }
    for i in 0..64 { assert!(subspace(F::k(omega(i)), 7)[6].is_zero()); }
}
