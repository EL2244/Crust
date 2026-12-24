//! The fields of the outer proof, section 1: K = GF(2^64), its extensions E2 and E4, and the helpers on them.
// Addition in a binary field is XOR.
#![allow(clippy::suspicious_arithmetic_impl)]
use core::ops::{Add, AddAssign, Mul, MulAssign};

/// The low word of X^64 modulo X^64 + X^4 + X^3 + X + 1.
const TAIL: u64 = 0x1b;

/// The carry-less product of two words, by windows of four bits of b over a table of the 16 multiples of a.
fn clmul(a: u64, b: u64) -> u128 {
    let mut t = [0u128; 16];
    for i in 1..16 {
        t[i] = if i % 2 == 0 { t[i / 2] << 1 } else { t[i - 1] ^ a as u128 };
    }
    let mut r = 0u128;
    for k in (0..16).rev() {
        r = (r << 4) ^ t[((b >> (4 * k)) & 15) as usize];
    }
    r
}

/// Reduces a product modulo X^64 + X^4 + X^3 + X + 1: the high word folds in twice, the second time by its top bits.
fn reduce(x: u128) -> u64 {
    let (lo, hi) = (x as u64, (x >> 64) as u64);
    let t = hi ^ (hi >> 60) ^ (hi >> 61) ^ (hi >> 63);
    lo ^ t ^ (t << 1) ^ (t << 3) ^ (t << 4)
}

/// What the verifiers need of a field of characteristic 2.
pub trait Field: Copy + PartialEq + Add<Output = Self> + Mul<Output = Self> + AddAssign + MulAssign {
    /// The element 0.
    const ZERO: Self;
    /// The element 1.
    const ONE: Self;
    /// A word of K as an element of the field.
    fn of(k: K) -> Self;
}

/// An element of K: bit i is the coefficient of X^i.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct K(pub u64);

/// An element z_0 + z_1 U of E2 = K[U]/(U^2 + X U + 1).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct E2(pub [K; 2]);

/// An element of E4 = K[Y]/(Y^4 + Y^3 + (X + 1) Y + 1), limbs lowest first.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct E4(pub [K; 4]);

impl Add for K {
    type Output = K;
    fn add(self, o: K) -> K {
        K(self.0 ^ o.0)
    }
}
impl Mul for K {
    type Output = K;
    fn mul(self, o: K) -> K {
        K(reduce(clmul(self.0, o.0)))
    }
}
impl AddAssign for K {
    fn add_assign(&mut self, o: K) {
        *self = *self + o;
    }
}
impl MulAssign for K {
    fn mul_assign(&mut self, o: K) {
        *self = *self * o;
    }
}
impl Field for K {
    const ZERO: K = K(0);
    const ONE: K = K(1);
    fn of(k: K) -> K {
        k
    }
}

impl K {
    /// X times the element: a shift and a fold of the top bit.
    pub fn times_x(self) -> K {
        K((self.0 << 1) ^ (TAIL & 0u64.wrapping_sub(self.0 >> 63)))
    }
}

impl Add for E2 {
    type Output = E2;
    fn add(self, o: E2) -> E2 {
        E2([self.0[0] + o.0[0], self.0[1] + o.0[1]])
    }
}
impl Mul for E2 {
    type Output = E2;
    /// U^2 = X U + 1.
    fn mul(self, o: E2) -> E2 {
        let (a, b) = (self.0, o.0);
        let top = a[1] * b[1];
        E2([a[0] * b[0] + top, a[0] * b[1] + a[1] * b[0] + top.times_x()])
    }
}
impl AddAssign for E2 {
    fn add_assign(&mut self, o: E2) {
        *self = *self + o;
    }
}
impl MulAssign for E2 {
    fn mul_assign(&mut self, o: E2) {
        *self = *self * o;
    }
}
impl Field for E2 {
    const ZERO: E2 = E2([K(0); 2]);
    const ONE: E2 = E2([K(1), K(0)]);
    fn of(k: K) -> E2 {
        E2([k, K(0)])
    }
}

impl E2 {
    /// Two words as an element, limb 0 first.
    pub fn from_words(w: &[u64]) -> E2 {
        E2([K(w[0]), K(w[1])])
    }
}

impl Add for E4 {
    type Output = E4;
    fn add(self, o: E4) -> E4 {
        let mut c = self.0;
        for i in 0..4 {
            c[i] += o.0[i];
        }
        E4(c)
    }
}
impl Mul for E4 {
    type Output = E4;
    /// Schoolbook product, then Y^4 = Y^3 + (X + 1) Y + 1 from the top down.
    fn mul(self, o: E4) -> E4 {
        let mut c = [K(0); 7];
        for i in 0..4 {
            for j in 0..4 {
                c[i + j] += self.0[i] * o.0[j];
            }
        }
        for d in (4..7).rev() {
            let t = c[d];
            c[d - 1] += t;
            c[d - 3] += t.times_x() + t;
            c[d - 4] += t;
        }
        E4([c[0], c[1], c[2], c[3]])
    }
}
impl AddAssign for E4 {
    fn add_assign(&mut self, o: E4) {
        *self = *self + o;
    }
}
impl MulAssign for E4 {
    fn mul_assign(&mut self, o: E4) {
        *self = *self * o;
    }
}
impl Field for E4 {
    const ZERO: E4 = E4([K(0); 4]);
    const ONE: E4 = E4([K(1), K(0), K(0), K(0)]);
    fn of(k: K) -> E4 {
        E4([k, K(0), K(0), K(0)])
    }
}

impl E4 {
    /// Four words as an element, limb 0 first.
    pub fn from_words(w: &[u64]) -> E4 {
        E4([K(w[0]), K(w[1]), K(w[2]), K(w[3])])
    }
    /// The four limbs as words.
    pub fn words(self) -> [u64; 4] {
        [self.0[0].0, self.0[1].0, self.0[2].0, self.0[3].0]
    }
    /// The element times a word of K.
    pub fn scale(self, k: K) -> E4 {
        E4([self.0[0] * k, self.0[1] * k, self.0[2] * k, self.0[3] * k])
    }
    /// frob^i: squaring i times.
    pub fn frob(self, i: usize) -> E4 {
        let mut r = self;
        for _ in 0..i {
            r *= r;
        }
        r
    }
    /// The square root, which is frob^255 in a field of 2^256 elements.
    pub fn sqrt(self) -> E4 {
        self.frob(255)
    }
    /// The inverse, x^(2^256 - 2); zero for zero.
    pub fn inverse(self) -> E4 {
        let mut r = E4::ONE;
        let mut b = self * self;
        for _ in 1..256 {
            r *= b;
            b *= b;
        }
        r
    }
}

/// The powers x^(2^i) for i < n: the points that R0 and link 1 build from one draw, and R6's leaf powers.
pub fn squares(x: E4, n: usize) -> Vec<E4> {
    let mut v = Vec::with_capacity(n);
    let mut p = x;
    for _ in 0..n {
        v.push(p);
        p *= p;
    }
    v
}

/// The element u of E4 with u^2 + X u + 1 = 0, in hexadecimal limbs.
const EMB_U: [u64; 4] = [0x8e599c5a232d87bc, 0x2adec2f6fb57d3df, 0xaab608238858a420, 0xc034656ab987bbf2];
/// The element a of E2 with Y^2 = emb(a) Y + emb(b).
pub const EMB_A: [u64; 2] = [0x18ef95c0b8a653e4, 0x800000000000000d];
/// The element b of E2 with Y^2 = emb(a) Y + emb(b).
pub const EMB_B: [u64; 2] = [0xc5c2c5b07b6f896c, 0xc034656ab987bbf2];

/// emb(z_0 + z_1 U) = z_0 + z_1 u, the embedding of E2 in E4.
pub fn emb(z: E2) -> E4 {
    E4::of(z.0[0]) + E4::from_words(&EMB_U).scale(z.0[1])
}

/// lam_rho(e) = (e_0 + e_2 b + e_3 a b) + rho (e_1 + e_2 a + e_3 (b + a^2)), which is E2-linear.
pub fn lam(rho: E2, e: E4) -> E2 {
    let (a, b) = (E2::from_words(&EMB_A), E2::from_words(&EMB_B));
    let e = e.0;
    let first = E2::of(e[0]) + b * E2::of(e[2]) + a * b * E2::of(e[3]);
    let second = E2::of(e[1]) + a * E2::of(e[2]) + (b + a * a) * E2::of(e[3]);
    first + rho * second
}

/// The Cantor basis: cb_63 is fixed, and cb_(i-1) = cb_i^2 + cb_i down to cb_0 = 1.
pub fn cantor_basis() -> [K; 64] {
    let mut cb = [K(0); 64];
    cb[63] = K(0x9dc338f8399031b4);
    for i in (1..64).rev() {
        cb[i - 1] = cb[i] * cb[i] + cb[i];
    }
    cb
}

/// cm(x): the sum of cb_i over the set bits i of x, by tables of bytes.
pub struct Cm {
    /// Entry 256 t + v is the sum of cb_(8 t + b) over the set bits b of v.
    bytes: Vec<K>,
}

impl Default for Cm {
    fn default() -> Self {
        Self::new()
    }
}

impl Cm {
    /// Builds the tables of bytes.
    pub fn new() -> Cm {
        let cb = cantor_basis();
        let mut bytes = vec![K(0); 8 * 256];
        for t in 0..8 {
            for v in 0..256 {
                let mut s = K(0);
                for b in 0..8 {
                    if (v >> b) & 1 == 1 {
                        s += cb[8 * t + b];
                    }
                }
                bytes[256 * t + v] = s;
            }
        }
        Cm { bytes }
    }
    /// cm(x).
    pub fn at(&self, x: u64) -> K {
        let mut s = K(0);
        for t in 0..8 {
            s += self.bytes[256 * t + ((x >> (8 * t)) & 0xff) as usize];
        }
        s
    }
}

/// eq(a, b) = prod_i (1 + a_i + b_i).
pub fn eq<F: Field>(a: &[F], b: &[F]) -> F {
    let mut r = F::ONE;
    for i in 0..a.len() {
        r *= F::ONE + a[i] + b[i];
    }
    r
}

/// eq(a, j), pairing bit i of the integer j with a_i.
pub fn eq_at<F: Field>(a: &[F], j: u64) -> F {
    let mut r = F::ONE;
    for i in 0..a.len() {
        r *= if i < 64 && (j >> i) & 1 == 1 { a[i] } else { F::ONE + a[i] };
    }
    r
}

/// The table of eq(a, j) for all j < 2^|a|.
pub fn eq_table<F: Field>(a: &[F]) -> Vec<F> {
    let mut t = vec![F::ONE];
    for i in 0..a.len() {
        let half = t.len();
        let mut next = vec![F::ZERO; 2 * half];
        for j in 0..half {
            next[j] = t[j] * (F::ONE + a[i]);
            next[j + half] = t[j] * a[i];
        }
        t = next;
    }
    t
}

/// sum_j eq(p, j) f_j: the multilinear extension of a table at a point.
pub fn extend<F: Field>(f: &[F], p: &[F]) -> F {
    let e = eq_table(p);
    let mut s = F::ZERO;
    for j in 0..f.len() {
        s += e[j] * f[j];
    }
    s
}
