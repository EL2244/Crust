//! The binary fields (tools 1; flat 2): K = GF(2^64), its extensions of degree 2, 3 and 4, and the helpers on points.
// Addition in a binary field is XOR.
#![allow(clippy::suspicious_arithmetic_impl, clippy::suspicious_op_assign_impl)]
use core::ops::{Add, AddAssign, Mul, MulAssign};

/// The bits of a 128-bit word whose place is a multiple of 5.
const FIFTHS: u128 = 0x21084210_84210842_10842108_42108421;

/// The carry-less product of two words. Each factor is cut into five parts of every fifth bit, so that the carries
/// of an integer product of two parts (a sum of at most 13 ones at a place) stay in the four places between.
fn clmul(a: u64, b: u64) -> u128 {
    let part = |x: u64, i: usize| u128::from(x & (FIFTHS << i) as u64);
    let mut product = 0;
    for k in 0..5 {
        let mut sum = 0;
        for i in 0..5 {
            sum ^= part(a, i) * part(b, (k + 5 - i) % 5);
        }
        product |= sum & (FIFTHS << k);
    }
    product
}

/// Reduces a product modulo X^64 + X^4 + X^3 + X + 1. The high word folds in twice, the second time by its top bits.
fn reduce(x: u128) -> K {
    let (low, high) = (x as u64, (x >> 64) as u64);
    let t = high ^ (high >> 60) ^ (high >> 61) ^ (high >> 63);
    K(low ^ t ^ (t << 1) ^ (t << 3) ^ (t << 4))
}

/// An element of K: bit i is the coefficient of X^i.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct K(pub u64);

impl Add for K {
    type Output = K;
    fn add(self, o: K) -> K {
        K(self.0 ^ o.0)
    }
}
impl AddAssign for K {
    fn add_assign(&mut self, o: K) {
        self.0 ^= o.0;
    }
}
impl Mul for K {
    type Output = K;
    fn mul(self, o: K) -> K {
        reduce(clmul(self.0, o.0))
    }
}
impl K {
    /// X times the element.
    fn times_x(self) -> K {
        reduce(u128::from(self.0) << 1)
    }
    /// The e-th power.
    pub fn pow(self, e: u64) -> K {
        E([self]).pow(e.into()).0[0]
    }
}

/// An element of the extension of K of degree D, as its limbs, lowest first. Degree 1 is K itself.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct E<const D: usize>(pub [K; D]);
/// K[U]/(U^2 + X U + 1).
pub type E2 = E<2>;
/// K[Y]/(Y^3 + Y + 1).
pub type E3 = E<3>;
/// K[Y]/(Y^4 + Y^3 + (X + 1) Y + 1).
pub type E4 = E<4>;

impl<const D: usize> Add for E<D> {
    type Output = Self;
    fn add(mut self, o: Self) -> Self {
        self += o;
        self
    }
}
impl<const D: usize> AddAssign for E<D> {
    fn add_assign(&mut self, o: Self) {
        for i in 0..D {
            self.0[i] += o.0[i];
        }
    }
}
impl<const D: usize> Mul for E<D> {
    type Output = Self;
    fn mul(self, o: Self) -> Self {
        let mut c = [0u128; 7];
        for i in 0..D {
            for j in 0..D {
                c[i + j] ^= clmul(self.0[i].0, o.0[j].0);
            }
        }
        Self::folded(c)
    }
}
impl<const D: usize> MulAssign for E<D> {
    fn mul_assign(&mut self, o: Self) {
        *self = *self * o;
    }
}
impl<const D: usize> core::iter::Sum for E<D> {
    fn sum<I: Iterator<Item = Self>>(terms: I) -> Self {
        terms.fold(Self::ZERO, |a, b| a + b)
    }
}
impl<const D: usize> core::iter::Product for E<D> {
    fn product<I: Iterator<Item = Self>>(factors: I) -> Self {
        factors.fold(Self::ONE, |a, b| a * b)
    }
}

impl<const D: usize> E<D> {
    /// The element 0.
    pub const ZERO: Self = E([K(0); D]);
    /// The element 1.
    pub const ONE: Self = Self::of(K(1));
    /// A word of K as an element.
    pub const fn of(k: K) -> Self {
        let mut limbs = [K(0); D];
        limbs[0] = k;
        E(limbs)
    }
    /// The first D words as an element.
    pub fn from_words(words: &[u64]) -> Self {
        E(core::array::from_fn(|i| K(words[i])))
    }
    /// The limbs as words.
    pub fn words(self) -> [u64; D] {
        self.0.map(|k| k.0)
    }
    /// The generator over K, which the text calls U or Y.
    pub fn generator() -> Self {
        Self::from_words(&[0, 1, 0, 0])
    }
    /// A polynomial of degree up to 2 D - 2 modulo the field's own, from the top down.
    fn folded(wide: [u128; 7]) -> Self {
        let mut c = [K(0); 7];
        for i in 0..2 * D - 1 {
            c[i] = reduce(wide[i]);
        }
        for d in (D..2 * D - 1).rev() {
            let t = c[d];
            c[d - D] += t;
            match D {
                2 => c[d - 1] += t.times_x(),
                3 => c[d - 2] += t,
                _ => {
                    c[d - 1] += t;
                    c[d - 3] += t.times_x() + t
                }
            }
        }
        E(core::array::from_fn(|i| c[i]))
    }
    /// The element times a word of K.
    pub fn scale(self, k: K) -> Self {
        E(self.0.map(|limb| limb * k))
    }
    /// frob: the square, in which the mixed terms cancel.
    pub fn square(self) -> Self {
        let mut c = [0u128; 7];
        for i in 0..D {
            c[2 * i] = clmul(self.0[i].0, self.0[i].0);
        }
        Self::folded(c)
    }
    /// frob^i.
    pub fn frob(self, i: usize) -> Self {
        (0..i).fold(self, |x, _| x.square())
    }
    /// The square root, which is frob^(64 D - 1).
    pub fn sqrt(self) -> Self {
        self.frob(64 * D - 1)
    }
    /// The inverse x^(2^(64 D) - 2), which is zero for zero.
    pub fn inverse(self) -> Self {
        squares(self, 64 * D)[1..].iter().copied().product()
    }
    /// The e-th power.
    pub fn pow(self, e: u128) -> Self {
        let powers = squares(self, 128 - e.leading_zeros() as usize);
        (0..powers.len()).filter(|i| (e >> i) & 1 == 1).map(|i| powers[i]).product()
    }
}

/// x^(2^i) for i < n.
pub fn squares<const D: usize>(x: E<D>, n: usize) -> Vec<E<D>> {
    core::iter::successors(Some(x), |y| Some(y.square())).take(n).collect()
}

/// x^i for i < n.
pub fn powers<const D: usize>(x: E<D>, n: usize) -> Vec<E<D>> {
    core::iter::successors(Some(E::ONE), |y| Some(*y * x)).take(n).collect()
}

/// emb(z_0 + z_1 U) = z_0 + z_1 u, the embedding of E2 in E4.
pub fn emb(z: E2) -> E4 {
    let u = [0x8e599c5a232d87bc, 0x2adec2f6fb57d3df, 0xaab608238858a420, 0xc034656ab987bbf2];
    E::of(z.0[0]) + E::from_words(&u).scale(z.0[1])
}

/// lam_rho(e), an E2-linear map from E4 to E2. On the image of emb it is the inverse of emb.
pub fn lam(rho: E2, e: E4) -> E2 {
    let a = E::from_words(&[0x18ef95c0b8a653e4, 0x800000000000000d]);
    let b = E::from_words(&[0xc5c2c5b07b6f896c, 0xc034656ab987bbf2]);
    let first = E::of(e.0[0]) + b.scale(e.0[2]) + (a * b).scale(e.0[3]);
    let second = E::of(e.0[1]) + a.scale(e.0[2]) + (b + a * a).scale(e.0[3]);
    first + rho * second
}

/// The Cantor basis cb_0, ..., cb_63.
pub fn cantor_basis() -> [K; 64] {
    let mut cb = [K(0x9dc338f8399031b4); 64];
    for i in (1..64).rev() {
        cb[i - 1] = cb[i] * cb[i] + cb[i];
    }
    cb
}

/// cm(x): the sum of cb_i over the set bits i of x.
pub fn cm(cb: &[K; 64], x: u64) -> K {
    (0..64).filter(|i| (x >> i) & 1 == 1).fold(K(0), |sum, i| sum + cb[i])
}

/// The weight of row x of the code on a table, at the point p (tools 4).
pub fn row_weight<const D: usize>(cb: &[K; 64], p: &[E<D>], x: u64) -> E<D> {
    (0..p.len()).map(|b| E::ONE + p[b] + p[b].scale(cm(cb, x >> b))).product()
}

/// eq(a, b) for two points of one length.
pub fn eq<const D: usize>(a: &[E<D>], b: &[E<D>]) -> E<D> {
    debug_assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(x, y)| E::ONE + *x + *y).product()
}

/// eq(a, j) for an integer j below 2^|a|.
pub fn eq_at<const D: usize>(a: &[E<D>], j: usize) -> E<D> {
    debug_assert_eq!(j >> a.len(), 0);
    (0..a.len()).map(|i| if (j >> i) & 1 == 1 { a[i] } else { E::ONE + a[i] }).product()
}

/// eq(a, j) for all j below 2^|a|.
pub fn eq_table<const D: usize>(a: &[E<D>]) -> Vec<E<D>> {
    let mut table = vec![E::ONE];
    for x in a {
        for j in 0..table.len() {
            let high = table[j] * *x;
            table[j] += high;
            table.push(high);
        }
    }
    table
}

/// sum_i a_i b_i, over the shorter list.
pub fn inner<const D: usize>(a: &[E<D>], b: &[E<D>]) -> E<D> {
    a.iter().zip(b).map(|(x, y)| *x * *y).sum()
}

/// f~(p), for a table f that is zero past its end.
pub fn extend<const D: usize>(f: &[E<D>], p: &[E<D>]) -> E<D> {
    inner(f, &eq_table(p))
}

/// The extension at ps of the bit weights X^b, which read 64 bits as a word of K.
pub fn word_weight<const D: usize>(ps: &[E<D>]) -> E<D> {
    (0..6).map(|k| E::ONE + ps[k].scale(K(1 ^ (1 << (1 << k))))).product()
}

/// sum_b weights[b] bit_b(word).
pub fn bit_sum<const D: usize>(weights: &[E<D>], word: u64) -> E<D> {
    (0..64).filter(|b| (word >> b) & 1 == 1).map(|b| weights[b]).sum()
}

/// sum_(i<64) weights[i] sum_z X^z frob^i(slices[z]): the ring switch, from claims on 64 bits to one on words.
pub fn ring_switch<const D: usize>(weights: &[E<D>], slices: &[E<D>]) -> E<D> {
    let (mut f, mut total) = (slices.to_vec(), E::ZERO);
    for i in 0..64 {
        total += weights[i] * (0..64).map(|z| f[z].scale(K(1 << z))).sum();
        f = f.iter().map(|x| x.square()).collect();
    }
    total
}

/// sum_(i<64) weights[i] eq(frob^i(point), at): the weight that the ring switch leaves on the table of words.
pub fn switched_weight<const D: usize>(weights: &[E<D>], point: &[E<D>], at: &[E<D>]) -> E<D> {
    let (mut f, mut total) = (point.to_vec(), E::ZERO);
    for i in 0..64 {
        total += weights[i] * eq(&f, at);
        f = f.iter().map(|x| x.square()).collect();
    }
    total
}

/// The powers of one base, by windows of eight bits of the exponent.
pub struct Windows<const D: usize>(Vec<Vec<E<D>>>);

impl<const D: usize> Windows<D> {
    /// The tables for exponents of up to this many bits.
    pub fn new(base: E<D>, bits: usize) -> Self {
        Windows((0..bits.div_ceil(8)).map(|i| powers(base.frob(8 * i), 256)).collect())
    }
    /// The base to the power e.
    pub fn pow(&self, e: u128) -> E<D> {
        debug_assert_eq!(e >> (8 * self.0.len()), 0);
        let mut power = self.0[0][(e & 255) as usize];
        for i in 1..self.0.len() {
            power *= self.0[i][((e >> (8 * i)) & 255) as usize];
        }
        power
    }
}
