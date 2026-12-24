//! The fields: F_q of ML-DSA with q = 8,380,417, F_P of the MPC with P = 240 q 2^13 + 1, and extensions of both, in
//! which MAC keys and random challenges lie.
//!
//! Shares are field elements, so sums, products, reduce and value do not branch on a value. pow and inv branch on the
//! exponent alone. small, from_i64 and the roots are for public values.
use core::ops::{Add, Mul, Neg, Sub};
#[cfg(not(lean))]
use std::sync::LazyLock;

use crate::secret::Secret;

/// ML-DSA's modulus.
pub const Q: u32 = 8_380_417;

/// The prime of the MPC, of 44 bits. It is 1 mod q, which lets shares move from mod P to mod q, and 1 mod 2^17.
pub const P: u64 = 240 * Q as u64 * (1 << 13) + 1;

/// A prime field, for code that serves both F_q and F_P.
pub trait Scalar:
    Copy
    + Default
    + PartialEq
    + Eq
    + Add<Output = Self>
    + Sub<Output = Self>
    + Mul<Output = Self>
    + Neg<Output = Self>
    + zeroize::DefaultIsZeroes
    + Send
    + Sync
    + 'static
{
    /// The prime.
    const MODULUS: u64;
    /// The bits of a value on the wire.
    const BITS: u32;
    /// The element 0.
    const ZERO: Self;
    /// The element 1.
    const ONE: Self;

    /// x mod the prime, with no branch on x.
    fn reduce(x: u64) -> Self;

    /// The element with residue x. If x is not below the prime, the caller must not read the result.
    fn residue(x: u64) -> Self;

    /// The inner product over the places of the shorter vector, which has fewer than 2^32.
    fn dot(a: &[Self], b: &[Self]) -> Self;

    /// The residue, from 0 to the prime less one.
    fn value(self) -> u64;

    /// x mod the prime, for a public x.
    fn small(x: i64) -> Self;

    /// The inverse, and zero for zero.
    fn inv(self) -> Self;
}

/// A prime field with an extension that is large enough for random linear checks. It is a trait of its own so that
/// code over Scalar alone names no extension.
pub trait Extended: Scalar {
    /// The extension.
    type Wide: Element<Self>;
}

impl Extended for Fq {
    type Wide = F8;
}

impl Extended for Fp {
    type Wide = F4;
}

/// An element of F_q, as its residue. It may be secret, so only a test build prints it.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[cfg_attr(any(test, feature = "testing"), derive(Debug))]
pub struct Fq(u32);

impl zeroize::DefaultIsZeroes for Fq {}

/// m if x is negative as a signed word, else 0, for |x| < 2^62 and m = 1 mod 4. The top two bits of x read 0 or 3, and
/// 0 - 3 lacks only bit 1, which m lacks too. A mask from the sign bit alone can compile to a branch.
#[inline(always)]
pub const fn if_negative(x: u64, m: u64) -> u64 {
    m & 0u64.wrapping_sub(x >> 62)
}

const _: () = assert!(Q % 4 == 1 && P % 4 == 1, "if_negative serves both fields");

/// x + q if x is negative as a signed word, else x.
fn plus_q_if_negative(x: u64) -> Fq {
    Fq(x.wrapping_add(if_negative(x, Q as u64)) as u32)
}

/// The length over which an inner product runs.
fn shorter<F>(a: &[F], b: &[F]) -> usize {
    if a.len() < b.len() { a.len() } else { b.len() }
}

impl Fq {
    /// The element 0.
    pub const ZERO: Self = Self(0);
    /// The element 1.
    pub const ONE: Self = Self(1);

    /// x mod q, for a public x.
    pub const fn from_i64(x: i64) -> Self {
        Self(((x % Q as i64 + Q as i64) % Q as i64) as u32)
    }

    /// x mod q, with no branch on x.
    #[inline]
    pub fn reduce(x: u64) -> Self {
        let k = ((x as u128 * (u64::MAX / Q as u64) as u128) >> 64) as u64;
        // k is the true quotient or one less, so x - k q lies below 2q.
        plus_q_if_negative((x - k * Q as u64).wrapping_sub(Q as u64))
    }

    /// The residue, in [0, q).
    pub const fn value(self) -> u32 {
        self.0
    }

    /// self^e, by squaring from the top bit of e down.
    pub fn pow(self, e: u32) -> Self {
        let (mut r, mut i) = (Self::ONE, u32::BITS - e.leading_zeros());
        while i > 0 {
            i -= 1;
            r = if e >> i & 1 == 1 { r * r * self } else { r * r };
        }
        r
    }

    /// The inverse, and zero for zero.
    pub fn inv(self) -> Self {
        self.pow(Q - 2)
    }

    /// The inner product over the places of the shorter vector.
    #[inline(never)]
    pub fn dot(a: &[Self], b: &[Self]) -> Self {
        // A product lies below 2^46, so one word holds a sum of 2^18 products.
        const BLOCK: usize = 1 << 18;
        let (count, mut whole, mut start) = (shorter(a, b), Self::ZERO, 0);
        while start < count {
            let end = if count - start > BLOCK { start + BLOCK } else { count };
            let (mut sum, mut i) = (0u64, start);
            while i < end {
                sum = sum.wrapping_add(a[i].0 as u64 * b[i].0 as u64);
                i += 1;
            }
            whole = whole + Self::reduce(sum);
            start = end;
        }
        whole
    }
}

impl Add for Fq {
    type Output = Self;
    fn add(self, o: Self) -> Self {
        plus_q_if_negative((self.0 as u64 + o.0 as u64).wrapping_sub(Q as u64))
    }
}

impl Sub for Fq {
    type Output = Self;
    fn sub(self, o: Self) -> Self {
        plus_q_if_negative((self.0 as u64).wrapping_sub(o.0 as u64))
    }
}

impl Mul for Fq {
    type Output = Self;
    fn mul(self, o: Self) -> Self {
        Self::reduce(self.0 as u64 * o.0 as u64)
    }
}

impl Neg for Fq {
    type Output = Self;
    fn neg(self) -> Self {
        Self::ZERO - self
    }
}

impl Scalar for Fq {
    const MODULUS: u64 = Q as u64;
    const BITS: u32 = 23;
    const ZERO: Self = Self(0);
    const ONE: Self = Self(1);

    fn reduce(x: u64) -> Self {
        Fq::reduce(x)
    }

    #[inline(always)]
    fn residue(x: u64) -> Self {
        Self(x as u32)
    }

    #[inline(always)]
    fn dot(a: &[Self], b: &[Self]) -> Self {
        Fq::dot(a, b)
    }

    fn value(self) -> u64 {
        self.0 as u64
    }

    fn small(x: i64) -> Self {
        Self::from_i64(x)
    }

    fn inv(self) -> Self {
        Fq::inv(self)
    }
}

/// An element of F_P, as its residue. It may be secret, so only a test build prints it.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[cfg_attr(any(test, feature = "testing"), derive(Debug))]
pub struct Fp(u64);

impl zeroize::DefaultIsZeroes for Fp {}

/// floor(2^104/P), for Barrett reduction.
const BARRETT: u64 = ((1 << 104) / P as u128) as u64;

/// 2^64 mod P, which folds the high word of a long sum.
const WORD: u128 = (1 << 64) % P as u128;

/// x mod P, for x below 2P.
#[inline(always)]
fn less_p(x: u64) -> u64 {
    let y = x.wrapping_sub(P);
    y.wrapping_add(if_negative(y, P))
}

impl Fp {
    /// The element 0.
    pub const ZERO: Self = Self(0);
    /// The element 1.
    pub const ONE: Self = Self(1);

    /// x mod P, for a public x.
    pub const fn from_i64(x: i64) -> Self {
        Self(((x % P as i64 + P as i64) % P as i64) as u64)
    }

    /// x mod P, for a public x of two words.
    #[cfg(any(test, feature = "testing"))]
    pub const fn from_i128(x: i128) -> Self {
        Self(x.rem_euclid(P as i128) as u64)
    }

    /// x mod P, with no branch on x.
    #[inline(always)]
    pub fn reduce(x: u64) -> Self {
        Self::reduce_wide(x as u128)
    }

    /// x mod P for x below 2^100, with no branch on x.
    #[inline(always)]
    pub fn reduce_wide(x: u128) -> Self {
        // The estimate lies below x/P by less than 1 + x/2^104 + 2^40/P < 2, so the rest lies below 2P.
        let estimate = (((x >> 40) as u64 as u128 * BARRETT as u128) >> 64) as u64;
        Self(less_p((x as u64).wrapping_sub(estimate.wrapping_mul(P))))
    }

    /// x mod P for x below 2^120, such as a long sum of products, with no branch on x.
    #[inline(always)]
    pub fn reduce_sum(x: u128) -> Self {
        Self::reduce_wide(((x >> 64) as u64 as u128 * WORD).wrapping_add(x as u64 as u128))
    }

    /// The product over the integers, so that a sum of products needs one reduction.
    #[inline(always)]
    pub fn times(self, o: Self) -> u128 {
        self.0 as u128 * o.0 as u128
    }

    /// The inner product over the places of the shorter vector, which has fewer than 2^32.
    #[inline(always)]
    pub fn dot(a: &[Self], b: &[Self]) -> Self {
        let (count, mut sum, mut i) = (shorter(a, b), 0u128, 0);
        while i < count {
            sum = sum.wrapping_add(a[i].times(b[i]));
            i += 1;
        }
        Self::reduce_sum(sum)
    }

    /// The element with residue x, which must lie below P.
    #[inline(always)]
    pub const fn residue(x: u64) -> Self {
        Self(x)
    }

    /// The residue, in [0, P).
    pub const fn value(self) -> u64 {
        self.0
    }

    /// The integer of least size with this residue.
    #[inline(always)]
    pub fn centred(self) -> i64 {
        self.0.wrapping_sub(if_negative((P / 2).wrapping_sub(self.0), P)) as i64
    }

    /// self^e, by squaring from the top bit of e down.
    pub fn pow(self, e: u64) -> Self {
        let (mut r, mut i) = (Self::ONE, u64::BITS - e.leading_zeros());
        while i > 0 {
            i -= 1;
            r = if e >> i & 1 == 1 { r * r * self } else { r * r };
        }
        r
    }

    /// The inverse, and zero for zero.
    pub fn inv(self) -> Self {
        self.pow(P - 2)
    }

    /// Whether the value is a quadratic non-residue. Zero is not one.
    #[cfg(any(test, feature = "testing"))]
    pub fn is_non_residue(self) -> bool {
        self.pow((P - 1) / 2) == -Self::ONE
    }
}

/// P - 1 = ODD 2^TWOS.
const TWOS: u32 = 17;
const ODD: u64 = 125_706_255;
/// The exponent (ODD - 1)/2, and the place of its top bit.
const HALF: u64 = (ODD - 1) / 2;
const HALF_TOP: u32 = 25;
/// The table has four slots for each square of the subgroup of order 2^17.
const SLOTS: usize = 1 << (TWOS + 1);

/// Each square t of the subgroup of order 2^17 with a c such that c^2 t = 1, by open addressing. One lookup takes the
/// place of the loop of Tonelli and Shanks. All entries are public.
#[cfg(not(lean))]
pub static P_INVERSE_ROOTS: LazyLock<Vec<(u64, u64)>> = LazyLock::new(inverse_root_table);

/// The squares are g^(2k) for k below 2^16, and their c are g^-k.
fn inverse_root_table() -> Vec<(u64, u64)> {
    // 7 is no square mod P, so g has order 2^17.
    let g = Fp(7).pow(ODD);
    let (mut table, g_inverse) = (vec![(0, 0); SLOTS], g.inv());
    let (mut t, mut c, mut k) = (Fp::ONE, Fp::ONE, 0);
    while k < SLOTS / 4 {
        place(&mut table, t, c);
        t = t * g * g;
        c = c * g_inverse;
        k += 1;
    }
    table
}

/// Puts t with its c in the first free slot.
fn place(table: &mut [(u64, u64)], t: Fp, c: Fp) {
    let slot = probe(table, t.0);
    table[slot] = (t.0, c.0);
}

fn slot_of(t: u64) -> usize {
    (t.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - TWOS - 1)) as usize
}

/// The first slot from slot_of(t) on that holds t or is empty.
fn probe(table: &[(u64, u64)], t: u64) -> usize {
    let mut slot = slot_of(t);
    while table[slot].0 != t && table[slot].0 != 0 {
        slot = (slot + 1) % SLOTS;
    }
    slot
}

/// x^HALF for eight values side by side, which hides the latency of the products.
fn half_powers(x: &[Fp; 8]) -> [Fp; 8] {
    // The top bit of HALF is set, so the power starts at x.
    let (mut w, mut bit) = (*x, HALF_TOP);
    while bit > 0 {
        bit -= 1;
        let odd = HALF >> bit & 1 == 1;
        let mut l = 0;
        while l < 8 {
            w[l] = if odd { w[l] * w[l] * x[l] } else { w[l] * w[l] };
            l += 1;
        }
    }
    w
}

impl Fp {
    /// The inverse of the square root below P/2, or None for 0 and for a non-residue. An opened square r^2 gives the
    /// hidden sign r/sqrt(r^2) this way. The value must be public.
    pub fn inverse_root(self) -> Option<Self> {
        self.inverse_root_from(self.pow(HALF))
    }

    /// The same for many values, with 0 in the place of None.
    pub fn inverse_roots(values: &[Self]) -> Vec<Self> {
        let (mut roots, whole, mut i) = (Vec::with_capacity(values.len()), values.len() / 8 * 8, 0);
        while i < whole {
            let x = [
                values[i],
                values[i + 1],
                values[i + 2],
                values[i + 3],
                values[i + 4],
                values[i + 5],
                values[i + 6],
                values[i + 7],
            ];
            let w = half_powers(&x);
            let mut l = 0;
            while l < 8 {
                roots.push(or_zero(x[l].inverse_root_from(w[l])));
                l += 1;
            }
            i += 8;
        }
        while i < values.len() {
            roots.push(or_zero(values[i].inverse_root()));
            i += 1;
        }
        roots
    }

    fn inverse_root_from(self, w: Self) -> Option<Self> {
        // With w = self^HALF, t = self^ODD lies in the subgroup, and is a square there just if self is a square. If
        // c^2 t = 1, then u = w c has u^2 self = 1.
        let t = (self * w * w).0;
        let table = table!(P_INVERSE_ROOTS, inverse_root_table);
        let (found, c) = table[probe(table, t)];
        if found == t && t != 0 {
            let u = w * Self(c);
            Some(if (u * self).0 > P / 2 { -u } else { u })
        } else {
            None
        }
    }

    /// The square root below P/2, or None for 0 and for a non-residue.
    #[cfg(any(test, feature = "testing"))]
    pub fn root(self) -> Option<Self> {
        self.inverse_root().map(|u| u * self)
    }
}

fn or_zero(x: Option<Fp>) -> Fp {
    match x {
        Some(x) => x,
        None => Fp::ZERO,
    }
}

impl Add for Fp {
    type Output = Self;
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        Self(less_p(self.0.wrapping_add(o.0)))
    }
}

impl Sub for Fp {
    type Output = Self;
    #[inline(always)]
    fn sub(self, o: Self) -> Self {
        let x = self.0.wrapping_sub(o.0);
        Self(x.wrapping_add(if_negative(x, P)))
    }
}

impl Mul for Fp {
    type Output = Self;
    #[inline(always)]
    fn mul(self, o: Self) -> Self {
        Self::reduce_wide(self.0 as u128 * o.0 as u128)
    }
}

impl Neg for Fp {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        Self::ZERO - self
    }
}

impl Scalar for Fp {
    const MODULUS: u64 = P;
    const BITS: u32 = 44;
    const ZERO: Self = Self(0);
    const ONE: Self = Self(1);

    fn reduce(x: u64) -> Self {
        Fp::reduce(x)
    }

    #[inline(always)]
    fn residue(x: u64) -> Self {
        Self(x)
    }

    #[inline(always)]
    fn dot(a: &[Self], b: &[Self]) -> Self {
        Fp::dot(a, b)
    }

    fn value(self) -> u64 {
        self.0
    }

    fn small(x: i64) -> Self {
        Self::from_i64(x)
    }

    fn inv(self) -> Self {
        Fp::inv(self)
    }
}

/// An element a_0 + a_1 Z + a_2 Z^2 + a_3 Z^3 of F4 = F_P[Z]/(Z^4 - 7).
#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[cfg_attr(any(test, feature = "testing"), derive(Debug))]
pub struct F4(pub [Fp; 4]);

impl zeroize::DefaultIsZeroes for F4 {}

impl F4 {
    /// The element 0.
    pub const ZERO: Self = Self([Fp::ZERO; 4]);
    /// The element 1.
    pub const ONE: Self = Self::of(Fp::ONE);

    /// An element of F_P, as an element of F4.
    pub const fn of(x: Fp) -> Self {
        Self([x, Fp::ZERO, Fp::ZERO, Fp::ZERO])
    }

    /// Element i of a vector of values, four to an element.
    pub fn at(values: &[Fp], i: usize) -> Self {
        Self([values[4 * i], values[4 * i + 1], values[4 * i + 2], values[4 * i + 3]])
    }

    /// Each value times x.
    #[inline(always)]
    pub fn scale(self, x: Fp) -> Self {
        Self([self.0[0] * x, self.0[1] * x, self.0[2] * x, self.0[3] * x])
    }

    /// self^e, by squaring from the top bit of e down.
    #[cfg(any(test, feature = "testing"))]
    pub fn pow(self, e: u64) -> Self {
        let (mut r, mut i) = (Self::ONE, u64::BITS - e.leading_zeros());
        while i > 0 {
            i -= 1;
            r = if e >> i & 1 == 1 { r * r * self } else { r * r };
        }
        r
    }

    /// The product with the element whose matrix this is, which serves many products by one element.
    #[inline(always)]
    pub fn under(self, matrix: &[[Fp; 4]; 4]) -> Self {
        let mut product = [Fp::ZERO; 4];
        let mut c = 0;
        while c < 4 {
            let (row, mut sum, mut s) = (&matrix[c], 0u128, 0);
            while s < 4 {
                sum = sum.wrapping_add(row[s].times(self.0[s]));
                s += 1;
            }
            product[c] = Fp::reduce_wide(sum);
            c += 1;
        }
        Self(product)
    }

    /// The matrix of the product with self: value c of self times b is the sum over s of entry (c, s) times b_s.
    pub fn matrix(self) -> [[Fp; 4]; 4] {
        let mut matrix = [[Fp::ZERO; 4]; 4];
        let mut c = 0;
        while c < 4 {
            let mut s = 0;
            while s < 4 {
                matrix[c][s] = if s <= c { self.0[c - s] } else { Fp(7) * self.0[4 + c - s] };
                s += 1;
            }
            c += 1;
        }
        matrix
    }
}

impl Add for F4 {
    type Output = Self;
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        Self([self.0[0] + o.0[0], self.0[1] + o.0[1], self.0[2] + o.0[2], self.0[3] + o.0[3]])
    }
}

impl Sub for F4 {
    type Output = Self;
    fn sub(self, o: Self) -> Self {
        Self([self.0[0] - o.0[0], self.0[1] - o.0[1], self.0[2] - o.0[2], self.0[3] - o.0[3]])
    }
}

impl Mul for F4 {
    type Output = Self;
    fn mul(self, o: Self) -> Self {
        o.under(&self.matrix())
    }
}

/// An element a_0 + a_1 Z + ... + a_7 Z^7 of F8 = F_q[Z]/(Z^8 - 5).
#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[cfg_attr(any(test, feature = "testing"), derive(Debug))]
pub struct F8(pub [Fq; 8]);

impl zeroize::DefaultIsZeroes for F8 {}

impl F8 {
    /// The element 0.
    pub const ZERO: Self = Self([Fq::ZERO; 8]);
    /// The element 1.
    pub const ONE: Self =
        Self([Fq::ONE, Fq::ZERO, Fq::ZERO, Fq::ZERO, Fq::ZERO, Fq::ZERO, Fq::ZERO, Fq::ZERO]);
}

impl Add for F8 {
    type Output = Self;
    fn add(self, o: Self) -> Self {
        let (a, b) = (&self.0, &o.0);
        Self([
            a[0] + b[0],
            a[1] + b[1],
            a[2] + b[2],
            a[3] + b[3],
            a[4] + b[4],
            a[5] + b[5],
            a[6] + b[6],
            a[7] + b[7],
        ])
    }
}

impl Sub for F8 {
    type Output = Self;
    fn sub(self, o: Self) -> Self {
        let (a, b) = (&self.0, &o.0);
        Self([
            a[0] - b[0],
            a[1] - b[1],
            a[2] - b[2],
            a[3] - b[3],
            a[4] - b[4],
            a[5] - b[5],
            a[6] - b[6],
            a[7] - b[7],
        ])
    }
}

impl Mul for F8 {
    type Output = Self;
    fn mul(self, o: Self) -> Self {
        // Value c is the inner product of row c of self's matrix with o.
        let mut product = [Fq::ZERO; 8];
        let mut c = 0;
        while c < 8 {
            let (mut row, mut s) = ([Fq::ZERO; 8], 0);
            while s < 8 {
                row[s] = if s <= c { self.0[c - s] } else { Fq(5) * self.0[8 + c - s] };
                s += 1;
            }
            product[c] = Fq::dot(&row, &o.0);
            c += 1;
        }
        Self(product)
    }
}

/// An extension of the prime field B.
pub trait Element<B>:
    Copy
    + PartialEq
    + Add<Output = Self>
    + Sub<Output = Self>
    + Mul<Output = Self>
    + zeroize::DefaultIsZeroes
    + Send
{
    /// The number of values of an element.
    const DEGREE: usize;

    /// The element 0.
    fn zero() -> Self;

    /// The element 1.
    fn one() -> Self;

    /// Element i of a vector of values, DEGREE to an element.
    fn read(values: &[B], i: usize) -> Self;

    /// Coefficient c.
    fn value(&self, c: usize) -> B;

    /// All coefficients, the constant first.
    fn values(&self) -> &[B];
}

impl Element<Fp> for F4 {
    const DEGREE: usize = 4;

    fn zero() -> Self {
        Self::ZERO
    }

    fn one() -> Self {
        Self::ONE
    }

    fn read(values: &[Fp], i: usize) -> Self {
        Self::at(values, i)
    }

    fn value(&self, c: usize) -> Fp {
        self.0[c]
    }

    fn values(&self) -> &[Fp] {
        &self.0
    }
}

impl Element<Fq> for F8 {
    const DEGREE: usize = 8;

    fn zero() -> Self {
        Self::ZERO
    }

    fn one() -> Self {
        Self::ONE
    }

    fn read(values: &[Fq], i: usize) -> Self {
        let v = &values[8 * i..8 * i + 8];
        Self([v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]])
    }

    fn value(&self, c: usize) -> Fq {
        self.0[c]
    }

    fn values(&self) -> &[Fq] {
        &self.0
    }
}

/// The powers of r in one block of weigh.
const BLOCK: usize = 256;

/// The sum of r^k times value k, for k from 1 on through first and then last. This is a random linear check with one
/// challenge r. It goes by blocks, so that most values meet a power from a table.
pub fn weigh<F: Scalar, W: Element<F>>(r: W, first: &[F], last: &[F]) -> W {
    let powers = Secret::new(powers_of(r));
    let rows = Secret::new(rows_of::<F, W>(&powers));
    let (sum, before) = weigh_blocks(&powers, &rows, first, W::zero(), W::one());
    weigh_blocks(&powers, &rows, last, sum, before).0
}

/// r^1 to r^BLOCK.
fn powers_of<W: Copy + Mul<Output = W>>(r: W) -> Vec<W> {
    let (mut powers, mut k) = (Vec::with_capacity(BLOCK), 1);
    powers.push(r);
    while k < BLOCK {
        let next = powers[k - 1] * r;
        powers.push(next);
        k += 1;
    }
    powers
}

/// Coefficient c of each power, in row c.
fn rows_of<F: Scalar, W: Element<F>>(powers: &[W]) -> Vec<F> {
    let (mut rows, mut c) = (Vec::with_capacity(W::DEGREE * BLOCK), 0);
    while c < W::DEGREE {
        let mut k = 0;
        while k < BLOCK {
            rows.push(powers[k].value(c));
            k += 1;
        }
        c += 1;
    }
    rows
}

/// The inner product of each row with a block.
fn dots_of<F: Scalar>(rows: &[F], block: &[F], degree: usize) -> Secret<Vec<F>> {
    let (mut dots, mut c) = (Secret::new(Vec::with_capacity(degree)), 0);
    while c < degree {
        dots.push(F::dot(&rows[c * BLOCK..c * BLOCK + BLOCK], block));
        c += 1;
    }
    dots
}

/// One vector of weigh. It gives the new sum and the power of r that stands before the next value.
fn weigh_blocks<F: Scalar, W: Element<F>>(
    powers: &[W],
    rows: &[F],
    vector: &[F],
    sum: W,
    before: W,
) -> (W, W) {
    let (mut sum, mut before, mut start) = (sum, before, 0);
    while start < vector.len() {
        let end = if vector.len() - start > BLOCK { start + BLOCK } else { vector.len() };
        let dots = dots_of(rows, &vector[start..end], W::DEGREE);
        sum = sum + before * W::read(&dots, 0);
        before = before * powers[end - start - 1];
        start = end;
    }
    (sum, before)
}

/// An element a_0 + a_1 Y + a_2 Y^2 of F3 = F_P[Y]/(Y^3 - 7), which is a field since 7 is no cube mod P. MAC keys lie
/// here, so that a forged MAC passes with chance P^-3.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[cfg_attr(any(test, feature = "testing"), derive(Debug))]
pub struct F3(pub [Fp; 3]);

impl zeroize::DefaultIsZeroes for F3 {}

impl F3 {
    /// The element 0.
    pub const ZERO: Self = Self([Fp::ZERO; 3]);
    /// The element 1.
    pub const ONE: Self = Self::of(Fp::ONE);
    /// The element Y.
    pub const Y: Self = Self([Fp::ZERO, Fp::ONE, Fp::ZERO]);

    /// An element of F_P, as an element of F3.
    pub const fn of(x: Fp) -> Self {
        Self([x, Fp::ZERO, Fp::ZERO])
    }

    /// Element i of a vector of values, three to an element.
    pub fn at(values: &[Fp], i: usize) -> Self {
        Self([values[3 * i], values[3 * i + 1], values[3 * i + 2]])
    }

    /// Each value times x.
    #[inline(always)]
    pub fn scale(self, x: Fp) -> Self {
        Self([self.0[0] * x, self.0[1] * x, self.0[2] * x])
    }

    /// The inverse, and zero for zero: the cofactors of the matrix of the product with self, over its determinant.
    #[cfg(any(test, feature = "testing"))]
    pub fn inv(self) -> Self {
        let ([a0, a1, a2], seven) = (self.0, Fp(7));
        let cofactors = [a0 * a0 - seven * a1 * a2, seven * a2 * a2 - a0 * a1, a1 * a1 - a0 * a2];
        let norm = a0 * cofactors[0] + seven * (a2 * cofactors[1] + a1 * cofactors[2]);
        Self(cofactors).scale(norm.inv())
    }
}

impl Add for F3 {
    type Output = Self;
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        Self([self.0[0] + o.0[0], self.0[1] + o.0[1], self.0[2] + o.0[2]])
    }
}

impl Sub for F3 {
    type Output = Self;
    #[inline(always)]
    fn sub(self, o: Self) -> Self {
        Self([self.0[0] - o.0[0], self.0[1] - o.0[1], self.0[2] - o.0[2]])
    }
}

impl Neg for F3 {
    type Output = Self;
    fn neg(self) -> Self {
        Self([-self.0[0], -self.0[1], -self.0[2]])
    }
}

impl Mul for F3 {
    type Output = Self;
    fn mul(self, o: Self) -> Self {
        let (a, b, seven) = (&self.0, &o.0, Fp(7));
        Self([
            a[0] * b[0] + seven * (a[1] * b[2] + a[2] * b[1]),
            a[0] * b[1] + a[1] * b[0] + seven * (a[2] * b[2]),
            a[0] * b[2] + a[1] * b[1] + a[2] * b[0],
        ])
    }
}

impl Element<Fp> for F3 {
    const DEGREE: usize = 3;

    fn zero() -> Self {
        Self::ZERO
    }

    fn one() -> Self {
        Self::ONE
    }

    fn read(values: &[Fp], i: usize) -> Self {
        Self::at(values, i)
    }

    fn value(&self, c: usize) -> Fp {
        self.0[c]
    }

    fn values(&self) -> &[Fp] {
        &self.0
    }
}

#[cfg(test)]
mod tests;
