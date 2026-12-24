//! Field arithmetic for the engine: F_q of ML-DSA with q = 8,380,417, F_P with P = 240 q 2^13 + 1, and their
//! extensions, in which the coins of the check and of resharing lie.
//!
//! Shares are field elements, so sums, differences, negation, products, `reduce` and `value` hold no branch
//! on a value, and their wrapping forms leave overflow checks nothing to test. `pow` and `inv` branch only
//! on the exponent. `small`, `inverse_root` and `inverse_roots` are for public values alone.
//!
//! The code uses loops over indices and no closures, so that it translates to Lean.
use core::ops::{Add, Mul, Neg, Sub};

use crate::secret::Secret;

/// The modulus q of ML-DSA.
pub const Q: u32 = 8_380_417;

/// The prime P = 240 q 2^13 + 1, of 44 bits, over which the MPC computes.
pub const P: u64 = 240 * Q as u64 * (1 << 13) + 1;

/// The operations that the deal, the Fit test and the wire format need from a prime field.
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
    const MODULUS: u64;
    /// The number of bits of a value on the wire.
    const BITS: u32;
    const ZERO: Self;
    const ONE: Self;

    /// x mod the modulus, with no branch on x.
    fn reduce(x: u64) -> Self;

    /// The element whose residue is x. An x at or above the modulus gives a value that nothing may read.
    fn residue(x: u64) -> Self;

    /// The sum of the products of two vectors, place by place, over the places of the shorter, which must
    /// have fewer than 2^32 places.
    fn dot(a: &[Self], b: &[Self]) -> Self;

    /// The residue, in [0, modulus).
    fn value(self) -> u64;

    /// x mod the modulus, for a public x.
    fn small(x: i64) -> Self;

    /// The inverse, and zero for zero.
    fn inv(self) -> Self;
}

/// A prime field together with the extension field in which the check's coins weigh its values. `Wide` lies
/// in a trait of its own so that code generic over `Scalar` alone translates to Lean.
pub trait Extended: Scalar {
    type Wide: Element<Self>;
}

impl Extended for Fq {
    type Wide = Kq;
}

impl Extended for Fp {
    type Wide = Kp;
}

/// An element of F_q, held as its residue in [0, q). It may be secret, so it does not derive `Debug`.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Fq(u32);

impl zeroize::DefaultIsZeroes for Fq {}

/// Returns m if x, read as a signed word, is negative, and 0 otherwise, for x of size below 2^62 and m that
/// is 1 mod 4. The top two bits of such an x are 0 or 3, and 0 - 3 differs from all ones only in bit 1, which
/// m lacks. The result is an arithmetic mask rather than a choice between two values, so no jump depends on
/// x.
#[inline(always)]
pub const fn if_negative(x: u64, m: u64) -> u64 {
    m & 0u64.wrapping_sub(x >> 62)
}

const _: () = assert!(Q % 4 == 1 && P % 4 == 1, "if_negative serves both fields");

/// x + q if x, read as a signed number of size below 2^62, is negative, and x otherwise.
fn plus_q_if_negative(x: u64) -> Fq {
    Fq(x.wrapping_add(if_negative(x, Q as u64)) as u32)
}

/// The length of the shorter of two vectors, over whose places a dot product sums.
fn shorter<F>(a: &[F], b: &[F]) -> usize {
    if a.len() < b.len() { a.len() } else { b.len() }
}

impl Fq {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    /// x mod q, for a public x. The first remainder lies in (-q, q), so adding q gives a positive value that
    /// does not overflow.
    pub const fn from_i64(x: i64) -> Self {
        Self(((x % Q as i64 + Q as i64) % Q as i64) as u32)
    }

    /// x mod q, with no branch on x.
    #[inline]
    pub fn reduce(x: u64) -> Self {
        // The quotient k is the true one or one less, so x - k q lies below 2q.
        let k = ((x as u128 * (u64::MAX / Q as u64) as u128) >> 64) as u64;
        plus_q_if_negative(x.wrapping_sub(k.wrapping_mul(Q as u64)).wrapping_sub(Q as u64))
    }

    /// The residue, in [0, q).
    pub const fn value(self) -> u32 {
        self.0
    }

    /// self^e, by squaring from the top bit of e down. It branches on e alone.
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

    /// The sum of the products of two vectors, place by place, over the places of the shorter, which must
    /// have fewer than 2^32 places.
    #[inline(never)]
    pub fn dot(a: &[Self], b: &[Self]) -> Self {
        // A product lies below 2^46, so one u64 holds the sum of 2^18 of them. Each block of 2^18 products is
        // reduced on its own.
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

/// An element of F_P, held as its residue in [0, P). It may be secret, so it does not derive `Debug`.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Fp(u64);

impl zeroize::DefaultIsZeroes for Fp {}

/// floor(2^104/P), for the reduction of a product.
const BARRETT: u64 = ((1 << 104) / P as u128) as u64;

/// 2^64 mod P, for the reduction of a long sum.
const WORD: u128 = (1 << 64) % P as u128;

/// x - P if that is not negative, and x otherwise, for x below 2P.
#[inline(always)]
fn less_p(x: u64) -> u64 {
    let y = x.wrapping_sub(P);
    y.wrapping_add(if_negative(y, P))
}

impl Fp {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    /// x mod P, for a public x. The first remainder lies in (-P, P), so adding P gives a positive value that
    /// does not overflow.
    pub const fn from_i64(x: i64) -> Self {
        Self(((x % P as i64 + P as i64) % P as i64) as u64)
    }

    /// x mod P, with no branch on x.
    #[inline(always)]
    pub fn reduce(x: u64) -> Self {
        Self::reduce_wide(x as u128)
    }

    /// x mod P for x below 2^100, with no branch on x.
    #[inline(always)]
    pub fn reduce_wide(x: u128) -> Self {
        // With x = x_1 2^40 + x_0, the estimate floor(x_1 BARRETT/2^64) lies below x/P by less than 1 +
        // x_1/2^64 + 2^40/P, which is under 2. So it is floor(x/P) or one less, and the remainder lies below
        // 2P.
        let estimate = (((x >> 40) as u64 as u128 * BARRETT as u128) >> 64) as u64;
        Self(less_p((x as u64).wrapping_sub(estimate.wrapping_mul(P))))
    }

    /// x mod P for x below 2^120, such as a long sum of products, with no branch on x.
    #[inline(always)]
    pub fn reduce_sum(x: u128) -> Self {
        Self::reduce_wide(((x >> 64) as u64 as u128 * WORD).wrapping_add(x as u64 as u128))
    }

    /// The product as an integer, which a sum accumulates before its single reduction.
    #[inline(always)]
    pub fn times(self, o: Self) -> u128 {
        self.0 as u128 * o.0 as u128
    }

    /// The sum of the products of two vectors, place by place, over the places of the shorter, which must
    /// have fewer than 2^32 places.
    #[inline(always)]
    pub fn dot(a: &[Self], b: &[Self]) -> Self {
        let (count, mut sum, mut i) = (shorter(a, b), 0u128, 0);
        while i < count {
            sum = sum.wrapping_add(a[i].times(b[i]));
            i += 1;
        }
        Self::reduce_sum(sum)
    }

    /// The element whose residue is x, which must lie below P.
    #[inline(always)]
    pub const fn residue(x: u64) -> Self {
        Self(x)
    }

    /// The residue, in [0, P).
    pub const fn value(self) -> u64 {
        self.0
    }

    /// The integer of least absolute value with this residue, with no branch on the value.
    #[inline(always)]
    pub fn centred(self) -> i64 {
        self.0.wrapping_sub(if_negative((P / 2).wrapping_sub(self.0), P)) as i64
    }

    /// self^e, by squaring from the top bit of e down. It branches on e alone.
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
}

/// P - 1 = 15 q 2^17: `TWOS` is the power of 2 in P - 1 and `ODD` the odd part, 15 q. Both are written out
/// by hand, and a test compares them with P.
const TWOS: u32 = 17;
const ODD: u64 = 125_706_255;
/// The exponent (ODD - 1)/2 used for an inverse root, and the position of its top bit.
const HALF: u64 = (ODD - 1) / 2;
const HALF_TOP: u32 = 25;
/// The table has four slots for each square of the subgroup.
const SLOTS: usize = 1 << (TWOS + 1);

/// The squares t of the subgroup of order 2^17 of F_P, each with a c such that c^2 t = 1, in an
/// open-addressing table. These values are public.
pub static P_INVERSE_ROOTS: std::sync::LazyLock<Vec<(u64, u64)>> =
    std::sync::LazyLock::new(inverse_root_table);

/// Builds the table of `P_INVERSE_ROOTS`. For a generator g of the subgroup, the squares are g^(2k) for k
/// below 2^16, and their c are g^-k.
fn inverse_root_table() -> Vec<(u64, u64)> {
    // 7 is not a square mod P, so g = 7^ODD has order 2^17.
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

/// Stores t with its c in the slot that `probe` finds. It is a separate function so that the loop that fills
/// the table holds no borrow of the table across an iteration.
fn place(table: &mut [(u64, u64)], t: Fp, c: Fp) {
    let slot = probe(table, t.0);
    table[slot] = (t.0, c.0);
}

fn slot_of(t: u64) -> usize {
    (t.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - TWOS - 1)) as usize
}

/// The first slot from `slot_of(t)` on, in order, whose key is t or 0. No key repeats while the table is
/// built, so the probe then stops at the first empty slot.
fn probe(table: &[(u64, u64)], t: u64) -> usize {
    let mut slot = slot_of(t);
    while table[slot].0 != t && table[slot].0 != 0 {
        slot = (slot + 1) % SLOTS;
    }
    slot
}

/// x^HALF for eight values side by side, since each product in one chain waits for the previous one.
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
    /// The inverse of the square root below P/2, or None for 0 and for a non-residue. It branches on the
    /// value, so it is for public values alone.
    pub fn inverse_root(self) -> Option<Self> {
        self.inverse_root_from(self.pow(HALF))
    }

    /// The same for each of many values, with 0 in place of None, since no inverse is 0. The powers of eight
    /// values are taken side by side.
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
        // For w = self^((ODD - 1)/2), t = self w^2 = self^ODD lies in the subgroup of order 2^17, and it is a
        // square there exactly if self is a square. If c^2 t = 1, then u = w c has u^2 self = 1, and u self
        // is a root of self.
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
}

/// The value, or 0 for None.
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

/// An element a_0 + a_1 Z + ... + a_(D - 1) Z^(D - 1) of F\[Z\]/(Z^D - C). This is a field for each power of two D,
/// with C = 7 over F_P and C = 5 over F_q, since neither C nor -C is a square there.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Ext<F, const D: usize, const C: usize>(pub [F; D]);

/// The fields of the check's coins over F_P and over F_q, which the specification calls E and E_q.
pub type Kp = Ext<Fp, 8, 7>;
pub type Kq = Ext<Fq, 16, 5>;
/// The fields of a resharing's coin and blinds, of degree 16 over F_P and 32 over F_q. The Agree test of a
/// resharing weighs the moved key by this coin. The specification calls them E' and E'_q.
pub type Lp = Ext<Fp, 16, 7>;
pub type Lq = Ext<Fq, 32, 5>;

impl<F: Scalar, const D: usize, const C: usize> Default for Ext<F, D, C> {
    fn default() -> Self {
        Self::zero()
    }
}

impl<F: Scalar, const D: usize, const C: usize> zeroize::DefaultIsZeroes for Ext<F, D, C> {}

impl<F: Scalar, const D: usize, const C: usize> Ext<F, D, C> {
    pub fn zero() -> Self {
        Self([F::ZERO; D])
    }

    /// An element of the base field, as an element of the extension.
    pub fn of(x: F) -> Self {
        let mut values = [F::ZERO; D];
        values[0] = x;
        Self(values)
    }

    /// Element i of a vector of values, D to an element.
    pub fn at(values: &[F], i: usize) -> Self {
        let mut own = [F::ZERO; D];
        own.copy_from_slice(&values[D * i..D * i + D]);
        Self(own)
    }

    /// Each value times x.
    #[inline(always)]
    pub fn scale(self, x: F) -> Self {
        let mut values = self.0;
        for c in 0..D {
            values[c] = values[c] * x;
        }
        Self(values)
    }

    /// The product with the element whose matrix is given.
    #[inline(always)]
    pub fn under(self, matrix: &[[F; D]; D]) -> Self {
        let mut product = [F::ZERO; D];
        for c in 0..D {
            product[c] = F::dot(&matrix[c], &self.0);
        }
        Self(product)
    }

    /// Row c of the matrix of the product with self.
    fn row(&self, c: usize) -> [F; D] {
        let (mut row, twist) = ([F::ZERO; D], F::small(C as i64));
        for s in 0..D {
            row[s] = if s <= c { self.0[c - s] } else { twist * self.0[D + c - s] };
        }
        row
    }

    /// The matrix of the product with self: value c of self times b is the sum over s of entry (c, s) times
    /// b_s.
    pub fn matrix(self) -> [[F; D]; D] {
        let mut matrix = [[F::ZERO; D]; D];
        for c in 0..D {
            matrix[c] = self.row(c);
        }
        matrix
    }
}

impl<F: Scalar, const D: usize, const C: usize> Add for Ext<F, D, C> {
    type Output = Self;
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        let mut values = self.0;
        for c in 0..D {
            values[c] = values[c] + o.0[c];
        }
        Self(values)
    }
}

impl<F: Scalar, const D: usize, const C: usize> Sub for Ext<F, D, C> {
    type Output = Self;
    #[inline(always)]
    fn sub(self, o: Self) -> Self {
        let mut values = self.0;
        for c in 0..D {
            values[c] = values[c] - o.0[c];
        }
        Self(values)
    }
}

impl<F: Scalar, const D: usize, const C: usize> Mul for Ext<F, D, C> {
    type Output = Self;
    fn mul(self, o: Self) -> Self {
        o.under(&self.matrix())
    }
}

/// What a weighted sum needs from an extension of the base field B.
pub trait Element<B>:
    Copy
    + PartialEq
    + Add<Output = Self>
    + Sub<Output = Self>
    + Mul<Output = Self>
    + zeroize::DefaultIsZeroes
    + Send
{
    /// The number of base-field values in an element.
    const DEGREE: usize;

    fn zero() -> Self;

    fn one() -> Self;

    /// Element i of a vector of values, `DEGREE` to an element.
    fn read(values: &[B], i: usize) -> Self;

    /// Value c, the coefficient of Z^c.
    fn value(&self, c: usize) -> B;

    /// All values, from the coefficient of Z^0.
    fn values(&self) -> &[B];
}

impl<F: Scalar, const D: usize, const C: usize> Element<F> for Ext<F, D, C> {
    const DEGREE: usize = D;

    fn zero() -> Self {
        Self([F::ZERO; D])
    }

    fn one() -> Self {
        Self::of(F::ONE)
    }

    fn read(values: &[F], i: usize) -> Self {
        Self::at(values, i)
    }

    fn value(&self, c: usize) -> F {
        self.0[c]
    }

    fn values(&self) -> &[F] {
        &self.0
    }
}

/// The block length of `weigh`, which tabulates the powers r^1 to r^BLOCK.
const BLOCK: usize = 256;

/// The sum of r^k times value k, for k from 1 through `first` and then through `last`, as the check weighs
/// values by powers of a coin. It works in blocks, so that most values meet a tabulated power and need no
/// product of two extension elements.
pub fn weigh<F: Scalar, W: Element<F>>(r: W, first: &[F], last: &[F]) -> W {
    let powers = powers_of(r);
    let rows = rows_of::<F, W>(&powers);
    let (sum, before) = weigh_blocks(&powers, &rows, first, W::zero(), W::one());
    weigh_blocks(&powers, &rows, last, sum, before).0
}

// Each loop below lies in a function of its own that names every type it reads, so that the loops translate
// to Lean.

/// r^1 to r^BLOCK: place k holds r^(k + 1).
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

/// Value c of each power, in row c from place c BLOCK.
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

/// The dot product of each row with a block.
fn dots_of<F: Scalar>(rows: &[F], block: &[F], degree: usize) -> Secret<Vec<F>> {
    let (mut dots, mut c) = (Secret::new(Vec::with_capacity(degree)), 0);
    while c < degree {
        dots.push(F::dot(&rows[c * BLOCK..c * BLOCK + BLOCK], block));
        c += 1;
    }
    dots
}

/// The step of `weigh` over one vector: `sum` gains `before` times the weighed sum of each block, and
/// `before` is multiplied by the power of the block's length.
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_written_parts_of_p_less_one_are_its_odd_part_and_its_power_of_two() {
        assert_eq!((ODD << TWOS, ODD % 2, HALF >> HALF_TOP), (P - 1, 1, 1));
    }
}
