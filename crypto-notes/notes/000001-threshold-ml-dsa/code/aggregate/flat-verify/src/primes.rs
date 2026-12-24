//! The verifier's steps 2 and 3, and the parts of steps 4 and 5 that need no held key: the first draws, the joined
//! rounds over F and F', the segments' weights and the matrix side S.
//! It follows moraine-flat.md, section 5, steps 2 to 5, and moraine-flat-registered.md, sections 1 and 3.
use crate::Res;
use crate::fp;
use crate::fp::Fp;
use crate::fq::F;
use crate::fq::Q;
use crate::joined;
use crate::link::Point;
use crate::matrix;
use crate::mldsa::K;
use crate::mldsa::L;
#[cfg(not(any(feature = "gf192", feature = "gf128")))]
use crate::mldsa::N;
#[cfg(not(any(feature = "gf192", feature = "gf128")))]
use crate::mldsa::Poly;
#[cfg(not(any(feature = "gf192", feature = "gf128")))]
use crate::mldsa::W1_BYTES;
use crate::pins::Digits;
use crate::pins::Form;
use crate::pins::GRIND_ROUNDS;
use crate::pins::Pin;
use crate::pins::Rounding;
use crate::planes::DIGITS;
use crate::transcript::Reader;
use crate::weights::fields_at;
use crate::weights::power_sum;
use alloc::vec;
use alloc::vec::Vec;
use core::ops::Add;
use core::ops::Mul;
use core::ops::Sub;

#[cfg(not(feature = "gf192"))]
mod held;
#[cfg(not(feature = "gf192"))]
pub use held::*;

/// Bits of a coefficient's index u.
pub const COEFFICIENT_BITS: usize = 8;
/// Bits of a digit's index g within its ciphertext.
pub const DIGIT_BITS: usize = 4;
/// Bits of an index 16 u + g in the digest's ring.
pub const DIGEST_BITS: usize = COEFFICIENT_BITS + DIGIT_BITS;
/// 2 gamma2 = 523,776, the step between values of w1.
pub const W1_STEP: u32 = (Q - 1) / 16;

/// The bits k1 and k2 that ct keeps of a field's two halves: 41 - o_h if rounded, all if unrounded, none with no digest.
pub const fn kept_bits(pin: &Pin) -> [u32; 2] {
    let [first, second] = pin.digits().dropped;
    match pin.digest {
        Rounding::Rounded => [fp::BITS - first, fp::BITS - second],
        Rounding::Unrounded => [fp::BITS; 2],
        Rounding::Absent => [0; 2],
    }
}
/// The bytes of ct in a class: 4,096 fields of k1 + k2 bits for each ciphertext.
pub const fn ct_bytes(pin: &Pin) -> usize {
    let [first, second] = kept_bits(pin);
    pin.digits().ciphertexts() * matrix::DEGREE / 8 * (first + second) as usize
}
/// x times X^(2 ciphertext + half), the power of X that sets one half of one ciphertext apart in F'.
pub fn in_place(x: Fp, ciphertext: usize, half: usize) -> Fp {
    let mut placed = x;
    for _ in 0..2 * ciphertext + half {
        placed = placed.times_x()
    }
    placed
}

/// One error digit f of a rounded digest: where it lies, and what it adds to the dropped part of coefficient
/// 16 u + residue in one half of one ciphertext.
#[derive(Clone, Copy, Debug)]
pub struct ErrorDigit {
    /// The slot, counted from slot s, the first error slot.
    pub slot: usize,
    /// The digit within that slot, f mod fr.
    pub digit: usize,
    /// The ciphertext whose dropped part the digit fills.
    pub ciphertext: usize,
    /// The half h_f - 1: 0 for c1, 1 for c2.
    pub half: usize,
    /// g' = f mod 16, the digit's place within its coefficient's 16 indices.
    pub residue: usize,
    /// The weight wt_f.
    pub weight: u64,
}
/// The count of error digits in a class, zero unless the digest is rounded.
pub fn error_count(pin: &Pin) -> usize {
    match pin.digest {
        Rounding::Rounded => pin.digits().error_count(),
        Rounding::Unrounded | Rounding::Absent => 0,
    }
}
/// Error digit f, for f below the count of error digits.
pub fn error_digit(d: &Digits, f: usize) -> ErrorDigit {
    let (group, in_slot) = (f / DIGITS, d.in_error_slot());
    let part = d.errors.items[group % d.errors.len];
    ErrorDigit {
        slot: f / in_slot,
        digit: f % in_slot,
        ciphertext: group / d.errors.len,
        half: part.0,
        residue: f % DIGITS,
        weight: part.1,
    }
}
/// The error digits of a class in the order of f.
pub fn error_digits(pin: &Pin) -> impl Iterator<Item = ErrorDigit> {
    let d = pin.digits();
    (0..error_count(pin)).map(move |f| error_digit(&d, f))
}

/// What steps 2 and 3 leave: the points, the draws that steps 4 and 5 read, and the last claims.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rounds {
    /// The point over F: xs on the slot bits and xu on the coefficient bits.
    pub ring: Point<F>,
    /// The point over F': ys on the slot bits and yu on the coefficient bits, empty with no digest.
    pub digest: Point<Fp>,
    /// yg, the point on the digit bits, lowest first. A fifth coordinate names the ciphertext.
    pub digit: Vec<Fp>,
    /// rho, the point on the index i of the NTT's coefficients.
    pub transform: Vec<F>,
    /// rho', the point at which the digest's ring is read.
    pub ring_point: Fp,
    /// The claim over F after the last round.
    pub ring_claim: F,
    /// The claim over F' is digest_from_ct times the start claim cl', plus digest_rest.
    /// The start claim reads all of ct, so it is computed apart from the transcript.
    pub digest_from_ct: Fp,
    /// The part of the claim over F' that does not depend on the start claim.
    pub digest_rest: Fp,
}
/// y' = (yg[0..4], yu), the point on an index 16 u + g of the digest's ring.
pub fn ring_index(digit: &[Fp], coefficient: &[Fp]) -> Vec<Fp> {
    joined(&digit[..DIGIT_BITS], coefficient)
}
/// The claim after a slot round over F that sends (m1, m2), with m0 = claim - t (m1 + m2) at the batch's coordinate t.
pub fn after_eq_round(claim: F, t: F, [m1, m2]: [F; 2], x: F) -> F {
    claim - t * (m1 + m2) + x * (m1 + x * m2)
}
/// The claim after a round that sends (m0, m2), with m1 = claim - 2 m0 - m2, at its challenge x.
pub fn after_round<T>(claim: T, [m0, m2]: [T; 2], x: T) -> T
where
    T: Copy + Add<Output = T> + Sub<Output = T> + Mul<Output = T>,
{
    m0 + x * (claim - m0 - m0 - m2 + x * m2)
}
/// n draws over F.
fn draw_fs(tr: &mut Reader, n: usize) -> Vec<F> {
    let mut all = Vec::with_capacity(n);
    for _ in 0..n {
        all.push(tr.draw_f())
    }
    all
}
/// Step 2: the draws tf, rho and rho'. With no digest rho' is not drawn, and zero stands for it.
fn first_draws(tr: &mut Reader, pin: &Pin) -> Res<(Vec<F>, Vec<F>, Fp)> {
    tr.grind(pin.grind_first)?;
    let batch = draw_fs(tr, pin.n);
    tr.grind_subfield(pin.grind_first)?;
    let transform = draw_fs(tr, COEFFICIENT_BITS);
    if pin.digested() { Ok((batch, transform, tr.draw_fp())) } else { Ok((batch, transform, Fp::ZERO)) }
}
/// The claim over F' as a factor of the start claim and a rest.
#[derive(Clone, Copy)]
struct Carried {
    from_ct: Fp,
    rest: Fp,
}
impl Carried {
    /// A round multiplies the old claim by y, so the start claim's part can be carried as a factor.
    fn after(self, m: [Fp; 2], y: Fp) -> Self {
        Self { from_ct: self.from_ct * y, rest: after_round(self.rest, m, y) }
    }
}
/// The pairs and the challenges of a round with a part in F.
struct Round {
    ring: [F; 2],
    digest: [Fp; 2],
    x: F,
    y: Fp,
}
/// A round over F alone. The pair of zeros and the challenge 1 leave the claim over F' as it starts.
fn ring_round(tr: &mut Reader) -> Res<Round> {
    let ring = [tr.read_f()?, tr.read_f()?];
    tr.grind(GRIND_ROUNDS)?;
    Ok(Round { ring, digest: [Fp::ZERO; 2], x: tr.draw_f(), y: Fp::ONE })
}
/// A round over both fields, which reads and draws over F first.
fn joined_round(tr: &mut Reader) -> Res<Round> {
    let ring = [tr.read_f()?, tr.read_f()?];
    let digest = [tr.read_fp()?, tr.read_fp()?];
    tr.grind(GRIND_ROUNDS)?;
    let x = tr.draw_f();
    Ok(Round { ring, digest, x, y: tr.draw_fp() })
}
/// A round with a part in F.
fn round(tr: &mut Reader, digested: bool) -> Res<Round> {
    if digested { joined_round(tr) } else { ring_round(tr) }
}
/// The claims after some rounds, and the points that these rounds bound.
struct Bound {
    ring: F,
    digest: Carried,
    xs: Vec<F>,
    ys: Vec<Fp>,
}
/// The rounds on the slot bits, highest first, against the batch's point tf.
fn slot_rounds(tr: &mut Reader, digested: bool, batch: &[F]) -> Res<Bound> {
    let n = batch.len();
    let (mut ring, mut digest) = (F::ZERO, Carried { from_ct: Fp::ONE, rest: Fp::ZERO });
    let (mut xs, mut ys) = (vec![F::ZERO; n], vec![Fp::ZERO; n]);
    for j in 0..n {
        let (k, m) = (n - 1 - j, round(tr, digested)?);
        ring = after_eq_round(ring, batch[k], m.ring, m.x);
        digest = digest.after(m.digest, m.y);
        xs[k] = m.x;
        ys[k] = m.y
    }
    Ok(Bound { ring, digest, xs, ys })
}
/// The rounds on the bits of a coefficient's index, highest first.
fn coefficient_rounds(tr: &mut Reader, digested: bool, ring: F, digest: Carried) -> Res<Bound> {
    let (mut ring, mut digest) = (ring, digest);
    let (mut xs, mut ys) = (vec![F::ZERO; COEFFICIENT_BITS], vec![Fp::ZERO; COEFFICIENT_BITS]);
    for j in 0..COEFFICIENT_BITS {
        let (k, m) = (COEFFICIENT_BITS - 1 - j, round(tr, digested)?);
        ring = after_round(ring, m.ring, m.x);
        digest = digest.after(m.digest, m.y);
        xs[k] = m.x;
        ys[k] = m.y
    }
    Ok(Bound { ring, digest, xs, ys })
}
/// The rounds on the digit bits, highest first. They have no part in F and take no nonce.
fn digit_rounds(tr: &mut Reader, count: usize, digest: Carried) -> Res<(Carried, Vec<Fp>)> {
    let (mut digest, mut ys) = (digest, vec![Fp::ZERO; count]);
    for j in 0..count {
        let m = [tr.read_fp()?, tr.read_fp()?];
        let y = tr.draw_fp();
        digest = digest.after(m, y);
        ys[count - 1 - j] = y
    }
    Ok((digest, ys))
}
/// The point over F', which is empty with no digest.
fn digest_point(digested: bool, slot: Vec<Fp>, coefficient: Vec<Fp>) -> Point<Fp> {
    if digested { Point { slot, coefficient } } else { Point { slot: Vec::new(), coefficient: Vec::new() } }
}
/// Steps 2 and 3 on the transcript: the draws tf, rho and rho', then the rounds on slot, coefficient and digit bits.
/// With no digest the rounds run over F alone and end with the coefficient's bits.
pub fn rounds(tr: &mut Reader, pin: &Pin) -> Res<Rounds> {
    let digested = pin.digested();
    let digit_bits = if digested { pin.digits().log_count() } else { 0 };
    let (batch, transform, ring_point) = first_draws(tr, pin)?;
    let slot = slot_rounds(tr, digested, &batch)?;
    let coefficient = coefficient_rounds(tr, digested, slot.ring, slot.digest)?;
    let (digest, digit) = digit_rounds(tr, digit_bits, coefficient.digest)?;
    Ok(Rounds {
        ring: Point { slot: slot.xs, coefficient: coefficient.xs },
        digest: digest_point(digested, slot.ys, coefficient.ys),
        digit,
        transform,
        ring_point,
        ring_claim: coefficient.ring,
        digest_from_ct: digest.from_ct,
        digest_rest: digest.rest,
    })
}

/// Polynomial k of w1 from the bytes of w1Encode, two coefficients a byte, low nibble first.
#[cfg(not(any(feature = "gf192", feature = "gf128")))]
pub fn w1_row(bytes: &[u8; W1_BYTES], k: usize) -> Poly {
    let mut row = [0; N];
    for u in 0..N {
        row[u] = (bytes[(N * k + u) / 2] >> (4 * (u % 2)) & 15) as u32
    }
    row
}
/// The six polynomials of w1.
#[cfg(not(any(feature = "gf192", feature = "gf128")))]
pub fn decode_w1(bytes: &[u8; W1_BYTES]) -> [Poly; K] {
    core::array::from_fn(|k| w1_row(bytes, k))
}
/// The powers 0 to 16 of x.
fn powers_of(x: Fp) -> [Fp; DIGITS + 1] {
    let mut powers = [Fp::ONE; DIGITS + 1];
    for g in 0..DIGITS {
        powers[g + 1] = powers[g] * x
    }
    powers
}
/// Er of step 5, from the tables of eq(ys, .) on the error slots, of eq(yg, .) and of the powers of rho'.
fn error_sum(pin: &Pin, slots: &[Fp], digits: &[Fp], powers: &[Fp; DIGITS + 1]) -> Fp {
    let (d, mut sum) = (pin.digits(), Fp::ZERO);
    for f in 0..error_count(pin) {
        let at = error_digit(&d, f);
        let x = slots[at.slot] * digits[at.digit] * powers[at.residue].scale(at.weight);
        sum = sum + in_place(x, at.ciphertext, at.half)
    }
    sum
}
/// U Er of step 5, the part of S that the error digits take away.
/// `slots` is the table of eq(ys, .) from the first error slot s on.
fn error_terms(pin: &Pin, r: &Rounds, slots: &[Fp]) -> Fp {
    let powers = powers_of(r.ring_point);
    // U = prod_b (1 - yu_b + yu_b rho'^(2^(b+4))), starting from rho'^16.
    let high = power_sum(&r.digest.coefficient, powers[DIGITS]);
    high * error_sum(pin, slots, &fp::eq_table(&r.digit), &powers)
}
/// x times `1 - y + y X^2` for each digit coordinate y from the fifth on.
fn over_ciphertexts(x: Fp, digit: &[Fp]) -> Fp {
    let mut shared = x;
    for b in DIGIT_BITS..digit.len() {
        shared = shared + digit[b] * (in_place(shared, 1, 0) - shared)
    }
    shared
}
/// The matrix side S of step 5 from `matrices`, the sum over the signers' matrices.
/// All ciphertexts share that sum, each at its own power of X. `slots` is as in `error_terms`.
pub fn side_value(pin: &Pin, r: &Rounds, matrices: Fp, slots: &[Fp]) -> Fp {
    over_ciphertexts(matrices, &r.digit) - error_terms(pin, r, slots)
}
/// The claim over F' that step 3 leaves, with the start claim read from ct.
pub fn digest_claim(pin: &Pin, r: &Rounds, ct: &[u8]) -> Fp {
    r.digest_from_ct * ct_claim(pin, ct, r.ring_point) + r.digest_rest
}
/// The start claim cl' of step 2: the sum over v of rho'^v (2^o1 `c1[v]` + X 2^o2 `c2[v]`) for each ciphertext,
/// times X^(2 ci).
pub fn ct_claim(pin: &Pin, ct: &[u8], point: Fp) -> Fp {
    let [first, second] = kept_bits(pin);
    let (kept, mut sum) = ([first as usize, second as usize], Fp::ZERO);
    for i in 0..pin.digits().ciphertexts() {
        sum = sum + in_place(fields_at(ct, kept, i, point), i, 0)
    }
    sum
}

/// The inverse of 32 modulo q.
const INVERSE_32: u32 = Q - (Q - 1) / 32;
/// Appends X^k w for each k < 6.
fn push_rows(weights: &mut Vec<F>, w: F) {
    for k in 0..K {
        weights.push(w.times_power_of_x(k))
    }
}
/// The weights ws_m of step 4 from A_0 to A_5 and -Om*: A_m for z_m, A_5 for c in the whole form, and
/// -Om* X^k for each k < 6, divided by 32 in the whole form.
pub fn ring_weights(form: Form, values: [F; L + 2]) -> Vec<F> {
    let (keys, w) = match form {
        Form::Whole => (L + 1, values[L + 1].scale(INVERSE_32)),
        Form::Half => (L, values[L + 1]),
    };
    let mut weights = values[..keys].to_vec();
    push_rows(&mut weights, w);
    weights
}
/// The sum of a list over F.
pub fn total(x: &[F]) -> F {
    let mut sum = F::ZERO;
    for i in 0..x.len() {
        sum = sum + x[i]
    }
    sum
}
