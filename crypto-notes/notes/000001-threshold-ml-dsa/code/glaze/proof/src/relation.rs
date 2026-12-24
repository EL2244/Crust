//! The relation of step 8 of the protocol in integers modulo P, laid out as a matrix of rows for the IOP.
//!
//! All rows are committed with the block, before the toss, in three kinds:
//! - the leaf's rows hold a mask on the leaf's places, and zero elsewhere; an attempt's leaf is the four
//!   balanced base-9 digits of each entry of its direction a (four planes of 257, aligned by column), its two
//!   indices, its share E of the exponential and its shares mu of the link's masks, less that mask;
//! - the key's rows hold kappa (the 128 free coefficients of a self-adjoint ring element, the same in every attempt
//!   of a pool) and its digits, in the clear of the commitment;
//! - the rows after the toss hold a mask on the places of the entries that a proof chooses, and zero elsewhere; a
//!   proof sends those entries less the mask: balanced digits in base 9 for every range, the rotated one-hot
//!   vectors J and J', the vector h' = J_31 J', the vector k = (kappa c, varsigma), the vector f = O a, the radius,
//!   and the top part n1 of the cut inner product.
//!
//! With H_m = (9^m - 1) / 2, m balanced digits give a value in [-H_m, H_m]. The constraints, all modulo P:
//! 1. a_t is the sum of its four digits, and kappa_t of its digits (5 for kappa_0, kappa_digits for the others);
//! 2. ||a||^2 + (8 digits) = N^2 - H_8, so ||a|| <= N, with ||a||^2 a sum of products of digits in one column;
//! 3. J and J' are bits with sum 1, their indices less the public shifts are the committed indices, h' is zero where
//!    J' is, and sums to J_31;
//! 4. the radius less the lower end of its shell (J_t for t < 31, else J' names part u of the top interval, shell
//!    31 + u), and the upper end less the radius, are H_4 plus 4 digits;
//! 5. kappa c is the product in Z[x]/(x^256 + 1); varsigma is H_6 plus 6 digits; B^2 - ||k||^2 is H_6 plus 6
//!    digits, and so is 2 varsigma less it, which fixes varsigma as the integer square root;
//! 6. f = O a; <k, f> = 9^6 n1 + n0, with 8 digits for n1 and 6 for n0;
//! 7. m0 rho n1 - E - (slack) = -o - B^2/2, where the slack is ten digits plus SLACK_TOP times one more digit, so
//!    o - E + B^2/2 + m0 rho n1 is any integer in [-SLACK, SLACK] and no other;
//! 8. mu_j + lambda'_j E = l_j.
//!
//! For every witness in range no sum of constraints 1 to 6 wraps modulo P, provided every entry of the
//! rotation lies within 1.22 of 2^14 O for an orthogonal O (the core's dithered rounding), so that its
//! operator norm is at most 2^14 + 257 * 1.22, below 1.02 * 2^14, and B on the integer scale is below 2^16:
//! the two sides of the cut then add up to under 0.967 P in absolute value. The sums of 7 and 8 may wrap.

use crate::field::{Fp, negative, quotient};
use crate::lppc::{Global, Parallel, System};
use zeroize::Zeroizing;

/// Coefficients of a.
pub const NA: usize = 257;
/// Free coefficients of kappa.
pub const NK: usize = 128;
/// Entries of an attempt's leaf: the digits of a, the two indices, E and the four masks of the link.
pub const LEAF: usize = A_DIGITS * NA + TAIL_LEN;
/// The leaf's entries after the digits of a.
const TAIL_LEN: usize = 2 + 1 + 4;
/// The bound on ||a||: 2^12 + 5.
pub const NORM: i64 = 4101;
/// Digits of each coefficient of a.
const A_DIGITS: usize = 4;
/// Digits of kappa_0.
const K0_DIGITS: usize = 5;
/// Shells of the radius: 31 from J, 32 from J'.
const SHELLS: usize = 32;
/// Place of the first index in the leaf's tail.
const INDEX: usize = 0;
/// Place of E in the leaf's tail.
const EXP: usize = 2;
/// Place of mu_1 in the leaf's tail.
const LINK: usize = 3;

/// (9^m - 1) / 2.
pub const fn half(m: usize) -> i64 {
    (9i64.pow(m as u32) - 1) / 2
}

/// The slack of the proved score in units of scores, H_10 + 4 * 99,514,690 (about 0.0036 nat): the core's SLACK_UNITS,
/// which the specification sets (section 3).
pub const SLACK: i64 = 2_141_450_960;
/// Digits of base 9 in the slack, below its top digit.
const SLACK_DIGITS: usize = 10;
/// The weight of the slack's top digit: ten digits reach H_10, and the top digit, in [-4, 4], adds the rest.
pub const SLACK_TOP: i64 = (SLACK - half(SLACK_DIGITS)) / 4;
// The ends are exact, and no value between them is missed, as the weight is no more than the span of the ten digits.
const _: () = assert!(half(SLACK_DIGITS) + 4 * SLACK_TOP == SLACK && SLACK_TOP <= 2 * half(SLACK_DIGITS) + 1);

/// The public input of one proof.
pub struct Statement<'a> {
    /// The party's name.
    pub party: &'a [u8],
    /// The digest of the content that the block is bound to.
    pub content: &'a [u8],
    /// The number of the attempt in its pool.
    pub attempt: u64,
    /// The challenge: 256 coefficients in {-1, 0, 1}.
    pub challenge: &'a [i8; 256],
    /// The rounded rotation, 257 rows of 257 entries.
    pub rotation: &'a [i16],
    /// The two cyclic shifts of the toss, each below 32.
    pub shifts: [u8; 2],
    /// The lower end of each of the 63 shells on the scale 2^10, rounded down: shells 0 to 30 are the intervals
    /// that J names below the top one, and shell 31 + u is part u of the top interval, that J' names.
    pub low: &'a [u32; 63],
    /// The upper end of each shell, rounded up.
    pub high: &'a [u32; 63],
    /// lambda', the link's challenge.
    pub link_challenge: [Fp; 4],
    /// o, the sent score plus the share of E.
    pub sent: Fp,
    /// l_1..l_4, the sent link values.
    pub links: [Fp; 4],
    /// B on the integer scale of kappa and varsigma, below 2^16.
    pub b_scaled: u64,
    /// B^2 / 2 in units of scores.
    pub half_b2: Fp,
    /// m0, the multiplier of the score.
    pub multiplier: u64,
    /// Names the block: party, pool and index.
    pub block_context: &'a [u8],
    /// The block's commitment.
    pub block: &'a crate::hash::Digest,
    /// The opened leaf: the attempt's entries less the block mask.
    pub opened: &'a [Fp],
}

/// The witness fixed before the toss. Only tests may copy it.
#[cfg_attr(feature = "lab", derive(Clone))]
pub struct Pre {
    /// The direction, four balanced digits in base 9 per entry.
    pub a: [i32; NA],
    /// The key part: kappa_0..kappa_127 of a self-adjoint element, the same in every attempt of a pool.
    pub kappa: [i32; NK],
    /// The index that J names once shifted.
    pub index: u8,
    /// The index that J' names once shifted.
    pub index_top: u8,
    /// The party's share of the exponential.
    pub e: Fp,
    /// The party's shares of the link's masks.
    pub mu: [Fp; 4],
}

impl zeroize::Zeroize for Pre {
    fn zeroize(&mut self) {
        self.a.zeroize();
        self.kappa.zeroize();
        self.index.zeroize();
        self.index_top.zeroize();
        self.e.zeroize();
        self.mu.zeroize();
    }
}

impl Drop for Pre {
    fn drop(&mut self) {
        zeroize::Zeroize::zeroize(self);
    }
}

impl Pre {
    /// The entries of the leaf, in order: digit k of every a_t for k = 0 to 3, then the tail. Fails if an entry of a
    /// needs more than four digits.
    pub fn entries(&self) -> Result<Zeroizing<Vec<Fp>>, Unfit> {
        let mut v = Zeroizing::new(vec![Fp::ZERO; LEAF]);
        for t in 0..NA {
            let ds = balanced(self.a[t] as i64, A_DIGITS).ok_or(Unfit::Range)?;
            for k in 0..A_DIGITS {
                v[k * NA + t] = Fp::from_i64(ds[k]);
            }
        }
        v.truncate(A_DIGITS * NA);
        v.push(Fp::new(self.index as u64));
        v.push(Fp::new(self.index_top as u64));
        v.push(self.e);
        v.extend_from_slice(&self.mu);
        Ok(v)
    }
}

/// The digits of a, four planes that each start a row, in the leaf.
pub const AD: usize = 0;
/// The rest of the leaf: the two indices, E and mu.
pub const TAIL: usize = 1;
/// kappa_0..kappa_127.
pub const KV: usize = 2;
/// The digits of kappa.
pub const KD: usize = 3;
/// The digits chosen after the toss.
pub const DIGITS: usize = 4;
/// The rotated one-hot vector J.
pub const JB: usize = 5;
/// The rotated one-hot vector J'.
pub const JT: usize = 6;
/// h' = J_31 J'.
pub const HB: usize = 7;
/// k = (kappa c, varsigma), then the radius at 257.
pub const KB: usize = 8;
/// f = O a, then n1 at 257.
pub const FB: usize = 9;
/// Blocks in all.
const BLOCKS: usize = 10;

/// Where each part of the witness lies.
pub struct Layout {
    /// Entries in a row.
    pub s: usize,
    /// Digits of each kappa_t after the first.
    pub kappa_digits: usize,
    /// Places of the slack: ten digits of base 9, then the top digit of weight SLACK_TOP.
    pub slack_digits: usize,
    /// Digits of kappa.
    pub key_digits: usize,
    /// Digits chosen after the toss.
    pub digits: usize,
    /// First row of each block.
    pub first: [usize; BLOCKS],
    /// Rows of each block.
    pub count: [usize; BLOCKS],
    /// Rows in all.
    pub rows: usize,
}

/// Offsets of the ranges within the digits chosen after the toss, in order.
pub struct DigitPlan {
    /// Eight digits of N^2 - H_8 - ||a||^2.
    pub norm: usize,
    /// Four digits of the radius less the shell's lower end, less H_4.
    pub low: usize,
    /// Four digits of the shell's upper end less the radius, less H_4.
    pub high: usize,
    /// Six digits of varsigma less H_6.
    pub sigma: usize,
    /// Six digits of B^2 - ||k||^2 less H_6.
    pub pad_low: usize,
    /// Six digits of 2 varsigma - (B^2 - ||k||^2) less H_6.
    pub pad_high: usize,
    /// Eight digits of n1.
    pub n1: usize,
    /// Six digits of n0.
    pub n0: usize,
    /// The places of the slack, its top digit last.
    pub slack: usize,
}

impl Layout {
    /// The layout for rows of s entries.
    pub fn new(s: usize, kappa_digits: usize) -> Layout {
        let slack_digits = SLACK_DIGITS + 1;
        let key_digits = K0_DIGITS + (NK - 1) * kappa_digits;
        let digits = 8 + 4 + 4 + 6 + 6 + 6 + 8 + 6 + slack_digits;
        let plane = NA.div_ceil(s) * s;
        let sizes = [A_DIGITS * plane, TAIL_LEN, NK, key_digits, digits, 32, 32, 32, 258, 258];
        let mut count = [0; BLOCKS];
        let mut first = [0; BLOCKS];
        let mut at = 0;
        for b in 0..BLOCKS {
            count[b] = sizes[b].div_ceil(s);
            first[b] = at;
            at += count[b];
        }
        Layout { s, kappa_digits, slack_digits, key_digits, digits, first, count, rows: at }
    }

    /// Where each range's digits begin.
    pub fn plan(&self) -> DigitPlan {
        let norm = 0;
        let low = norm + 8;
        let high = low + 4;
        let sigma = high + 4;
        let pad_low = sigma + 6;
        let pad_high = pad_low + 6;
        let n1 = pad_high + 6;
        let n0 = n1 + 8;
        let slack = n0 + 6;
        DigitPlan { norm, low, high, sigma, pad_low, pad_high, n1, n0, slack }
    }

    /// (row, column) of entry i of a block.
    pub fn at(&self, block: usize, i: usize) -> (usize, usize) {
        (self.first[block] + i / self.s, i % self.s)
    }

    /// (row, column) of digit k of a_t.
    pub fn a_digit(&self, k: usize, t: usize) -> (usize, usize) {
        self.at(AD, k * NA.div_ceil(self.s) * self.s + t)
    }

    /// Appends the places of the first n entries of a block.
    fn places(&self, v: &mut Vec<(usize, usize)>, block: usize, n: usize) {
        for i in 0..n {
            v.push(self.at(block, i));
        }
    }

    /// The places of the leaf's entries, in the leaf's order.
    pub fn leaf_places(&self) -> Vec<(usize, usize)> {
        let mut v = Vec::with_capacity(LEAF);
        for k in 0..A_DIGITS {
            for t in 0..NA {
                v.push(self.a_digit(k, t));
            }
        }
        self.places(&mut v, TAIL, TAIL_LEN);
        v
    }

    /// Rows of the key, committed in the clear of the commitment.
    pub fn key_rows(&self) -> std::ops::Range<usize> {
        self.first[KV]..self.first[DIGITS]
    }

    /// The places of the entries chosen after the toss, in the order in which a proof sends them masked: the
    /// digits, J, J', h', k with varsigma and the radius, f with n1. Every other place of those rows is zero.
    pub fn post_places(&self) -> Vec<(usize, usize)> {
        let mut v = Vec::with_capacity(self.digits + 3 * 32 + 2 * 258);
        self.places(&mut v, DIGITS, self.digits);
        self.places(&mut v, JB, 32);
        self.places(&mut v, JT, 32);
        self.places(&mut v, HB, 32);
        self.places(&mut v, KB, 258);
        self.places(&mut v, FB, 258);
        v
    }
}

/// Adds the terms of a balanced decomposition: sign times the sum of 9^k times digit k, for m digits from offset.
fn digits_term(l: &Layout, g: &mut Global, block: usize, from: usize, m: usize, sign: i64) {
    let mut p = 1i64;
    for k in 0..m {
        let (r, c) = l.at(block, from + k);
        g.lin.push((r, c, Fp::from_i64(sign * p)));
        p *= 9;
    }
}

/// Coefficient t of X^m c in Z[X]/(X^256 + 1).
fn turned(challenge: &[i8; 256], m: usize, t: usize) -> i64 {
    if m <= t { challenge[t - m] as i64 } else { -(challenge[t + 256 - m] as i64) }
}

/// The coefficient of kappa_j in coefficient t of kappa c, where kappa has coefficients kappa_0..kappa_127, zero at
/// 128, and -kappa_(256 - m) at m above 128.
pub fn kappa_c(challenge: &[i8; 256]) -> Vec<[i64; NK]> {
    let mut out = Vec::with_capacity(256);
    for t in 0..256 {
        let mut row = [challenge[t] as i64; NK];
        for j in 1..NK {
            row[j] = turned(challenge, j, t) - turned(challenge, 256 - j, t);
        }
        out.push(row);
    }
    out
}

/// Adds x times entry i of a block.
fn put(l: &Layout, g: &mut Global, block: usize, i: usize, x: Fp) {
    let (r, c) = l.at(block, i);
    g.lin.push((r, c, x));
}

/// 9^k.
fn nine(k: usize) -> Fp {
    Fp::from_i64(9i64.pow(k as u32))
}

/// The rows of a block hold digits.
fn digit_rows(l: &Layout, par: &mut Vec<Parallel>, block: usize) {
    for r in 0..l.count[block] {
        par.push(Parallel::Digit(l.first[block] + r));
    }
}

/// The rows of a block hold bits.
fn bit_rows(l: &Layout, par: &mut Vec<Parallel>, block: usize) {
    for r in 0..l.count[block] {
        par.push(Parallel::Bit(l.first[block] + r));
    }
}

/// The parallel constraints: digits, bits, and h' zero where J' is.
fn parallels(l: &Layout) -> Vec<Parallel> {
    let mut par = Vec::new();
    digit_rows(l, &mut par, AD);
    digit_rows(l, &mut par, KD);
    digit_rows(l, &mut par, DIGITS);
    bit_rows(l, &mut par, JB);
    bit_rows(l, &mut par, JT);
    for r in 0..l.count[HB] {
        par.push(Parallel::Off(l.first[HB] + r, l.first[JT] + r));
    }
    par
}

/// 1. kappa_t from its digits; a is the sum of its digits wherever it appears.
fn kappa_digits(l: &Layout, t: usize) -> Global {
    let mut g = Global::default();
    put(l, &mut g, KV, t, Fp::ONE);
    if t == 0 {
        digits_term(l, &mut g, KD, 0, K0_DIGITS, -1);
    } else {
        digits_term(l, &mut g, KD, K0_DIGITS + (t - 1) * l.kappa_digits, l.kappa_digits, -1);
    }
    g
}

/// The products of digit k of a_t with itself and, twice, with each higher digit.
fn square_terms(l: &Layout, g: &mut Global, t: usize, k: usize) {
    let (r, c) = l.a_digit(k, t);
    g.quad.push((r, r, c, nine(2 * k)));
    for k2 in k + 1..A_DIGITS {
        let (r2, _) = l.a_digit(k2, t);
        g.quad.push((r, r2, c, Fp::new(2) * nine(k + k2)));
    }
}

/// 2. The norm of a: the sum over t, k and k' of 9^(k + k') times digits k and k' of a_t.
fn norm(l: &Layout) -> Global {
    let mut g = Global::default();
    for t in 0..NA {
        for k in 0..A_DIGITS {
            square_terms(l, &mut g, t, k);
        }
    }
    digits_term(l, &mut g, DIGITS, l.plan().norm, 8, 1);
    g.target = Fp::from_i64(NORM * NORM - half(8));
    g
}

/// 3. The entries of J or J' sum to one.
fn one_hot(l: &Layout, block: usize) -> Global {
    let mut g = Global::default();
    for t in 0..SHELLS {
        put(l, &mut g, block, t, Fp::ONE);
    }
    g.target = Fp::ONE;
    g
}

/// 3. The index of J or J', less its shift, is the committed one.
fn shifted_index(l: &Layout, block: usize, shift: u8, index: usize) -> Global {
    let mut g = Global::default();
    for t in 0..SHELLS {
        let back = (t + SHELLS - (shift as usize % SHELLS)) % SHELLS;
        put(l, &mut g, block, t, Fp::new(back as u64));
    }
    put(l, &mut g, TAIL, index, -Fp::ONE);
    g
}

/// 3. h' sums to J_31.
fn top_part(l: &Layout) -> Global {
    let mut g = Global::default();
    for u in 0..SHELLS {
        put(l, &mut g, HB, u, Fp::ONE);
    }
    put(l, &mut g, JB, SHELLS - 1, -Fp::ONE);
    g
}

/// 4. sign times (the end of the shell less the radius) is H_4 plus the four digits from this place.
fn within(l: &Layout, ends: &[u32; 63], sign: Fp, digits: usize) -> Global {
    let mut g = Global::default();
    put(l, &mut g, KB, 257, -sign);
    for t in 0..SHELLS - 1 {
        put(l, &mut g, JB, t, sign * Fp::new(ends[t] as u64));
    }
    for u in 0..SHELLS {
        put(l, &mut g, HB, u, sign * Fp::new(ends[SHELLS - 1 + u] as u64));
    }
    digits_term(l, &mut g, DIGITS, digits, 4, -1);
    g.target = Fp::from_i64(half(4));
    g
}

/// 5. Coefficient t of kappa c, from its row of coefficients.
fn product(l: &Layout, row: &[i64; NK], t: usize) -> Global {
    let mut g = Global::default();
    put(l, &mut g, KB, t, Fp::ONE);
    for j in 0..NK {
        if row[j] != 0 {
            put(l, &mut g, KV, j, Fp::from_i64(-row[j]));
        }
    }
    g
}

/// 5. varsigma is H_6 plus six digits.
fn varsigma(l: &Layout) -> Global {
    let mut g = Global::default();
    put(l, &mut g, KB, 256, Fp::ONE);
    digits_term(l, &mut g, DIGITS, l.plan().sigma, 6, -1);
    g.target = Fp::from_i64(half(6));
    g
}

/// The sum over t below 257 of x times entry t of k and entry t of a block.
fn with_k(l: &Layout, block: usize, x: Fp) -> Global {
    let mut g = Global::default();
    for t in 0..257 {
        let (r, c) = l.at(KB, t);
        let (r2, _) = l.at(block, t);
        g.quad.push((r, r2, c, x));
    }
    g
}

/// 5. B^2 - ||k||^2 is H_6 plus six digits.
fn pad_low(l: &Layout, b2: i64) -> Global {
    let mut g = with_k(l, KB, -Fp::ONE);
    digits_term(l, &mut g, DIGITS, l.plan().pad_low, 6, -1);
    g.target = Fp::from_i64(half(6) - b2);
    g
}

/// 5. 2 varsigma less the pad is H_6 plus six digits.
fn pad_high(l: &Layout, b2: i64) -> Global {
    let mut g = with_k(l, KB, Fp::ONE);
    put(l, &mut g, KB, 256, Fp::new(2));
    digits_term(l, &mut g, DIGITS, l.plan().pad_high, 6, -1);
    g.target = Fp::from_i64(half(6) + b2);
    g
}

/// Adds x times a_i, by its digits.
fn put_a(l: &Layout, g: &mut Global, i: usize, x: Fp) {
    for k in 0..A_DIGITS {
        let (r, c) = l.a_digit(k, i);
        g.lin.push((r, c, x * nine(k)));
    }
}

/// 6. Entry t of f = O a, with a from its digits.
fn rotated(l: &Layout, rotation: &[i16], t: usize) -> Global {
    let mut g = Global::default();
    put(l, &mut g, FB, t, Fp::ONE);
    for i in 0..NA {
        let o = rotation[t * NA + i];
        if o != 0 {
            put_a(l, &mut g, i, Fp::from_i64(-(o as i64)));
        }
    }
    g
}

/// 6. The cut inner product.
fn cut(l: &Layout) -> Global {
    let mut g = with_k(l, FB, Fp::ONE);
    put(l, &mut g, FB, 257, -Fp::from_i64(531_441));
    digits_term(l, &mut g, DIGITS, l.plan().n0, 6, -1);
    g
}

/// 6. n1 is eight digits.
fn top_of_cut(l: &Layout) -> Global {
    let mut g = Global::default();
    put(l, &mut g, FB, 257, Fp::ONE);
    digits_term(l, &mut g, DIGITS, l.plan().n1, 8, -1);
    g
}

/// 7. The score.
fn score(l: &Layout, multiplier: u64, sent: Fp, half_b2: Fp) -> Global {
    let mut g = Global::default();
    let (r, c) = l.at(KB, 257);
    let (r2, _) = l.at(FB, 257);
    let slack = l.plan().slack;
    g.quad.push((r, r2, c, Fp::new(multiplier)));
    put(l, &mut g, TAIL, EXP, -Fp::ONE);
    digits_term(l, &mut g, DIGITS, slack, SLACK_DIGITS, -1);
    put(l, &mut g, DIGITS, slack + SLACK_DIGITS, -Fp::from_i64(SLACK_TOP));
    g.target = -sent - half_b2;
    g
}

/// 8. Value j of the link.
fn link(l: &Layout, j: usize, challenge: Fp, value: Fp) -> Global {
    let mut g = Global::default();
    put(l, &mut g, TAIL, LINK + j, Fp::ONE);
    put(l, &mut g, TAIL, EXP, challenge);
    g.target = value;
    g
}

fn key_constraints(l: &Layout, gl: &mut Vec<Global>) {
    for t in 0..NK {
        gl.push(kappa_digits(l, t));
    }
}

fn product_constraints(l: &Layout, gl: &mut Vec<Global>, challenge: &[i8; 256]) {
    let kc = kappa_c(challenge);
    for t in 0..256 {
        gl.push(product(l, &kc[t], t));
    }
}

fn rotation_constraints(l: &Layout, gl: &mut Vec<Global>, rotation: &[i16]) {
    for t in 0..257 {
        gl.push(rotated(l, rotation, t));
    }
}

fn link_constraints(l: &Layout, gl: &mut Vec<Global>, challenge: &[Fp; 4], links: &[Fp; 4]) {
    for j in 0..4 {
        gl.push(link(l, j, challenge[j], links[j]));
    }
}

/// The system of constraints for a statement.
pub fn system(l: &Layout, st: &Statement) -> System {
    let par = parallels(l);
    let mut gl = Vec::new();
    key_constraints(l, &mut gl);
    gl.push(norm(l));
    gl.push(one_hot(l, JB));
    gl.push(shifted_index(l, JB, st.shifts[0], INDEX));
    gl.push(one_hot(l, JT));
    gl.push(shifted_index(l, JT, st.shifts[1], INDEX + 1));
    gl.push(top_part(l));
    gl.push(within(l, st.low, -Fp::ONE, l.plan().low));
    gl.push(within(l, st.high, Fp::ONE, l.plan().high));
    product_constraints(l, &mut gl, st.challenge);
    gl.push(varsigma(l));
    let b2 = (st.b_scaled as i64) * (st.b_scaled as i64);
    gl.push(pad_low(l, b2));
    gl.push(pad_high(l, b2));
    rotation_constraints(l, &mut gl, st.rotation);
    gl.push(cut(l));
    gl.push(top_of_cut(l));
    gl.push(score(l, st.multiplier, st.sent, st.half_b2));
    link_constraints(l, &mut gl, &st.link_challenge, &st.links);
    System::new(l.s, l.rows, par, gl)
}

/// Why an honest witness cannot be proved.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unfit {
    /// An entry of a or kappa is out of its digits' range, or ||a|| is too large.
    Range,
    /// An index is 32 or more.
    Index,
    /// The radius lies outside its shell, or the shell is wider than four digits allow.
    Shell,
    /// ||kappa c|| exceeds B, or varsigma needs more than six digits.
    Pad,
    /// The cut inner product needs more digits.
    Cut,
    /// The sent score lies more than SLACK from the proved one.
    Slack,
}

/// |x|, with no branch.
fn size(x: i64) -> i64 {
    let s = negative(x);
    (x ^ s) - s
}

/// 1 if a = b, else 0, for a and b below 2^62, with no branch.
fn equal(a: usize, b: usize) -> i64 {
    negative((a ^ b) as i64 - 1) & 1
}

/// Balanced digits of x in base 9, or None if m digits do not hold it: the digits of x + H_m in base 9, each less 4.
/// The verdict is opened, since it ends the proof.
fn balanced(x: i64, m: usize) -> Option<Zeroizing<Vec<i64>>> {
    if ct::open(size(x) > half(m)) {
        return None;
    }
    let mut v = Zeroizing::new(Vec::with_capacity(m));
    let mut y = (x + half(m)) as u64;
    for _ in 0..m {
        let up = quotient(y, 9);
        v.push((y - 9 * up) as i64 - 4);
        y = up;
    }
    Some(v)
}

/// The slack as (top, rest) with x = SLACK_TOP top + rest, top in [-4, 4] and rest in [-H_10, H_10], or None if |x|
/// exceeds SLACK. The size of top is the count of the steps H_10 + k SLACK_TOP that |x| passes.
fn slack_split(x: i64) -> Option<(i64, i64)> {
    if ct::open(size(x) > SLACK) {
        return None;
    }
    let mut count = 0;
    for k in 0..4 {
        count -= negative(half(SLACK_DIGITS) + k * SLACK_TOP - size(x));
    }
    let s = negative(x);
    let top = (count ^ s) - s;
    Some((top, x - SLACK_TOP * top))
}

/// The integer square root of x in [0, 2^62), bit by bit in a fixed number of steps.
fn isqrt(x: i64) -> i64 {
    let mut r = 0;
    for i in 0..31 {
        let t = r | (1 << (30 - i));
        r |= (1 << (30 - i)) & !negative(x - t * t);
    }
    r
}

/// Rows of secret values, wiped on drop.
pub type Rows = Zeroizing<Vec<Vec<Fp>>>;

/// Sets entry i of a block.
fn set(l: &Layout, w: &mut [Vec<Fp>], block: usize, i: usize, x: Fp) {
    let (r, c) = l.at(block, i);
    w[r][c] = x;
}

/// Sets the entries of a block from this place on to the digits ds.
fn put_digits(l: &Layout, w: &mut [Vec<Fp>], block: usize, from: usize, ds: &[i64]) {
    for k in 0..ds.len() {
        set(l, w, block, from + k, Fp::from_i64(ds[k]));
    }
}

/// The rows of the key: kappa and its digits, as the block commits them.
pub fn key_rows(l: &Layout, kappa: &[i32; NK]) -> Result<Rows, Unfit> {
    let mut w = Zeroizing::new(vec![vec![Fp::ZERO; l.s]; l.rows]);
    let mut ds = Zeroizing::new(Vec::with_capacity(l.key_digits));
    for t in 0..NK {
        let m = if t == 0 { K0_DIGITS } else { l.kappa_digits };
        ds.extend_from_slice(&balanced(kappa[t] as i64, m).ok_or(Unfit::Range)?);
    }
    for t in 0..NK {
        set(l, &mut w, KV, t, Fp::from_i64(kappa[t] as i64));
    }
    put_digits(l, &mut w, KD, 0, &ds);
    let mut key = Zeroizing::new(Vec::with_capacity(l.count[KV] + l.count[KD]));
    for r in l.key_rows() {
        key.push(w[r].clone());
    }
    Ok(key)
}

/// Writes the entries fixed before the toss: those of the leaf and the rows of the key.
fn put_fixed(l: &Layout, w: &mut [Vec<Fp>], entries: &[Fp], key: &[Vec<Fp>]) {
    let places = l.leaf_places();
    for i in 0..places.len() {
        let (r, c) = places[i];
        w[r][c] = entries[i];
    }
    for i in 0..key.len() {
        w[l.first[KV] + i] = key[i].clone();
    }
}

/// ||a||^2.
fn square_norm(a: &[i32; NA]) -> i64 {
    let mut norm = 0i64;
    for t in 0..NA {
        norm += (a[t] as i64) * (a[t] as i64);
    }
    norm
}

/// Writes J, J' and h' for the places t and u, and gives the ends of the shell. The shell is secret: every entry is
/// written, and the ends are the sums that constraint 4 forms.
fn put_shell(
    l: &Layout,
    w: &mut [Vec<Fp>],
    low: &[u32; 63],
    high: &[u32; 63],
    t: usize,
    u: usize,
) -> (i64, i64) {
    let (mut lo, mut hi) = (0i64, 0i64);
    for i in 0..SHELLS {
        let (j, j2) = (equal(i, t), equal(i, u));
        let low_part = if i < SHELLS - 1 { j } else { 0 };
        let h = equal(t, SHELLS - 1) & j2;
        set(l, w, JB, i, Fp::from_i64(j));
        set(l, w, JT, i, Fp::from_i64(j2));
        set(l, w, HB, i, Fp::from_i64(h));
        lo += low_part * low[i] as i64 + h * low[SHELLS - 1 + i] as i64;
        hi += low_part * high[i] as i64 + h * high[SHELLS - 1 + i] as i64;
    }
    (lo, hi)
}

/// Coefficient t of kappa c, from its row of coefficients.
fn times_kappa(row: &[i64; NK], kappa: &[i32; NK]) -> i64 {
    let mut acc = 0i64;
    for j in 0..NK {
        acc += row[j] * kappa[j] as i64;
    }
    acc
}

/// Writes kappa c to the witness and to k, and gives its squared norm.
fn put_product(l: &Layout, w: &mut [Vec<Fp>], k: &mut [i64], c: &[i8; 256], kappa: &[i32; NK]) -> i128 {
    let kc = kappa_c(c);
    let mut kk: i128 = 0;
    for t in 0..256 {
        let acc = times_kappa(&kc[t], kappa);
        k[t] = acc;
        kk += (acc as i128) * (acc as i128);
        set(l, w, KB, t, Fp::from_i64(acc));
    }
    kk
}

/// Entry t of f = O a.
fn times_a(rotation: &[i16], t: usize, a: &[i32; NA]) -> i64 {
    let mut acc = 0i64;
    for i in 0..NA {
        acc += rotation[t * NA + i] as i64 * a[i] as i64;
    }
    acc
}

/// Writes f = O a, and gives <k, f>.
fn put_rotated(l: &Layout, w: &mut [Vec<Fp>], rotation: &[i16], a: &[i32; NA], k: &[i64]) -> i64 {
    let mut ip = 0i64;
    for t in 0..257 {
        let acc = times_a(rotation, t, a);
        set(l, w, FB, t, Fp::from_i64(acc));
        ip += acc * k[t];
    }
    ip
}

/// The full witness matrix for an honest party, given its entries fixed before the toss and its radius.
pub fn witness(l: &Layout, st: &Statement, pre: &Pre, radius: u32) -> Result<Rows, Unfit> {
    let d = l.plan();
    let mut w = Zeroizing::new(vec![vec![Fp::ZERO; l.s]; l.rows]);
    let entries = pre.entries()?;
    put_fixed(l, &mut w, &entries, &key_rows(l, &pre.kappa)?);
    let ds = balanced(NORM * NORM - half(8) - square_norm(&pre.a), 8).ok_or(Unfit::Range)?;
    put_digits(l, &mut w, DIGITS, d.norm, &ds);
    if ct::open((pre.index | pre.index_top) >= 32) {
        return Err(Unfit::Index);
    }
    let t = (pre.index as usize + st.shifts[0] as usize) & 31;
    let u = (pre.index_top as usize + st.shifts[1] as usize) & 31;
    let (lo, hi) = put_shell(l, &mut w, st.low, st.high, t, u);
    let rho = radius as i64;
    let low = balanced(rho - lo - half(4), 4).ok_or(Unfit::Shell)?;
    let high = balanced(hi - rho - half(4), 4).ok_or(Unfit::Shell)?;
    put_digits(l, &mut w, DIGITS, d.low, &low);
    put_digits(l, &mut w, DIGITS, d.high, &high);
    set(l, &mut w, KB, 257, Fp::new(radius as u64));
    // kappa c and the pad.
    let mut k = Zeroizing::new(vec![0i64; 257]);
    let kk = put_product(l, &mut w, &mut k, st.challenge, &pre.kappa);
    let b2 = (st.b_scaled as i128) * (st.b_scaled as i128);
    if st.b_scaled >= 1 << 16 || ct::open(b2 < kk) {
        return Err(Unfit::Pad);
    }
    let x = (b2 - kk) as i64;
    let sigma = isqrt(x);
    let rest = x - sigma * sigma;
    k[256] = sigma;
    set(l, &mut w, KB, 256, Fp::from_i64(sigma));
    put_digits(l, &mut w, DIGITS, d.sigma, &balanced(sigma - half(6), 6).ok_or(Unfit::Pad)?);
    put_digits(l, &mut w, DIGITS, d.pad_low, &balanced(rest - half(6), 6).ok_or(Unfit::Pad)?);
    put_digits(l, &mut w, DIGITS, d.pad_high, &balanced(2 * sigma - rest - half(6), 6).ok_or(Unfit::Pad)?);
    // f = O a and the cut.
    // |f_t| <= 257 * 2^15 * H_4 < 2^35 and ||k|| <= B < 2^16, so |<k, f>| < 2^56.
    let ip = put_rotated(l, &mut w, st.rotation, &pre.a, &k);
    // The nearest multiple: 9^6 is odd, so the remainder lies in [-H_6, H_6]. 2^38 multiples make the dividend positive.
    let nine6 = 531_441i64;
    let n1 = quotient((ip + nine6 / 2 + (nine6 << 38)) as u64, nine6 as u64) as i64 - (1 << 38);
    let n0 = ip - n1 * nine6;
    put_digits(l, &mut w, DIGITS, d.n1, &balanced(n1, 8).ok_or(Unfit::Cut)?);
    put_digits(l, &mut w, DIGITS, d.n0, &balanced(n0, 6).ok_or(Unfit::Cut)?);
    set(l, &mut w, FB, 257, Fp::from_i64(n1));
    // The slack.
    let prod = Fp::from_i64(st.multiplier as i64) * Fp::new(radius as u64) * Fp::from_i64(n1);
    let slack = (st.sent - pre.e + st.half_b2 + prod).centered();
    let (top, rest) = slack_split(slack).ok_or(Unfit::Slack)?;
    put_digits(l, &mut w, DIGITS, d.slack, &balanced(rest, SLACK_DIGITS).ok_or(Unfit::Slack)?);
    set(l, &mut w, DIGITS, d.slack + SLACK_DIGITS, Fp::from_i64(top));
    Ok(w)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn digits_and_roots_are_exact() {
        for m in [3, 4, 10] {
            for x in [0, 1, -1, 4, 5, -4, -5, 40, -41, half(m) - 1, half(m), -half(m)] {
                let ds = balanced(x, m).unwrap();
                assert!(ds.iter().all(|d| d.abs() <= 4), "{x}");
                assert_eq!(ds.iter().rev().fold(0, |acc, d| 9 * acc + d), x);
            }
            assert!(balanced(half(m) + 1, m).is_none() && balanced(-half(m) - 1, m).is_none());
        }
        for r in [0i64, 1, 2, 3, 255, 59_049, 65_535, (1 << 31) - 1] {
            assert_eq!((isqrt(r * r), isqrt(r * r + 2 * r)), (r, r));
        }
    }

    #[test]
    fn the_slack_splits_without_a_gap() {
        let h = half(SLACK_DIGITS);
        let mut xs = vec![0, SLACK];
        for k in 0..5 {
            for j in -2..=2 {
                xs.push(h + k * SLACK_TOP + j);
            }
        }
        for &x in xs.iter().filter(|&&x| x <= SLACK) {
            for y in [x, -x] {
                let (top, rest) = slack_split(y).unwrap();
                assert!(top.abs() <= 4 && rest.abs() <= h && top * SLACK_TOP + rest == y, "{y}");
            }
        }
        assert_eq!(slack_split(SLACK + 1), None);
        assert_eq!(slack_split(-SLACK - 1), None);
    }
}
