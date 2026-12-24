//! The dealt adder of the specification's section 4, and the relations that its messages satisfy (checked as
//! section 5 says).
//!
//! The dealer D knows the indices of pieces A and B of each coordinate, and the two signers E1 and E2 both know the
//! index of piece C plus one, r. The rounding is the top bits of the sum (A + B) + r. D deals the carries of A + B
//! and a few products as XOR shares (E1's half from seed A, E2's half sent), and the signers open one masked carry a
//! place and then the top bits.
//!
//! Values are bitsliced: 64 coordinates share a word, and plane i of a value holds bit i of each coordinate. A
//! coordinate's messages are single bits, so each message of a side is one plane. Constant terms of a share go to
//! E1's half.
use crate::params::Q;
use mldsa::Stream;
use zeroize::{Zeroize, Zeroizing};

/// One side of the preprocessing: the nonce, rounded to 8 arcs at precision 16, or the commitment w, rounded to
/// 16 arcs at precision 14. The band form rounds the same values at precisions 17 and 16.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    /// The nonce y, whose rounding is g.
    Nonce,
    /// The commitment w, whose masked rounding is w1-hat.
    Commit,
    /// The nonce of the band form.
    BandNonce,
    /// The commitment of the band form.
    BandCommit,
}

impl Side {
    /// b: the places below the output.
    pub const fn precision(self) -> usize {
        match self {
            Side::Nonce => 16,
            Side::Commit => 14,
            Side::BandNonce => 17,
            Side::BandCommit => 16,
        }
    }

    /// n_b - b: the bits of the output, which names one of 2^top arcs.
    pub const fn top(self) -> usize {
        match self {
            Side::Nonce => 3,
            Side::Commit => 4,
            Side::BandNonce => 3,
            Side::BandCommit => 4,
        }
    }

    /// n_b: the bits of an index.
    pub const fn width(self) -> usize {
        self.precision() + self.top()
    }

    /// Masked steps, at places 3 to b - 1, after a first digit of three places.
    pub const fn steps(self) -> usize {
        self.precision() - 3
    }

    /// Openings: the steps, then the top bits.
    pub const fn openings(self) -> usize {
        self.steps() + self.top()
    }

    /// Dealt bits, and relations of the dealer's proof, for one coordinate: carries 1 to n_b - 1, four products of
    /// the first digit, and one product for each step.
    pub const fn dealt(self) -> usize {
        self.width() - 1 + 4 + self.steps()
    }
}

/// floor(x / q) for x below 2^43. The estimate by a product is the quotient or one less, so only q - 1 - rest
/// can wrap, and its top bit is the correction. The wrapping forms keep a test for overflow off the secret x.
fn quotient(x: u64) -> u64 {
    let estimate = ((x as u128 * 2_201_172_575_745u128) >> 64) as u64;
    let rest = x.wrapping_sub(estimate.wrapping_mul(Q as u64));
    estimate.wrapping_add((Q as u64 - 1).wrapping_sub(rest) >> 63)
}

/// The index I(X) = floor(2^b X / q) of a piece X in [0, k q).
pub fn index(side: Side, x: u64) -> u32 {
    quotient(x << side.precision()) as u32
}

/// Bitsliced values of a set of coordinates, a multiple of 64. They hold bits of secret indices and shares, and are
/// wiped on drop.
#[derive(Clone)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct Planes {
    /// Words in a plane.
    pub words: usize,
    /// Plane p is data[p * words .. (p + 1) * words].
    pub data: Vec<u64>,
}

impl Drop for Planes {
    fn drop(&mut self) {
        self.data.zeroize();
    }
}

impl Planes {
    /// count planes of zeros.
    pub fn zero(count: usize, words: usize) -> Planes {
        Planes { words, data: vec![0; count * words] }
    }

    /// Word w of plane p.
    pub fn get(&self, p: usize, w: usize) -> u64 {
        self.data[p * self.words + w]
    }

    /// Sets word w of plane p.
    pub fn set(&mut self, p: usize, w: usize, value: u64) {
        self.data[p * self.words + w] = value;
    }

    /// The planes.
    pub fn count(&self) -> usize {
        self.data.len() / self.words
    }

    /// The bits of values, width planes of them. The number of values is a multiple of 64.
    pub fn slice(values: &[u32], width: usize) -> Planes {
        let words = values.len() / 64;
        let mut planes = Planes::zero(width, words);
        for c in 0..values.len() {
            for p in 0..width {
                let bit = ((values[c] >> p) & 1) as u64;
                planes.data[p * words + c / 64] |= bit << (c % 64);
            }
        }
        planes
    }

    /// The value of each coordinate, from its planes.
    pub fn unslice(&self) -> Vec<u32> {
        let count = self.count();
        let mut values = vec![0u32; 64 * self.words];
        for c in 0..values.len() {
            for p in 0..count {
                values[c] |= (((self.data[p * self.words + c / 64] >> (c % 64)) & 1) as u32) << p;
            }
        }
        values
    }

    /// Fills planes first to first + count with bits of a stream.
    pub fn draw(&mut self, stream: &mut Stream, first: usize, count: usize) {
        let mut b = [0u8; 8];
        for i in first * self.words..(first + count) * self.words {
            stream.squeeze(&mut b);
            self.data[i] = u64::from_le_bytes(b);
        }
        b.zeroize();
    }

    /// Planes first to first + count as bytes, eight to a word, low byte first.
    pub fn put(&self, first: usize, count: usize, out: &mut Vec<u8>) {
        for i in first * self.words..(first + count) * self.words {
            out.extend_from_slice(&self.data[i].to_le_bytes());
        }
    }

    /// Reads planes first to first + count from bytes at place at, and gives the place after them, or None.
    pub fn take(&mut self, first: usize, count: usize, bytes: &[u8], at: usize) -> Option<usize> {
        let end = at + 8 * count * self.words;
        if end > bytes.len() {
            return None;
        }
        let mut place = at;
        for i in first * self.words..(first + count) * self.words {
            let mut b = [0u8; 8];
            b.copy_from_slice(&bytes[place..place + 8]);
            self.data[i] = u64::from_le_bytes(b);
            place += 8;
        }
        Some(end)
    }
}

/// What seed A gives for one side and item: E1's halves of the dealt carries (planes 1 to n_b - 1), of the four
/// products (a0 a1, a0 a2, a1 a2, a0 a1 a2), of the step masks and of the masked products (planes 3 to b - 1).
pub struct Draw {
    /// Halves of the carries k_i.
    pub carry: Planes,
    /// Halves of the products of the first digit.
    pub product: Planes,
    /// Halves of the masks m_i.
    pub mask: Planes,
    /// Halves of the products m_i a_i.
    pub masked: Planes,
}

impl Draw {
    /// The draws of seed A, in the order carry, product, mask, masked.
    pub fn first(side: Side, words: usize, stream: &mut Stream) -> Draw {
        let (b, width) = (side.precision(), side.width());
        let mut draw = Draw {
            carry: Planes::zero(width, words),
            product: Planes::zero(4, words),
            mask: Planes::zero(b, words),
            masked: Planes::zero(b, words),
        };
        draw.carry.draw(stream, 1, width - 1);
        draw.product.draw(stream, 0, 4);
        draw.mask.draw(stream, 3, b - 3);
        draw.masked.draw(stream, 3, b - 3);
        draw
    }

    /// E2's halves of the step masks, from seed B.
    pub fn second(side: Side, words: usize, stream: &mut Stream) -> Planes {
        let mut mask = Planes::zero(side.precision(), words);
        mask.draw(stream, 3, side.steps());
        mask
    }
}

/// E2's halves of what the dealer deals: carries, products and masked products.
pub struct Dealt {
    /// Planes 1 to n_b - 1.
    pub carry: Planes,
    /// Four planes.
    pub product: Planes,
    /// Planes 3 to b - 1.
    pub masked: Planes,
}

impl Dealt {
    /// The dealt bits as bytes, in the order carry, product, masked.
    pub fn encode(&self, side: Side, out: &mut Vec<u8>) {
        self.carry.put(1, side.width() - 1, out);
        self.product.put(0, 4, out);
        self.masked.put(3, side.steps(), out);
    }

    /// Reads dealt bits from bytes at place at, and gives them with the place after them.
    pub fn decode(side: Side, words: usize, bytes: &[u8], at: usize) -> Option<(Dealt, usize)> {
        let mut dealt = Dealt {
            carry: Planes::zero(side.width(), words),
            product: Planes::zero(4, words),
            masked: Planes::zero(side.precision(), words),
        };
        let at = dealt.carry.take(1, side.width() - 1, bytes, at)?;
        let at = dealt.product.take(0, 4, bytes, at)?;
        let at = dealt.masked.take(3, side.steps(), bytes, at)?;
        Some((dealt, at))
    }

    /// Bytes of the dealt bits of one item.
    pub fn bytes(side: Side, words: usize) -> usize {
        8 * words * side.dealt()
    }
}

/// The majority of three words, bit by bit.
fn majority(x: u64, y: u64, z: u64) -> u64 {
    (x & y) ^ (z & (x ^ y))
}

/// The carries of A + B (plane 0 zero) and the bits of a = A + B mod 2^n_b, for word w.
fn sum_word(side: Side, ia: &Planes, ib: &Planes, w: usize, carry: &mut Planes, a: &mut Planes) {
    let mut k = 0u64;
    for i in 0..side.width() {
        carry.set(i, w, k);
        a.set(i, w, ia.get(i, w) ^ ib.get(i, w) ^ k);
        k = majority(ia.get(i, w), ib.get(i, w), k);
    }
}

/// The dealer's work: E2's halves of the carries of A + B, of the products and of the masked products. ia and ib
/// are the indices of pieces A and B (with eta added on the commitment side), first is seed A's draw and mask2 seed
/// B's halves of the masks.
pub fn deal(side: Side, ia: &Planes, ib: &Planes, first: &Draw, mask2: &Planes) -> Dealt {
    let words = ia.words;
    let (mut carry, mut a) = (Planes::zero(side.width(), words), Planes::zero(side.width(), words));
    let mut dealt = Dealt {
        carry: Planes::zero(side.width(), words),
        product: Planes::zero(4, words),
        masked: Planes::zero(side.precision(), words),
    };
    for w in 0..words {
        sum_word(side, ia, ib, w, &mut carry, &mut a);
        for i in 1..side.width() {
            dealt.carry.set(i, w, carry.get(i, w) ^ first.carry.get(i, w));
        }
        let products = products_of(a.get(0, w), a.get(1, w), a.get(2, w));
        for p in 0..4 {
            dealt.product.set(p, w, products[p] ^ first.product.get(p, w));
        }
        for i in 3..side.precision() {
            let m = first.mask.get(i, w) ^ mask2.get(i, w);
            dealt.masked.set(i, w, (m & a.get(i, w)) ^ first.masked.get(i, w));
        }
    }
    dealt
}

/// a0 a1, a0 a2, a1 a2 and a0 a1 a2.
fn products_of(a0: u64, a1: u64, a2: u64) -> [u64; 4] {
    [a0 & a1, a0 & a2, a1 & a2, a0 & a1 & a2]
}

/// One signer's halves of the dealt values of a side: of the bits of a, of the products, of the step masks and of
/// the masked products. The dealer can form both signers' halves.
pub struct Shares {
    /// Halves of the bits a_i of A + B.
    pub a: Planes,
    /// Halves of the products.
    pub product: Planes,
    /// Halves of the masks (planes 3 to b - 1).
    pub mask: Planes,
    /// Halves of the masked products (planes 3 to b - 1).
    pub masked: Planes,
}

impl Shares {
    /// E1's halves, from the index of piece A and seed A's draw.
    pub fn first(side: Side, ia: &Planes, draw: &Draw) -> Shares {
        let mut a = Planes::zero(side.width(), ia.words);
        for i in 0..a.data.len() {
            a.data[i] = ia.data[i] ^ draw.carry.data[i];
        }
        Shares { a, product: draw.product.clone(), mask: draw.mask.clone(), masked: draw.masked.clone() }
    }

    /// E2's halves, from the index of piece B, the dealt bits and seed B's masks.
    pub fn second(side: Side, ib: &Planes, dealt: &Dealt, mask2: &Planes) -> Shares {
        let mut a = Planes::zero(side.width(), ib.words);
        for i in 0..a.data.len() {
            a.data[i] = ib.data[i] ^ dealt.carry.data[i];
        }
        Shares { a, product: dealt.product.clone(), mask: mask2.clone(), masked: dealt.masked.clone() }
    }

    /// The half of monomial s of the first digit, for s from 1 to 7 (bit j of s names a_j).
    fn monomial(&self, s: usize, w: usize) -> u64 {
        match s {
            1 => self.a.get(0, w),
            2 => self.a.get(1, w),
            3 => self.product.get(0, w),
            4 => self.a.get(2, w),
            5 => self.product.get(1, w),
            6 => self.product.get(2, w),
            _ => self.product.get(3, w),
        }
    }
}

/// For each digit rho of r's three low bits, the monomials of a0, a1, a2 whose sum is the carry [a + rho >= 8]
/// out of the first digit (bit s names the monomial of the bits in s; no constant term arises).
const FIRST_CARRY: [u8; 8] =
    [0b0000_0000, 0b1000_0000, 0b0100_0000, 0b1110_0000, 0b0001_0000, 0b1001_1000, 0b0101_0100, 0b1111_1110];

/// The coefficient of monomial s in the carry of the first digit, for each coordinate of word w, from r.
fn coefficient(r: &Planes, w: usize, s: usize) -> u64 {
    let mut c = 0u64;
    for rho in 0..8 {
        let mut equal = !0u64;
        for j in 0..3 {
            let bit = r.get(j, w);
            equal &= if (rho >> j) & 1 == 1 { bit } else { !bit };
        }
        c ^= equal & 0u64.wrapping_sub(((FIRST_CARRY[rho] >> s) & 1) as u64);
    }
    c
}

/// A signer's side of the adder.
pub struct Evaluator {
    side: Side,
    first: bool,
    shares: Shares,
    r: Planes,
    carry: Vec<u64>,
    opened: Planes,
    done: usize,
}

impl Drop for Evaluator {
    fn drop(&mut self) {
        self.carry.zeroize();
    }
}

impl Evaluator {
    /// E1 (first) or E2 with its halves and r = I(X_C) + 1 mod 2^n_b.
    pub fn new(side: Side, first: bool, shares: Shares, r: Planes) -> Evaluator {
        let words = r.words;
        let mut carry = vec![0u64; words];
        for w in 0..words {
            for s in 1..8 {
                carry[w] ^= coefficient(&r, w, s) & shares.monomial(s, w);
            }
        }
        Evaluator { side, first, shares, r, carry, opened: Planes::zero(side.openings(), words), done: 0 }
    }

    /// The openings done so far.
    pub fn done(&self) -> usize {
        self.done
    }

    /// This signer's half of the next opening: its carry plus its mask in a step, and its half of the sum bit at
    /// a top place.
    pub fn share(&self) -> Vec<u64> {
        let (steps, words) = (self.side.steps(), self.r.words);
        let mut out = vec![0u64; words];
        for w in 0..words {
            out[w] = if self.done < steps {
                self.carry[w] ^ self.shares.mask.get(3 + self.done, w)
            } else {
                let i = self.side.precision() + self.done - steps;
                let constant = if self.first { self.r.get(i, w) } else { 0 };
                self.shares.a.get(i, w) ^ self.carry[w] ^ constant
            };
        }
        out
    }

    /// Opens the next value with the other signer's half, and moves the carry to the next place. It gives false,
    /// and changes nothing, if the half has the wrong length or all openings are done.
    pub fn open(&mut self, other: &[u64]) -> bool {
        let words = self.r.words;
        if other.len() != words || self.done == self.side.openings() {
            return false;
        }
        let own = Zeroizing::new(self.share());
        for w in 0..words {
            let value = own[w] ^ other[w];
            self.opened.set(self.done, w, value);
            self.carry[w] = self.next_carry(w, value);
        }
        self.done += 1;
        true
    }

    /// The carry into the next place, after the opening of value at the current one.
    fn next_carry(&self, w: usize, value: u64) -> u64 {
        let steps = self.side.steps();
        let mine = 0u64.wrapping_sub(self.first as u64);
        if self.done < steps {
            let i = 3 + self.done;
            let (ri, e) = (self.r.get(i, w), value);
            ((ri ^ e) & self.shares.a.get(i, w))
                ^ (ri & self.shares.mask.get(i, w))
                ^ self.shares.masked.get(i, w)
                ^ (mine & ri & e)
        } else {
            let i = self.side.precision() + self.done - steps;
            let t = value ^ self.r.get(i, w);
            (mine & t & self.r.get(i, w)) ^ (!t & self.carry[w])
        }
    }

    /// The output after all openings: the top bits of the sum, as planes (g, or w1-hat).
    pub fn output(&self) -> Planes {
        let (steps, top, words) = (self.side.steps(), self.side.top(), self.r.words);
        let mut out = Planes::zero(top, words);
        for j in 0..top {
            for w in 0..words {
                out.set(j, w, self.opened.get(steps + j, w));
            }
        }
        out
    }

    /// The values opened so far, one plane each.
    pub fn opened(&self) -> &Planes {
        &self.opened
    }

    /// This signer's halves.
    pub fn shares(&self) -> &Shares {
        &self.shares
    }

    /// r.
    pub fn r(&self) -> &Planes {
        &self.r
    }
}

/// Which proof a table belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Proof {
    /// The dealer's: its dealt bits. V1 is E1, V2 is E2.
    Dealer,
    /// A signer's: its halves in the openings. V1 is the dealer, V2 is the other signer. E1's and E2's proofs have
    /// one shape.
    First,
}

/// The products of each relation of one coordinate, in order.
pub fn shape(side: Side, proof: Proof) -> Vec<u32> {
    if proof == Proof::Dealer {
        return vec![2; side.dealt()];
    }
    let mut products = vec![2; side.openings()];
    products[0] = 7;
    for j in side.steps()..side.openings() {
        products[j] = 3;
    }
    products
}

/// What one party knows of the relations of one proof for one side and item: a plane for each product's factor
/// (slot), and one for each relation's linear part, in the order of [shape].
pub struct Part {
    /// The factors u (for V1) or v (for V2).
    pub factors: Planes,
    /// The linear parts l1 or l2.
    pub linear: Planes,
}

impl Part {
    fn new(side: Side, proof: Proof, words: usize) -> Part {
        let products = shape(side, proof);
        let mut slots = 0;
        for j in 0..products.len() {
            slots += products[j] as usize;
        }
        Part { factors: Planes::zero(slots, words), linear: Planes::zero(products.len(), words) }
    }
}

/// Writes the slots and the linear part of a dealt product x = y z, for word w.
fn product_relation(part: &mut Part, relation: usize, w: usize, y: u64, z: u64, x: u64, v_side: bool) {
    // u = (y1, z1) and l1 = x1 + y1 z1 for V1; v = (z2, y2) and l2 = x2 + y2 z2 for V2.
    if v_side {
        part.factors.set(2 * relation, w, z);
        part.factors.set(2 * relation + 1, w, y);
    } else {
        part.factors.set(2 * relation, w, y);
        part.factors.set(2 * relation + 1, w, z);
    }
    part.linear.set(relation, w, x ^ (y & z));
}

/// V1's or V2's part of the dealer's proof: the halves of one signer (E1's with v_side false, E2's with true), and
/// that signer's piece's index (A for E1, B for E2).
pub fn dealer_part(side: Side, index: &Planes, carry: &Planes, shares: &Shares, v_side: bool) -> Part {
    let words = index.words;
    let mut part = Part::new(side, Proof::Dealer, words);
    for w in 0..words {
        // Carry k_{i+1} = maj(A_i, B_i, k_i): u = (A_i, k1_i), v = (B_i + k2_i, B_i), l = k_{i+1} + X_i k_i.
        for i in 0..side.width() - 1 {
            let (x, k) = (index.get(i, w), carry.get(i, w));
            if v_side {
                part.factors.set(2 * i, w, x ^ k);
                part.factors.set(2 * i + 1, w, x);
            } else {
                part.factors.set(2 * i, w, x);
                part.factors.set(2 * i + 1, w, k);
            }
            part.linear.set(i, w, carry.get(i + 1, w) ^ (x & k));
        }
        let at = side.width() - 1;
        let a = &shares.a;
        let p = &shares.product;
        product_relation(&mut part, at, w, a.get(0, w), a.get(1, w), p.get(0, w), v_side);
        product_relation(&mut part, at + 1, w, a.get(0, w), a.get(2, w), p.get(1, w), v_side);
        product_relation(&mut part, at + 2, w, a.get(1, w), a.get(2, w), p.get(2, w), v_side);
        product_relation(&mut part, at + 3, w, p.get(0, w), a.get(2, w), p.get(3, w), v_side);
        for i in 3..side.precision() {
            let (m, x) = (shares.mask.get(i, w), shares.masked.get(i, w));
            product_relation(&mut part, at + 4 + i - 3, w, m, a.get(i, w), x, v_side);
        }
    }
    part
}

/// V1's part (the dealer's) of a signer's proof, from that signer's halves.
pub fn signer_dealer(side: Side, shares: &Shares) -> Part {
    let (b, words) = (side.precision(), shares.a.words);
    let mut part = Part::new(side, Proof::First, words);
    for w in 0..words {
        for s in 1..8 {
            part.factors.set(s - 1, w, shares.monomial(s, w));
        }
        part.linear.set(0, w, shares.mask.get(3, w));
        for j in 1..side.steps() {
            let i = 2 + j;
            part.factors.set(7 + 2 * (j - 1), w, shares.a.get(i, w));
            part.factors.set(8 + 2 * (j - 1), w, shares.mask.get(i, w));
            part.linear.set(j, w, shares.masked.get(i, w) ^ shares.mask.get(i + 1, w));
        }
        let base = 7 + 2 * (side.steps() - 1);
        for j in 0..side.top() {
            part.factors.set(base + 3 * j, w, shares.a.get(b - 1, w));
            part.factors.set(base + 3 * j + 1, w, shares.mask.get(b - 1, w));
            part.factors.set(base + 3 * j + 2, w, shares.masked.get(b - 1, w));
            part.linear.set(side.steps() + j, w, shares.a.get(b + j, w));
        }
    }
    part
}

/// V2's part (the other signer's) of a signer's proof, from r, the opened values and the prover's messages
/// (received, one plane an opening). first says whether the prover is E1.
pub fn signer_peer(side: Side, first: bool, r: &Planes, opened: &Planes, received: &Planes) -> Part {
    let words = r.words;
    let mut part = Part::new(side, Proof::First, words);
    for w in 0..words {
        signer_peer_word(side, first, r, opened, received, w, &mut part);
    }
    part
}

fn signer_peer_word(
    side: Side,
    first: bool,
    r: &Planes,
    opened: &Planes,
    received: &Planes,
    w: usize,
    part: &mut Part,
) {
    let (b, steps) = (side.precision(), side.steps());
    let mine = if first { !0u64 } else { 0 };
    for s in 1..8 {
        part.factors.set(s - 1, w, coefficient(r, w, s));
    }
    part.linear.set(0, w, received.get(0, w));
    for j in 1..steps {
        let i = 2 + j;
        let (ri, e) = (r.get(i, w), opened.get(j - 1, w));
        part.factors.set(7 + 2 * (j - 1), w, ri ^ e);
        part.factors.set(8 + 2 * (j - 1), w, ri);
        part.linear.set(j, w, received.get(j, w) ^ (mine & ri & e));
    }
    let base = 7 + 2 * (steps - 1);
    let (rl, el) = (r.get(b - 1, w), opened.get(steps - 1, w));
    let (mut alpha, mut beta) = (0u64, !0u64);
    for j in 0..side.top() {
        let i = b + j;
        part.factors.set(base + 3 * j, w, beta & (rl ^ el));
        part.factors.set(base + 3 * j + 1, w, beta & rl);
        part.factors.set(base + 3 * j + 2, w, beta);
        let constant = mine & (r.get(i, w) ^ alpha ^ (beta & rl & el));
        part.linear.set(steps + j, w, received.get(steps + j, w) ^ constant);
        let t = opened.get(steps + j, w) ^ r.get(i, w);
        alpha = (t & r.get(i, w)) ^ (!t & alpha);
        beta &= !t;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use mldsa::Xof;

    fn stream(label: &str, n: u64) -> Stream {
        Xof::shake256().with(label.as_bytes()).with(&n.to_le_bytes()).finish()
    }

    /// Pieces X in [0, k q) for n coordinates.
    fn pieces(side: Side, n: usize, s: &mut Stream) -> Vec<u64> {
        let arcs = 1u64 << side.top();
        let mut out = vec![0u64; n];
        let mut b = [0u8; 8];
        for c in 0..n {
            s.squeeze(&mut b);
            out[c] = u64::from_le_bytes(b) % (arcs * Q as u64);
        }
        out
    }

    struct Run {
        side: Side,
        ia: Planes,
        ib: Planes,
        draw: Draw,
        mask2: Planes,
        dealt: Dealt,
        e1: Evaluator,
        e2: Evaluator,
        sent1: Planes,
        sent2: Planes,
        want: Vec<u32>,
    }

    /// An honest run, with an optional lie: (signer 1 or 2, opening, word, bit).
    fn run(
        side: Side,
        n: usize,
        seed: u64,
        lie: Option<(u8, usize, usize, u32)>,
        dealt_lie: Option<(usize, u32)>,
    ) -> Run {
        let mut s = stream("adder", seed);
        let (xa, xb, xc) = (pieces(side, n, &mut s), pieces(side, n, &mut s), pieces(side, n, &mut s));
        let mask = (1u32 << side.width()) - 1;
        let mut ia = vec![0u32; n];
        let mut ib = vec![0u32; n];
        let mut r = vec![0u32; n];
        let mut want = vec![0u32; n];
        for c in 0..n {
            ia[c] = index(side, xa[c]);
            ib[c] = index(side, xb[c]);
            let ic = index(side, xc[c]);
            r[c] = (ic + 1) & mask;
            want[c] = ((ia[c] + ib[c] + ic + 1) & mask) >> side.precision();
        }
        let (ia, ib, r) = (
            Planes::slice(&ia, side.width()),
            Planes::slice(&ib, side.width()),
            Planes::slice(&r, side.width()),
        );
        let words = n / 64;
        let draw = Draw::first(side, words, &mut s);
        let mask2 = Draw::second(side, words, &mut s);
        let mut dealt = deal(side, &ia, &ib, &draw, &mask2);
        if let Some((w, bit)) = dealt_lie {
            let v = dealt.carry.get(2, w) ^ (1u64 << bit);
            dealt.carry.set(2, w, v);
        }
        let mut e1 = Evaluator::new(side, true, Shares::first(side, &ia, &draw), r.clone());
        let mut e2 = Evaluator::new(side, false, Shares::second(side, &ib, &dealt, &mask2), r);
        let (mut sent1, mut sent2) =
            (Planes::zero(side.openings(), words), Planes::zero(side.openings(), words));
        for j in 0..side.openings() {
            let (mut h1, mut h2) = (e1.share(), e2.share());
            if let Some((who, at, w, bit)) = lie {
                if at == j && who == 1 {
                    h1[w] ^= 1u64 << bit;
                }
                if at == j && who == 2 {
                    h2[w] ^= 1u64 << bit;
                }
            }
            for w in 0..words {
                sent1.set(j, w, h1[w]);
                sent2.set(j, w, h2[w]);
            }
            assert!(e1.open(&h2) && e2.open(&h1));
        }
        Run { side, ia, ib, draw, mask2, dealt, e1, e2, sent1, sent2, want }
    }

    /// The relations that fail, as (relation, coordinate) pairs.
    fn failures(side: Side, proof: Proof, one: &Part, two: &Part) -> Vec<(usize, usize)> {
        let products = shape(side, proof);
        let words = one.linear.words;
        let mut bad = Vec::new();
        for w in 0..words {
            let mut slot = 0;
            for j in 0..products.len() {
                let mut sum = one.linear.get(j, w) ^ two.linear.get(j, w);
                for _ in 0..products[j] {
                    sum ^= one.factors.get(slot, w) & two.factors.get(slot, w);
                    slot += 1;
                }
                for bit in 0..64 {
                    if (sum >> bit) & 1 == 1 {
                        bad.push((j, 64 * w + bit));
                    }
                }
            }
        }
        bad
    }

    /// The failures of the three proofs. The opened values are taken from the honest signer's view (E2's unless
    /// E2 lied), since a cheat's own record of an opening is not what crossed the network.
    fn all_failures(r: &Run, e2_lied: bool) -> [Vec<(usize, usize)>; 3] {
        let side = r.side;
        let truth = if e2_lied { r.e1.opened() } else { r.e2.opened() };
        let s1 = Shares::first(side, &r.ia, &r.draw);
        let s2 = Shares::second(side, &r.ib, &r.dealt, &r.mask2);
        let dealer = failures(
            side,
            Proof::Dealer,
            &dealer_part(side, &r.ia, &r.draw.carry, &s1, false),
            &dealer_part(side, &r.ib, &r.dealt.carry, &s2, true),
        );
        let first = failures(
            side,
            Proof::First,
            &signer_dealer(side, &s1),
            &signer_peer(side, true, r.e2.r(), truth, &r.sent1),
        );
        let second = failures(
            side,
            Proof::First,
            &signer_dealer(side, &s2),
            &signer_peer(side, false, r.e1.r(), truth, &r.sent2),
        );
        [dealer, first, second]
    }

    #[test]
    fn an_honest_run_gives_the_rounding_and_satisfies_every_relation() {
        for side in [Side::Nonce, Side::Commit] {
            for seed in 0..4 {
                let r = run(side, 256, seed, None, None);
                assert_eq!(r.e1.output().unslice()[..256], r.want[..]);
                assert_eq!(r.e2.output(), r.e1.output());
                let [d, f, s] = all_failures(&r, false);
                assert!(d.is_empty() && f.is_empty() && s.is_empty(), "{side:?} {d:?} {f:?} {s:?}");
            }
        }
    }

    #[test]
    fn a_false_dealt_bit_fails_the_dealers_relation_at_its_coordinate_alone() {
        for side in [Side::Nonce, Side::Commit] {
            let r = run(side, 128, 9, None, Some((1, 5)));
            let [d, f, s] = all_failures(&r, false);
            // The relation of the dealt carry k_2 fails at coordinate 64 + 5; the one of k_3, which reads it, may.
            assert!(d.contains(&(1, 69)) && d.iter().all(|x| x.1 == 69), "{d:?}");
            assert!(f.is_empty() && s.is_empty());
            let twin = run(side, 128, 9, None, None);
            assert!(all_failures(&twin, false).iter().all(Vec::is_empty));
        }
    }

    #[test]
    fn a_false_half_fails_its_senders_relation_at_its_coordinate_alone() {
        for side in [Side::Nonce, Side::Commit] {
            for at in 0..side.openings() {
                for who in [1u8, 2] {
                    let r = run(side, 128, 3, Some((who, at, 0, 17)), None);
                    let [d, f, s] = all_failures(&r, who == 2);
                    let (cheat, honest) = if who == 1 { (&f, &s) } else { (&s, &f) };
                    assert!(d.is_empty() && honest.is_empty(), "{side:?} {at} {who}");
                    // The lie fails its own relation; later relations of the cheat, which go on from its own
                    // record of the opening, may fail at the same coordinate.
                    assert!(
                        cheat.contains(&(at, 17)) && cheat.iter().all(|x| x.0 >= at && x.1 == 17),
                        "{side:?} {at} {who} {cheat:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn the_index_is_the_floor_of_the_scaled_piece() {
        for side in [Side::Nonce, Side::Commit] {
            let top = (1u64 << side.top()) * Q as u64;
            for x in [0, 1, Q as u64 - 1, Q as u64, top / 2, top - 1] {
                assert_eq!(index(side, x) as u64, (x << side.precision()) / Q as u64);
            }
            assert_eq!(index(side, top - 1) as u64, (1u64 << side.width()) - 1);
        }
    }
}
