//! Residues modulo the prime Q = 2^132 - 10,239, in three limbs of 44 bits and in fixed time.
use core::hint::black_box;
use core::ops::{Add, AddAssign, Mul, Neg, Sub, SubAssign};
use mldsa::keccak::Stream;
use moulin_mpc::ring::I192;
use zeroize::Zeroize;

pub mod four;
pub mod many;

/// Bits of a residue on the wire.
pub const BITS: usize = 132;
/// 2^132 modulo Q.
pub const FOLD: u64 = 10_239;
const LIMB: u32 = 44;
const LOW: u64 = (1 << LIMB) - 1;
/// Q as an integer.
pub const Q: I192 = I192::pow2(132).sub(I192::from_i64(FOLD as i64));

/// A residue in [0, Q).
#[derive(Clone, Copy, Default)]
#[cfg_attr(feature = "lab", derive(Debug, PartialEq, Eq))]
pub struct Zq([u64; 3]);

impl zeroize::DefaultIsZeroes for Zq {}

/// A sum of products that is reduced once. It holds up to 2^22 products, as three sums of two words each.
#[derive(Clone, Copy, Default)]
pub struct Sum([u64; 6]);

impl zeroize::DefaultIsZeroes for Sum {}

fn wide(a: u64, b: u64) -> u128 {
    (a as u128).wrapping_mul(b as u128)
}

/// The residue of limbs whose value lies below 2 Q, the top one with up to 45 bits.
fn settle(x: [u64; 3]) -> Zq {
    // x + FOLD reaches 2^132 just if x is Q or more.
    let a = x[0].wrapping_add(FOLD);
    let b = x[1].wrapping_add(a >> LIMB);
    let c = x[2].wrapping_add(b >> LIMB);
    let over = black_box((c >> LIMB).wrapping_neg());
    Zq([
        x[0] ^ (over & (x[0] ^ (a & LOW))),
        x[1] ^ (over & (x[1] ^ (b & LOW))),
        x[2] ^ (over & (x[2] ^ (c & LOW))),
    ])
}

/// The residue of a + b 2^44 + c 2^88, each below 2^126.
fn fold(a: u128, b: u128, c: u128) -> Zq {
    let b = b.wrapping_add(a >> LIMB);
    let c = c.wrapping_add(b >> LIMB);
    let a = ((a as u64 & LOW) as u128).wrapping_add((c >> LIMB).wrapping_mul(FOLD as u128));
    let b = ((b as u64 & LOW) as u128).wrapping_add(a >> LIMB);
    let c = (c as u64 & LOW).wrapping_add((b >> LIMB) as u64);
    let a = (a as u64 & LOW).wrapping_add((c >> LIMB).wrapping_mul(FOLD));
    let b = (b as u64 & LOW).wrapping_add(a >> LIMB);
    settle([a & LOW, b & LOW, (c & LOW).wrapping_add(b >> LIMB)])
}

impl Sum {
    /// The empty sum.
    pub const ZERO: Sum = Sum([0; 6]);

    /// Adds x to sum i. The carry is written out, since a sum of two-word values compiles to slower loops.
    #[inline(always)]
    fn add(&mut self, i: usize, x: u128) {
        let (low, carry) = self.0[2 * i].overflowing_add(x as u64);
        self.0[2 * i] = low;
        self.0[2 * i + 1] = self.0[2 * i + 1].wrapping_add((x >> 64) as u64).wrapping_add(carry as u64);
    }

    /// Adds a b. Terms of weight 2^132 and above come in times FOLD, so each product lies below 2^102.
    #[inline(always)]
    pub fn add_product(&mut self, a: &Zq, b: &Zq) {
        let (a, b) = (&a.0, &b.0);
        let (one, two) = (b[1].wrapping_mul(FOLD), b[2].wrapping_mul(FOLD));
        self.add(0, wide(a[0], b[0]).wrapping_add(wide(a[1], two)).wrapping_add(wide(a[2], one)));
        self.add(1, wide(a[0], b[1]).wrapping_add(wide(a[1], b[0])).wrapping_add(wide(a[2], two)));
        self.add(2, wide(a[0], b[2]).wrapping_add(wide(a[1], b[1])).wrapping_add(wide(a[2], b[0])));
    }

    /// Adds k a, for k below 2^50.
    #[inline(always)]
    pub fn add_small(&mut self, a: &Zq, k: u64) {
        for i in 0..3 {
            self.add(i, wide(a.0[i], k));
        }
    }

    /// The residue of the sum.
    #[inline]
    pub fn reduce(&self) -> Zq {
        let s = &self.0;
        fold(
            s[0] as u128 | (s[1] as u128) << 64,
            s[2] as u128 | (s[3] as u128) << 64,
            s[4] as u128 | (s[5] as u128) << 64,
        )
    }
}

impl Zq {
    /// 0.
    pub const ZERO: Zq = Zq([0; 3]);
    /// 1.
    pub const ONE: Zq = Zq([1, 0, 0]);

    /// The residue of a word.
    pub const fn from_u64(x: u64) -> Zq {
        Zq([x & LOW, x >> LIMB, 0])
    }

    /// The residue of low + 2^128 top.
    pub fn from_words(low: u128, top: u64) -> Zq {
        fold(
            (low as u64 & LOW) as u128,
            ((low >> LIMB) as u64 & LOW) as u128,
            (low >> 88) | (top as u128) << 40,
        )
    }

    /// The residue of a signed integer.
    pub fn from_big(x: I192) -> Zq {
        // 2^192 is FOLD 2^60, and a negative x is its words less 2^192.
        let words = Zq::from_words(x.0[0] as u128 | (x.0[1] as u128) << 64, x.0[2]);
        words - Zq([0, FOLD << 16, 0]).masked(black_box(x.sign()))
    }

    /// The same for two words.
    pub fn from_i128(x: i128) -> Zq {
        Zq::from_big(I192::from_i128(x))
    }

    /// The same for one word.
    pub fn from_i64(x: i64) -> Zq {
        Zq::from_big(I192::from_i64(x))
    }

    /// The value in [0, Q).
    pub fn value(&self) -> I192 {
        let x = &self.0;
        I192([x[0] | x[1] << 44, x[1] >> 20 | x[2] << 24, x[2] >> 40])
    }

    /// The value in (-Q/2, Q/2).
    pub fn centred(&self) -> I192 {
        let x = self.value();
        I192::select(Q.shr(1).less(x), x.sub(Q), x)
    }

    /// The residue under a mask of all ones, and zero under a mask of zeros.
    pub fn masked(&self, mask: u64) -> Zq {
        Zq([self.0[0] & mask, self.0[1] & mask, self.0[2] & mask])
    }

    /// 0 just if the residue is zero.
    pub fn any(&self) -> u64 {
        self.0[0] | self.0[1] | self.0[2]
    }

    /// The power, for a public exponent.
    pub fn pow(&self, e: I192) -> Zq {
        let mut out = Zq::ONE;
        let mut i = e.bits();
        while i > 0 {
            i -= 1;
            out = out * out;
            if e.shr(i).0[0] & 1 == 1 {
                out = out * *self;
            }
        }
        out
    }

    /// The inverse, or zero for zero.
    pub fn inverse(&self) -> Zq {
        self.pow(Q.sub(I192::from_i64(2)))
    }

    /// For tests: the value in 17 bytes.
    #[cfg(feature = "lab")]
    pub fn bytes(&self) -> [u8; 17] {
        let (x, mut out) = (self.value(), [0u8; 17]);
        out[..8].copy_from_slice(&x.0[0].to_le_bytes());
        out[8..16].copy_from_slice(&x.0[1].to_le_bytes());
        out[16] = x.0[2] as u8;
        out
    }

    /// A uniform residue: the low 132 bits of 17 bytes, drawn again at Q or above. The count of tries shows.
    pub fn draw(s: &mut Stream) -> Zq {
        let mut out = [Zq::ZERO];
        Zq::fill(s, &mut out);
        out[0]
    }

    /// As many such draws in a row as out holds. It reads up to eight candidates at once, and no byte beyond the last.
    pub fn fill(s: &mut Stream, out: &mut [Zq]) {
        let (mut b, mut done) = ([0u8; 136], 0);
        while done < out.len() {
            let count = if out.len() - done < 8 { out.len() - done } else { 8 };
            s.squeeze(&mut b[..17 * count]);
            done = keep(&b[..17 * count], out, done);
        }
        b.zeroize();
    }
}

/// Writes the candidates below Q from place done on, and gives the next place.
fn keep(b: &[u8], out: &mut [Zq], mut done: usize) -> usize {
    for i in 0..b.len() / 17 {
        let x = limbs(word(b, 17 * i), b[17 * i + 16] as u64 & 15);
        if ct::open(above(x)) == 0 {
            out[done] = Zq(x);
            done += 1;
        }
    }
    done
}

/// The 16 bytes from at on, lowest first.
#[inline(always)]
fn word(b: &[u8], at: usize) -> u128 {
    let mut x = [0u8; 16];
    x.copy_from_slice(&b[at..at + 16]);
    u128::from_le_bytes(x)
}

/// The limbs of low + 2^128 top, for top below 16.
#[inline(always)]
fn limbs(low: u128, top: u64) -> [u64; 3] {
    [low as u64 & LOW, (low >> LIMB) as u64 & LOW, (low >> 88) as u64 | top << 40]
}

/// 1 if the limbs stand for Q or more, and else 0.
#[inline(always)]
fn above(x: [u64; 3]) -> u64 {
    x[2].wrapping_add(x[1].wrapping_add(x[0].wrapping_add(FOLD) >> LIMB) >> LIMB) >> LIMB
}

impl Add for Zq {
    type Output = Zq;
    #[inline]
    fn add(self, o: Zq) -> Zq {
        let a = self.0[0].wrapping_add(o.0[0]);
        let b = self.0[1].wrapping_add(o.0[1]).wrapping_add(a >> LIMB);
        settle([a & LOW, b & LOW, self.0[2].wrapping_add(o.0[2]).wrapping_add(b >> LIMB)])
    }
}

impl Sub for Zq {
    type Output = Zq;
    #[inline]
    fn sub(self, o: Zq) -> Zq {
        let a = self.0[0].wrapping_sub(o.0[0]);
        let b = self.0[1].wrapping_sub(o.0[1]).wrapping_sub(a >> 63);
        let c = self.0[2].wrapping_sub(o.0[2]).wrapping_sub(b >> 63);
        // Below zero, adding Q is adding 2^132 and taking FOLD off.
        let a = (a & LOW).wrapping_sub(FOLD & black_box((c >> 63).wrapping_neg()));
        let b = (b & LOW).wrapping_sub(a >> 63);
        Zq([a & LOW, b & LOW, (c & LOW).wrapping_sub(b >> 63) & LOW])
    }
}

impl Neg for Zq {
    type Output = Zq;
    #[inline]
    fn neg(self) -> Zq {
        Zq::ZERO - self
    }
}

impl Mul for Zq {
    type Output = Zq;
    #[inline]
    fn mul(self, o: Zq) -> Zq {
        let mut s = Sum::ZERO;
        s.add_product(&self, &o);
        s.reduce()
    }
}

impl AddAssign for Zq {
    #[inline]
    fn add_assign(&mut self, o: Zq) {
        *self = *self + o;
    }
}

impl SubAssign for Zq {
    #[inline]
    fn sub_assign(&mut self, o: Zq) {
        *self = *self - o;
    }
}

/// Bytes of so many packed residues.
pub const fn bytes(count: usize) -> usize {
    (BITS * count).div_ceil(8)
}

/// Appends residues at 132 bits each, lowest bits first, with zero bits up to a whole byte.
pub fn pack(values: &[Zq], out: &mut Vec<u8>) {
    out.reserve(bytes(values.len()));
    for i in 0..values.len().div_ceil(2) {
        let x = values[2 * i].0;
        out.extend_from_slice(&(x[0] as u128 | (x[1] as u128) << LIMB | (x[2] as u128) << 88).to_le_bytes());
        if 2 * i + 1 < values.len() {
            let y = values[2 * i + 1].0;
            out.push((x[2] >> 40 | y[0] << 4) as u8);
            out.extend_from_slice(
                &((y[0] >> 4) as u128 | (y[1] as u128) << 40 | (y[2] as u128) << 84).to_le_bytes(),
            );
        } else {
            out.push((x[2] >> 40) as u8);
        }
    }
}

/// The count residues that fill these bytes, and 0 just if each lies below Q and the unused bits are zero. The
/// caller has tested the length.
pub fn unpack_masked(b: &[u8], count: usize) -> (Vec<Zq>, u64) {
    let (mut out, mut off) = (Vec::with_capacity(count), 0);
    for i in 0..count.div_ceil(2) {
        let middle = b[33 * i + 16] as u64;
        let x = limbs(word(b, 33 * i), middle & 15);
        off |= above(x);
        out.push(Zq(x));
        if 2 * i + 1 < count {
            let high = word(b, 33 * i + 17);
            let y = limbs(high << 4 | (middle >> 4) as u128, (high >> 124) as u64);
            off |= above(y);
            out.push(Zq(y));
        } else {
            off |= middle >> 4;
        }
    }
    (out, off)
}

/// The same for public bytes, or None at another length or form.
pub fn unpack(b: &[u8], count: usize) -> Option<Vec<Zq>> {
    if b.len() != bytes(count) {
        return None;
    }
    let (out, off) = unpack_masked(b, count);
    if ct::open(off) == 0 { Some(out) } else { None }
}

/// The inner product of two lists of one length.
pub fn dot(a: &[Zq], b: &[Zq]) -> Zq {
    let mut s = Sum::ZERO;
    for i in 0..a.len() {
        s.add_product(&a[i], &b[i]);
    }
    s.reduce()
}

/// The weight at the point x of the member at this place, on the points j + 1 of a set. All values are public.
pub fn lagrange(set: &[usize], place: usize, x: i64) -> Zq {
    let (mut above, mut below) = (Zq::ONE, Zq::ONE);
    for i in 0..set.len() {
        if i != place {
            above = above * Zq::from_i64(x - set[i] as i64 - 1);
            below = below * Zq::from_i64(set[place] as i64 - set[i] as i64);
        }
    }
    above * below.inverse()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_last_carry_of_a_fold_counts() {
        let (low, high) = (LOW as u128, (1u128 << 120) + LOW as u128);
        let middle = (LOW - (FOLD << 32 & LOW)) as u128;
        let up = Zq::from_u64(1 << LIMB);
        let due = Zq::from_words(low, 0) + (Zq::from_words(middle, 0) + Zq::from_words(high, 0) * up) * up;
        assert_eq!(fold(low, middle, high).0, due.0);
    }

    #[test]
    fn a_candidate_at_q_or_above_is_skipped() {
        let (mut b, mut out) = ([255u8; 68], [Zq::ZERO; 4]);
        // Q - 1 under set high bits, Q, 2^132 - 1 and 7.
        (b[0], b[1], b[17], b[18]) = (0x00, 0xd8, 0x01, 0xd8);
        b[51..].fill(0);
        (b[51], b[67]) = (7, 0xf0);
        assert_eq!(keep(&b, &mut out, 1), 3);
        assert_eq!(out.map(|x| x.0), [Zq::ZERO, -Zq::ONE, Zq::from_u64(7), Zq::ZERO].map(|x| x.0));
    }
}
