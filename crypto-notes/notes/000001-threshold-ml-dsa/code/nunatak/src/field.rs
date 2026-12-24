//! The fields of the distributed proofs: GF(2^256) for the engine and an extension of degree 11 of Z_q for key
//! generation.
//!
//! A proof checks relations over a small field, its [Scalar] (a bit, or a value of Z_q), and computes in a large
//! extension of it, its [Field], where a coin misses a false relation with chance at most d / (|F| - 2^16) at a level
//! of degree d, below 2^-244 in either field for degrees below 256. No function here branches on, indexes by or
//! divides by an element, apart from [Field::inv], which serves public values alone, and [Field::coin], whose time
//! shows only how many candidates it refused. [Field::is_node] runs on hidden coins too, and gives its verdict with no
//! branch. Equality (==) is for public values; [Field::is_zero] is the constant-time test.
use crate::draw::below_q;
use crate::params::Q;
use mldsa::Stream;
use mldsa::ring;
use zeroize::Zeroize;

/// An element of the field in which the relations hold.
pub trait Scalar: Copy + zeroize::Zeroize {
    /// 0.
    fn zero() -> Self;
    /// 1.
    fn one() -> Self;
    /// self + other.
    fn add(self, other: Self) -> Self;
    /// self - other.
    fn sub(self, other: Self) -> Self;
    /// self times other.
    fn mul(self, other: Self) -> Self;
    /// Whether self is 0, without a branch.
    fn is_zero(self) -> bool;
}

/// GF(2), held in the low bit of a byte. Tables hold 0 or 1, and every operation reads the low bit alone.
impl Scalar for u8 {
    fn zero() -> u8 {
        0
    }

    fn one() -> u8 {
        1
    }

    fn add(self, other: u8) -> u8 {
        (self ^ other) & 1
    }

    fn sub(self, other: u8) -> u8 {
        (self ^ other) & 1
    }

    fn mul(self, other: u8) -> u8 {
        self & other & 1
    }

    fn is_zero(self) -> bool {
        self & 1 == 0
    }
}

/// Z_q, held as a value below q.
impl Scalar for u32 {
    fn zero() -> u32 {
        0
    }

    fn one() -> u32 {
        1
    }

    fn add(self, other: u32) -> u32 {
        ring::add(self, other)
    }

    fn sub(self, other: u32) -> u32 {
        ring::sub(self, other)
    }

    fn mul(self, other: u32) -> u32 {
        ring::mul(self, other)
    }

    fn is_zero(self) -> bool {
        self == 0
    }
}

/// The field of a proof: an extension of its [Scalar] field with about 2^256 elements.
pub trait Field: Copy + Eq + zeroize::DefaultIsZeroes {
    /// The field of the relations.
    type Base: Scalar;
    /// The bytes of an element on the wire.
    const BYTES: usize;
    /// 0.
    fn zero() -> Self;
    /// 1.
    fn one() -> Self;
    /// self + other.
    fn add(self, other: Self) -> Self;
    /// self - other.
    fn sub(self, other: Self) -> Self;
    /// -self.
    fn neg(self) -> Self;
    /// self times other.
    fn mul(self, other: Self) -> Self;
    /// 1 / self, and 0 for 0. Slow, and for public values alone.
    fn inv(self) -> Self;
    /// Whether self is 0, without a branch.
    fn is_zero(self) -> bool;
    /// The interpolation node i, for i below 2^16: the small integer i.
    fn node(i: u32) -> Self;
    /// Whether self is one of the first 2^16 elements, the nodes, which a coin never is, without a branch.
    fn is_node(self) -> bool;
    /// A value of the small field, as an element.
    fn embed(b: Self::Base) -> Self;
    /// self times a value of the small field, faster than [Field::mul].
    fn scale(self, b: Self::Base) -> Self;
    /// A uniform element.
    fn draw(stream: &mut Stream) -> Self;
    /// A uniform element that is not a node: a coin of a proof.
    fn coin(stream: &mut Stream) -> Self;
    /// The first count weights from a hidden coin's seed (hash.rs).
    fn weights(seed: &[u8; 32], count: usize) -> Vec<Self>;
    /// The first count weights from the oracle's own stream H'(sid, g_0) (hash.rs).
    fn oracle_weights(sid: &[u8; 64], first: &[u8; 64], count: usize) -> Vec<Self>;
    /// The point that follows a chain's input (hash.rs).
    fn point(sid: &[u8; 64], input: &[u8]) -> Self;
    /// Writes the BYTES bytes of self.
    fn to_bytes(&self, out: &mut [u8]);
    /// The element of BYTES bytes, or None if they are too few, too many or not canonical.
    fn from_bytes(bytes: &[u8]) -> Option<Self>;
}

/// An element of GF(2^256) = GF(2)[x]/(x^256 + x^10 + x^5 + x^2 + 1), by four words: bit i of the whole is the
/// coefficient of x^i, and the bytes are little-endian. Its small field is GF(2) in a byte.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Gf256(pub [u64; 4]);

impl zeroize::DefaultIsZeroes for Gf256 {}

/// The bits of a word whose places are i mod 5. A product of two such parts has at most 13 terms at a place, so
/// its integer product holds each count in four bits and no carry reaches the next place of its class.
const HOLES: [u64; 5] =
    [0x1084210842108421, 0x2108421084210842, 0x4210842108421084, 0x8421084210842108, 0x0842108421084210];

/// The places of 128 bits that are r mod 5: those of HOLES[r] in the low word and of HOLES[r + 1] in the high one,
/// as 64 is 4 mod 5.
const CLASSES: [u128; 5] = [
    0x21084210842108421084210842108421,
    0x42108421084210842108421084210842,
    0x84210842108421084210842108421084,
    0x08421084210842108421084210842108,
    0x10842108421084210842108421084210,
];

/// The carry-less product of two words, by 25 integer products of parts with holes (BearSSL's bmul64, with five
/// classes in place of four, so that one 128-bit product needs no second pass for the high half). The parts of y
/// stand twice in a row, so that the part of class r - i is ys[r + 5 - i] with no remainder taken.
#[inline(always)]
fn clmul(x: u64, y: u64) -> u128 {
    let mut xs = [0u128; 5];
    let mut ys = [0u128; 10];
    for i in 0..5 {
        xs[i] = (x & HOLES[i]) as u128;
        ys[i] = (y & HOLES[i]) as u128;
        ys[i + 5] = ys[i];
    }
    let mut z = 0u128;
    for r in 0..5 {
        let mut acc = 0u128;
        for i in 0..5 {
            acc ^= xs[i].wrapping_mul(ys[r + 5 - i]);
        }
        z |= acc & CLASSES[r];
    }
    z
}

/// The carry-less product of two numbers of two words, by Karatsuba's three products.
#[inline(always)]
fn clmul2(a0: u64, a1: u64, b0: u64, b1: u64) -> [u64; 4] {
    let lo = clmul(a0, b0);
    let hi = clmul(a1, b1);
    let mid = clmul(a0 ^ a1, b0 ^ b1) ^ lo ^ hi;
    [lo as u64, (lo >> 64) as u64 ^ mid as u64, hi as u64 ^ (mid >> 64) as u64, (hi >> 64) as u64]
}

/// The carry-less product of two numbers of four words, by Karatsuba's three products.
#[inline(always)]
fn clmul4(a: &[u64; 4], b: &[u64; 4]) -> [u64; 8] {
    let lo = clmul2(a[0], a[1], b[0], b[1]);
    let hi = clmul2(a[2], a[3], b[2], b[3]);
    let mut mid = clmul2(a[0] ^ a[2], a[1] ^ a[3], b[0] ^ b[2], b[1] ^ b[3]);
    for i in 0..4 {
        mid[i] ^= lo[i] ^ hi[i];
    }
    let mut z = [0u64; 8];
    for i in 0..4 {
        z[i] ^= lo[i];
        z[i + 2] ^= mid[i];
        z[i + 4] ^= hi[i];
    }
    z
}

/// A product of eight words modulo x^256 + x^10 + x^5 + x^2 + 1. Word k above the fourth stands for x^(64 k), that is
/// x^(64 (k - 4)) (x^10 + x^5 + x^2 + 1); the top word goes first, since its carry lands in word 4.
#[inline(always)]
fn reduce(h: [u64; 8]) -> [u64; 4] {
    let mut h = h;
    for i in 0..4 {
        let k = 7 - i;
        let t = h[k];
        h[k - 4] ^= t ^ (t << 2) ^ (t << 5) ^ (t << 10);
        h[k - 3] ^= (t >> 62) ^ (t >> 59) ^ (t >> 54);
    }
    [h[0], h[1], h[2], h[3]]
}

impl Field for Gf256 {
    type Base = u8;
    const BYTES: usize = 32;

    fn zero() -> Gf256 {
        Gf256([0; 4])
    }

    fn one() -> Gf256 {
        Gf256([1, 0, 0, 0])
    }

    fn add(self, other: Gf256) -> Gf256 {
        let (a, b) = (self.0, other.0);
        Gf256([a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]])
    }

    fn sub(self, other: Gf256) -> Gf256 {
        self.add(other)
    }

    fn neg(self) -> Gf256 {
        self
    }

    fn mul(self, other: Gf256) -> Gf256 {
        Gf256(reduce(clmul4(&self.0, &other.0)))
    }

    /// self^(2^256 - 2), the square of self^(2^255 - 1).
    fn inv(self) -> Gf256 {
        let mut t = self;
        for _ in 1..255u32 {
            t = t.mul(t).mul(self);
        }
        t.mul(t)
    }

    fn is_zero(self) -> bool {
        let a = self.0;
        (a[0] | a[1] | a[2] | a[3]) == 0
    }

    fn node(i: u32) -> Gf256 {
        Gf256([i as u64, 0, 0, 0])
    }

    fn is_node(self) -> bool {
        let a = self.0;
        ((a[1] | a[2] | a[3]) == 0) & (a[0] < 1 << 16)
    }

    fn embed(b: u8) -> Gf256 {
        Gf256([(b & 1) as u64, 0, 0, 0])
    }

    fn scale(self, b: u8) -> Gf256 {
        let m = 0u64.wrapping_sub((b & 1) as u64);
        let a = self.0;
        Gf256([a[0] & m, a[1] & m, a[2] & m, a[3] & m])
    }

    fn draw(stream: &mut Stream) -> Gf256 {
        let mut b = [0u8; 32];
        stream.squeeze(&mut b);
        let mut a = [0u64; 4];
        for i in 0..4 {
            a[i] = word(&b, 8 * i);
        }
        Gf256(a)
    }

    fn coin(stream: &mut Stream) -> Gf256 {
        Gf256(crate::hash::coin_words(stream))
    }

    fn weights(seed: &[u8; 32], count: usize) -> Vec<Gf256> {
        let mut words = crate::hash::weight_words(seed, count);
        let mut out = Vec::with_capacity(count);
        for i in 0..words.len() {
            out.push(Gf256(words[i]));
        }
        words.zeroize();
        out
    }

    fn oracle_weights(sid: &[u8; 64], first: &[u8; 64], count: usize) -> Vec<Gf256> {
        let mut words = crate::hash::oracle_words(sid, first, count);
        let mut out = Vec::with_capacity(count);
        for i in 0..words.len() {
            out.push(Gf256(words[i]));
        }
        words.zeroize();
        out
    }

    fn point(sid: &[u8; 64], input: &[u8]) -> Gf256 {
        Gf256(crate::hash::point_words(sid, input))
    }

    fn to_bytes(&self, out: &mut [u8]) {
        for i in 0..4 {
            out[8 * i..8 * i + 8].copy_from_slice(&self.0[i].to_le_bytes());
        }
    }

    fn from_bytes(bytes: &[u8]) -> Option<Gf256> {
        if bytes.len() != 32 {
            return None;
        }
        let mut a = [0u64; 4];
        for i in 0..4 {
            a[i] = word(bytes, 8 * i);
        }
        Some(Gf256(a))
    }
}

/// The little-endian word at place at.
fn word(bytes: &[u8], at: usize) -> u64 {
    let mut b = [0u8; 8];
    b.copy_from_slice(&bytes[at..at + 8]);
    u64::from_le_bytes(b)
}

/// The degree of [Fq11] over Z_q.
pub const DEGREE: usize = 11;
/// a, with x^11 = a in [Fq11]: the least a >= 2 that is not an 11th power mod q, so that x^11 - a is irreducible
/// (11 divides q - 1).
pub const ROOT: u32 = 2;
/// zeta = a^((q - 1) / 11), an 11th root of unity: the Frobenius map multiplies coefficient i by zeta^i.
const ZETA: u32 = 4690951;

/// An element of Z_q[x]/(x^11 - 2), by its 11 coefficients below q, lowest first; 3 little-endian bytes each on
/// the wire. Its small field is Z_q.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Fq11(pub [u32; DEGREE]);

impl zeroize::DefaultIsZeroes for Fq11 {}

/// x^e mod q, for public values.
fn power(x: u32, e: u32) -> u32 {
    let mut result = 1;
    let mut base = x;
    let mut e = e;
    while e > 0 {
        if e & 1 == 1 {
            result = ring::mul(result, base);
        }
        base = ring::mul(base, base);
        e >>= 1;
    }
    result
}

impl Fq11 {
    /// sigma^j(self), where sigma raises to the power q: coefficient i times zeta^(i j).
    fn frobenius(self, j: usize) -> Fq11 {
        let step = power(ZETA, j as u32);
        let mut factor = 1;
        let mut c = [0u32; DEGREE];
        for i in 0..DEGREE {
            c[i] = ring::mul(self.0[i], factor);
            factor = ring::mul(factor, step);
        }
        Fq11(c)
    }
}

impl Field for Fq11 {
    type Base = u32;
    const BYTES: usize = 3 * DEGREE;

    fn zero() -> Fq11 {
        Fq11([0; DEGREE])
    }

    fn one() -> Fq11 {
        Fq11::embed(1)
    }

    fn add(self, other: Fq11) -> Fq11 {
        let mut c = [0u32; DEGREE];
        for i in 0..DEGREE {
            c[i] = ring::add(self.0[i], other.0[i]);
        }
        Fq11(c)
    }

    fn sub(self, other: Fq11) -> Fq11 {
        let mut c = [0u32; DEGREE];
        for i in 0..DEGREE {
            c[i] = ring::sub(self.0[i], other.0[i]);
        }
        Fq11(c)
    }

    fn neg(self) -> Fq11 {
        Fq11::zero().sub(self)
    }

    /// The 121 products, with x^(11 + k) = 2 x^k: each sum of 11 products lies below 11 q^2 < 2^50.
    fn mul(self, other: Fq11) -> Fq11 {
        let (a, b) = (self.0, other.0);
        let mut wrapped = [0u32; DEGREE];
        for i in 0..DEGREE {
            wrapped[i] = ring::mul(ROOT, b[i]);
        }
        let mut c = [0u32; DEGREE];
        for k in 0..DEGREE {
            let mut s = 0u64;
            for i in 0..k + 1 {
                s = s.wrapping_add((a[i] as u64).wrapping_mul(b[k - i] as u64));
            }
            for i in k + 1..DEGREE {
                s = s.wrapping_add((a[i] as u64).wrapping_mul(wrapped[k + DEGREE - i] as u64));
            }
            c[k] = ring::reduce(s);
        }
        Fq11(c)
    }

    /// The other ten conjugates multiply to N(self) / self, and the norm N(self) lies in Z_q.
    fn inv(self) -> Fq11 {
        let mut rest = Fq11::one();
        for j in 1..DEGREE {
            rest = rest.mul(self.frobenius(j));
        }
        let norm = self.mul(rest).0[0];
        rest.scale(power(norm, Q - 2))
    }

    fn is_zero(self) -> bool {
        let mut any = 0;
        for i in 0..DEGREE {
            any |= self.0[i];
        }
        any == 0
    }

    fn node(i: u32) -> Fq11 {
        Fq11::embed(ring::reduce(i as u64))
    }

    /// A value with a coefficient of q or more counts as a node too, since it may stand for one: the field of the
    /// struct is pub, and only from_bytes and the draws make canonical values.
    fn is_node(self) -> bool {
        let mut high = 0;
        let mut out_of_range = 0;
        for i in 0..DEGREE {
            out_of_range |= ((Q - 1).wrapping_sub(self.0[i]) | self.0[i]) >> 31;
        }
        for i in 1..DEGREE {
            high |= self.0[i];
        }
        ((high == 0) & (self.0[0] < 1 << 16)) | (out_of_range != 0)
    }

    fn embed(b: u32) -> Fq11 {
        let mut c = [0u32; DEGREE];
        c[0] = b;
        Fq11(c)
    }

    fn scale(self, b: u32) -> Fq11 {
        let mut c = [0u32; DEGREE];
        for i in 0..DEGREE {
            c[i] = ring::mul(self.0[i], b);
        }
        Fq11(c)
    }

    fn draw(stream: &mut Stream) -> Fq11 {
        let mut c = [0u32; DEGREE];
        for i in 0..DEGREE {
            c[i] = below_q(stream);
        }
        Fq11(c)
    }

    fn coin(stream: &mut Stream) -> Fq11 {
        Fq11(crate::hash::coin_residues(stream))
    }

    fn weights(seed: &[u8; 32], count: usize) -> Vec<Fq11> {
        let mut values = crate::hash::weight_residues(seed, count);
        let mut out = Vec::with_capacity(count);
        for i in 0..values.len() {
            out.push(Fq11(values[i]));
        }
        values.zeroize();
        out
    }

    fn oracle_weights(sid: &[u8; 64], first: &[u8; 64], count: usize) -> Vec<Fq11> {
        let mut values = crate::hash::oracle_residues(sid, first, count);
        let mut out = Vec::with_capacity(count);
        for i in 0..values.len() {
            out.push(Fq11(values[i]));
        }
        values.zeroize();
        out
    }

    fn point(sid: &[u8; 64], input: &[u8]) -> Fq11 {
        Fq11(crate::hash::point_residues(sid, input))
    }

    fn to_bytes(&self, out: &mut [u8]) {
        for i in 0..DEGREE {
            let c = self.0[i];
            out[3 * i] = c as u8;
            out[3 * i + 1] = (c >> 8) as u8;
            out[3 * i + 2] = (c >> 16) as u8;
        }
    }

    /// A coefficient of q or more makes the top bit of q - 1 - c set, so the refusal needs no branch per coefficient.
    fn from_bytes(bytes: &[u8]) -> Option<Fq11> {
        if bytes.len() != 3 * DEGREE {
            return None;
        }
        let mut c = [0u32; DEGREE];
        let mut bad = 0u32;
        for i in 0..DEGREE {
            c[i] = bytes[3 * i] as u32 | (bytes[3 * i + 1] as u32) << 8 | (bytes[3 * i + 2] as u32) << 16;
            bad |= (Q - 1).wrapping_sub(c[i]) >> 31;
        }
        if ct::open(bad == 0) { Some(Fq11(c)) } else { None }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use mldsa::Xof;

    fn stream(label: &str) -> Stream {
        Xof::labelled(b"nunatak/test").with(&harness::seed::fixed::<32>(label, 0)).finish()
    }

    /// The carry-less product, bit by bit.
    fn clmul_slow(x: u64, y: u64) -> u128 {
        let mut z = 0u128;
        for i in 0..64 {
            if (y >> i) & 1 == 1 {
                z ^= (x as u128) << i;
            }
        }
        z
    }

    /// The product in GF(2)[x]/(x^256 + the terms of taps), by shifts and additions.
    fn mul_slow(a: [u64; 4], b: [u64; 4], taps: &[u32]) -> [u64; 4] {
        let mut r = [0u64; 4];
        for i in 0..256 {
            let bit = 255 - i;
            let top = r[3] >> 63;
            r = [r[0] << 1, r[1] << 1 | r[0] >> 63, r[2] << 1 | r[1] >> 63, r[3] << 1 | r[2] >> 63];
            if top == 1 {
                for &t in taps {
                    r[(t / 64) as usize] ^= 1 << (t % 64);
                }
            }
            if (b[bit / 64] >> (bit % 64)) & 1 == 1 {
                for k in 0..4 {
                    r[k] ^= a[k];
                }
            }
        }
        r
    }

    /// x^(2^256) = x and x^(2^128) != x: every factor of the modulus has a degree that divides 256, and not all
    /// divide 128, so one factor has degree 256.
    fn irreducible(mul: &dyn Fn([u64; 4], [u64; 4]) -> [u64; 4]) -> bool {
        let x = [2u64, 0, 0, 0];
        let mut t = x;
        let mut at_128 = x;
        for i in 0..256 {
            t = mul(t, t);
            if i == 127 {
                at_128 = t;
            }
        }
        t == x && at_128 != x
    }

    #[test]
    fn holes_are_classes_mod_five() {
        for i in 0..5 {
            let mut m = 0u64;
            for p in 0..64 {
                if p % 5 == i {
                    m |= 1 << p;
                }
            }
            assert_eq!(HOLES[i], m);
        }
    }

    #[test]
    fn classes_join_holes() {
        for r in 0..5 {
            assert_eq!(CLASSES[r], (HOLES[(r + 1) % 5] as u128) << 64 | HOLES[r] as u128);
        }
    }

    #[test]
    fn clmul_matches_bit_by_bit() {
        let mut s = stream("clmul");
        let edges = [0u64, 1, u64::MAX, 0x8000_0000_0000_0000, 0xaaaa_aaaa_aaaa_aaaa];
        for &x in &edges {
            for &y in &edges {
                assert_eq!(clmul(x, y), clmul_slow(x, y));
            }
        }
        for _ in 0..2000 {
            let x = Gf256::draw(&mut s).0[0];
            let y = Gf256::draw(&mut s).0[1];
            assert_eq!(clmul(x, y), clmul_slow(x, y));
        }
    }

    /// The control for the five classes: with four, a place can hold 16 terms, and all ones give a wrong product.
    #[test]
    fn four_classes_would_carry() {
        let four =
            [0x1111_1111_1111_1111u64, 0x2222_2222_2222_2222, 0x4444_4444_4444_4444, 0x8888_8888_8888_8888];
        let (x, y) = (u64::MAX, u64::MAX);
        let mut z = 0u128;
        for r in 0..4 {
            let mut acc = 0u128;
            for i in 0..4 {
                acc ^= ((x & four[i]) as u128).wrapping_mul((y & four[(r + 4 - i) % 4]) as u128);
            }
            let mask = (four[r] as u128) << 64 | four[r] as u128;
            z |= acc & mask;
        }
        assert_ne!(z, clmul_slow(x, y));
    }

    #[test]
    fn gf256_matches_reference() {
        let mut s = stream("gf256");
        let ones = Gf256([u64::MAX; 4]);
        assert_eq!(ones.mul(ones).0, mul_slow(ones.0, ones.0, &[10, 5, 2, 0]));
        for _ in 0..500 {
            let (a, b) = (Gf256::draw(&mut s), Gf256::draw(&mut s));
            assert_eq!(a.mul(b).0, mul_slow(a.0, b.0, &[10, 5, 2, 0]));
        }
    }

    #[test]
    fn gf256_modulus_is_irreducible() {
        assert!(irreducible(&|a, b| Gf256(a).mul(Gf256(b)).0));
        // Control: x^256 + x^2 + 1 is the square of x^128 + x + 1.
        assert!(!irreducible(&|a, b| mul_slow(a, b, &[2, 0])));
    }

    fn laws<F: Field>(label: &str) {
        let mut s = stream(label);
        assert!(F::zero().inv().is_zero());
        for _ in 0..20 {
            let (a, b, c) = (F::draw(&mut s), F::draw(&mut s), F::draw(&mut s));
            assert!(a.mul(b).mul(c) == a.mul(b.mul(c)));
            assert!(a.mul(b.add(c)) == a.mul(b).add(a.mul(c)));
            assert!(a.mul(b) == b.mul(a));
            assert!(a.mul(F::one()) == a);
            assert!(a.sub(b).add(b) == a && a.add(a.neg()).is_zero());
            assert!(a.mul(a.inv()) == F::one());
            assert!(!a.is_zero());
        }
    }

    #[test]
    fn gf256_laws() {
        laws::<Gf256>("gf256 laws");
        let a = Gf256::draw(&mut stream("gf256 scale"));
        assert!(a.scale(1) == a && a.scale(0).is_zero() && a.scale(1) == a.mul(Gf256::embed(1)));
    }

    #[test]
    fn fq11_laws() {
        laws::<Fq11>("fq11 laws");
        let a = Fq11::draw(&mut stream("fq11 scale"));
        assert!(a.scale(5) == a.mul(Fq11::embed(5)) && a.scale(0).is_zero());
    }

    #[test]
    fn nodes_and_coins() {
        assert!(Gf256::node(0).is_node() && Gf256::node(65535).is_node());
        assert!(!Gf256([65536, 0, 0, 0]).is_node() && !Gf256([1, 0, 0, 1]).is_node());
        assert!(Fq11::node(0).is_node() && Fq11::node(65535).is_node() && !Fq11::embed(65536).is_node());
        assert!(Gf256::node(3) != Gf256::node(5) && Fq11::node(3) != Fq11::node(5));
        // A value out of range may stand for a node, so it counts as one.
        assert!(
            Fq11([Q + 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).is_node()
                && Fq11([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Q]).is_node()
        );
        let mut s = stream("coins");
        for _ in 0..100 {
            assert!(!Gf256::coin(&mut s).is_node() && !Fq11::coin(&mut s).is_node());
        }
    }

    #[test]
    fn root_is_the_least_non_power() {
        let e = (Q - 1) / 11;
        assert_eq!(power(ROOT, e), ZETA);
        assert_ne!(ZETA, 1);
        // Every a from 2 up to ROOT is an 11th power (none when ROOT is 2).
        let mut a = 2;
        while a < ROOT {
            assert_eq!(power(a, e), 1);
            a += 1;
        }
        // Control: an 11th power passes the test of powers.
        assert_eq!(power(power(ROOT, 11), e), 1);
    }

    /// The product in Z_q[x]/(x^11 - 2), by wide sums.
    fn fq11_slow(a: [u32; 11], b: [u32; 11]) -> [u32; 11] {
        let mut wide = [0u128; 21];
        for i in 0..11 {
            for j in 0..11 {
                wide[i + j] += a[i] as u128 * b[j] as u128;
            }
        }
        let mut c = [0u32; 11];
        for k in 0..11 {
            let high = if k + 11 < 21 { wide[k + 11] } else { 0 };
            c[k] = ((wide[k] + ROOT as u128 * high) % Q as u128) as u32;
        }
        c
    }

    #[test]
    fn fq11_matches_reference() {
        let mut s = stream("fq11");
        let top = Fq11([Q - 1; 11]);
        assert_eq!(top.mul(top).0, fq11_slow(top.0, top.0));
        for _ in 0..500 {
            let (a, b) = (Fq11::draw(&mut s), Fq11::draw(&mut s));
            assert_eq!(a.mul(b).0, fq11_slow(a.0, b.0));
        }
    }

    #[test]
    fn fq11_norm_lies_in_zq() {
        let a = Fq11::draw(&mut stream("norm"));
        let mut rest = Fq11::one();
        for j in 1..DEGREE {
            rest = rest.mul(a.frobenius(j));
        }
        let n = a.mul(rest).0;
        assert!(n[0] != 0 && n[1..] == [0; 10]);
        // sigma^11 is the identity, and sigma is the power q.
        assert!(a.frobenius(11) == a);
        let mut p = a;
        let mut e = Q;
        let mut r = Fq11::one();
        while e > 0 {
            if e & 1 == 1 {
                r = r.mul(p);
            }
            p = p.mul(p);
            e >>= 1;
        }
        assert!(r == a.frobenius(1));
    }

    #[test]
    fn bytes() {
        let mut s = stream("bytes");
        let a = Gf256::draw(&mut s);
        let mut b = [0u8; 32];
        a.to_bytes(&mut b);
        assert!(Gf256::from_bytes(&b) == Some(a) && Gf256::from_bytes(&b[..31]).is_none());
        let c = Fq11::draw(&mut s);
        let mut d = [0u8; 33];
        c.to_bytes(&mut d);
        assert!(Fq11::from_bytes(&d) == Some(c) && Fq11::from_bytes(&d[..32]).is_none());
        let mut e = d;
        e[30..33].copy_from_slice(&[(Q - 1) as u8, ((Q - 1) >> 8) as u8, ((Q - 1) >> 16) as u8]);
        assert!(Fq11::from_bytes(&e).is_some());
        e[30..33].copy_from_slice(&[Q as u8, (Q >> 8) as u8, (Q >> 16) as u8]);
        assert!(Fq11::from_bytes(&e).is_none());
        e[32] = 0xff;
        assert!(Fq11::from_bytes(&e).is_none());
    }

    /// The tests on an element mod q see two equal coefficients, and one that is not the last.
    #[test]
    fn tests_on_an_element_see_two_equal_coefficients_and_an_early_one() {
        let with = |first: u32, second: u32| {
            let mut c = [0; DEGREE];
            (c[1], c[2]) = (first, second);
            Fq11(c)
        };
        assert!(with(0, 0).is_zero() && !with(7, 7).is_zero());
        assert!(
            with(0, 0).is_node() && !with(7, 7).is_node() && !with(7, 0).is_node() && with(Q, Q).is_node()
        );
        for (first, second, taken) in [(Q - 1, Q - 1, true), (Q, Q, false), (Q, 0, false)] {
            let mut bytes = [0; 3 * DEGREE];
            with(first, second).to_bytes(&mut bytes);
            assert_eq!(Fq11::from_bytes(&bytes).is_some(), taken);
        }
    }
}
