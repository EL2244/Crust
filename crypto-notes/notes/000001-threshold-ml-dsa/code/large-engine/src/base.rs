//! The rings of values and vectors over them. A vector holds planes, and a plane holds one coordinate of many wires,
//! one wire in each lane. Matrices and scalars are public.
use crate::Abort;
use mldsa::keccak::Stream;
use mldsa::ring;
use seed_engine::fq;
use seed_engine::hash;
use seed_engine::wire;
use zeroize::DefaultIsZeroes;
use zeroize::Zeroize;

/// A ring of values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ring {
    /// Bits.
    Bit,
    /// Values modulo 2^17, computed modulo 2^32.
    Small,
    /// Values modulo 2^64.
    Wide,
    /// Residues modulo q.
    Q,
    /// Values modulo 2^104, computed modulo 2^128, for wide wires. No place computes in this ring.
    Huge,
}

/// The rings in which places compute, in the order of messages.
pub const RINGS: [Ring; 4] = [Ring::Bit, Ring::Small, Ring::Wide, Ring::Q];

impl Ring {
    /// The bits of a value.
    pub fn bits(self) -> usize {
        [1, 17, 64, 23, 104][self as usize]
    }

    /// The coordinates of a point.
    pub fn planes(self) -> usize {
        if self == Ring::Q { 1 } else { 8 }
    }

    /// The values in a slot.
    pub fn lanes(self) -> usize {
        if self == Ring::Q { 1 } else { 4 }
    }

    /// The ring of wide masks for values of this one.
    pub fn wider(self) -> Option<Ring> {
        [None, Some(Ring::Wide), Some(Ring::Huge), None, None][self as usize]
    }

    /// The degree of the check ring over the values.
    pub fn degree(self) -> usize {
        if self == Ring::Q { fq::DEGREE } else { 256 }
    }

    /// Bytes of this many planes of count values with bits bits each. Each plane fills whole bytes.
    pub fn bytes(planes: usize, count: usize, bits: usize) -> usize {
        planes * wire::bytes(count, bits)
    }
}

/// Arithmetic on planes and on public scalars.
pub trait Base: Copy {
    /// The word of a plane.
    type Word: DefaultIsZeroes + PartialEq + core::fmt::Debug;
    /// The ring.
    const RING: Ring;
    /// Words of a plane with count lanes.
    fn words(count: usize) -> usize;
    /// a + b.
    fn add(a: u64, b: u64) -> u64;
    /// - a.
    fn neg(a: u64) -> u64;
    /// a b.
    fn mul(a: u64, b: u64) -> u64;
    /// Whether a public scalar is a unit.
    fn unit(a: u64) -> bool;
    /// 1 / a for a public unit.
    fn inverse(a: u64) -> u64;
    /// A scalar modulo 2^64 in this ring. Residues stay.
    fn of(a: u64) -> u64;
    /// Adds a x.
    fn add_scaled(out: &mut [Self::Word], x: &[Self::Word], a: u64);
    /// Adds x y, lane by lane.
    fn add_product(out: &mut [Self::Word], x: &[Self::Word], y: &[Self::Word]);
    /// The words of a plane that a product with a matrix takes at a time.
    const BLOCK: usize;
    /// Adds two rows times blocks of x, one for each column, to the two blocks of out.
    fn add_rows(out: &mut [Self::Word], rows: (&[u64], &[u64]), x: &[Self::Word]);
    /// The same for the digits of the rows from 64 on, modulo 2^128.
    fn add_high(out: &mut [Self::Word], rows: (&[u64], &[u64]), x: &[Self::Word]);
    /// The digits of a lane from 64 on.
    fn high(x: &[Self::Word], lane: usize) -> u64;
    /// Adds to them.
    fn put_high(x: &mut [Self::Word], lane: usize, value: u64);
    /// Puts a value into count lanes.
    fn fill(out: &mut [Self::Word], count: usize, value: u64);
    /// Adds len lanes of x from lane from on to those of out from lane to on.
    fn add_lanes(out: &mut [Self::Word], to: usize, x: &[Self::Word], from: usize, len: usize);
    /// Word i, over bits.
    fn word(x: &[Self::Word], i: usize) -> u64;
    /// Adds len bits of a string to lanes, over bits.
    fn add_bits(out: &mut [Self::Word], to: usize, x: &[u64], from: usize, len: usize);
    /// The value in a lane.
    fn get(x: &[Self::Word], lane: usize) -> u64;
    /// Adds a value to a lane.
    fn put(x: &mut [Self::Word], lane: usize, value: u64);
    /// Fills count lanes from a stream, uniform modulo 2^bits or q.
    fn draw(s: &mut Stream, out: &mut [Self::Word], count: usize, bits: usize);
    /// Appends count lanes modulo 2^bits.
    fn encode(out: &mut Vec<u8>, x: &[Self::Word], count: usize, bits: usize);
    /// From exactly these bytes.
    fn decode(b: &[u8], out: &mut [Self::Word], count: usize, bits: usize) -> Result<(), Abort>;
}

/// Bits, 64 lanes to a word. Lanes past the count are zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bit;
/// Values modulo 2^32, of which 17 bits count.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Small;
/// Values modulo 2^64.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wide;
/// Residues modulo q.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Q;

/// Values modulo 2^128, of which 104 bits count. Scalars are small and keep their sign.
/// Scalars have 64 bits, so it interpolates with huge::lagrange. Digits from 104 on are not defined.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Huge;

/// 2^bits - 1.
pub fn mask(bits: usize) -> u64 {
    u64::MAX >> (64 - bits)
}

/// 1 / a modulo 2^64, for an odd a.
pub fn odd_inverse(a: u64) -> u64 {
    let mut out = a;
    for _ in 0..5usize {
        out = out.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(out)));
    }
    out
}

/// The calls on digits from 64 on, in a ring that has none.
macro_rules! no_high {
    ($word:ty) => {
        fn add_high(_: &mut [$word], _: (&[u64], &[u64]), _: &[$word]) {}

        fn high(_: &[$word], _: usize) -> u64 {
            0
        }

        fn put_high(_: &mut [$word], _: usize, _: u64) {}
    };
}

/// The calls on strings of bits, in a ring of other values.
macro_rules! no_bits {
    ($word:ty) => {
        fn word(_: &[$word], _: usize) -> u64 {
            0
        }

        fn add_bits(_: &mut [$word], _: usize, _: &[u64], _: usize, _: usize) {}
    };
}

#[inline(always)]
fn bit_rows(out: &mut [u64], upper: &[u64], lower: &[u64], x: &[[u64; 8]]) {
    let (mut a, mut b) = ([0u64; 8], [0u64; 8]);
    let (upper, lower) = (&upper[..x.len()], &lower[..x.len()]);
    for c in 0..x.len() {
        let (first, second, block) = (upper[c].wrapping_neg(), lower[c].wrapping_neg(), &x[c]);
        for i in 0..8 {
            a[i] ^= block[i] & first;
            b[i] ^= block[i] & second;
        }
    }
    for i in 0..8 {
        out[i] ^= a[i];
        out[8 + i] ^= b[i];
    }
}

/// Fills out with the words of these bytes.
#[inline(always)]
pub(crate) fn words_of(out: &mut [u64], all: &[[u8; 8]]) {
    for i in 0..out.len() {
        out[i] = u64::from_le_bytes(all[i]);
    }
}

impl Base for Bit {
    type Word = u64;
    const RING: Ring = Ring::Bit;

    fn words(count: usize) -> usize {
        count.div_ceil(64)
    }

    fn add(a: u64, b: u64) -> u64 {
        a ^ b
    }

    fn neg(a: u64) -> u64 {
        a
    }

    fn mul(a: u64, b: u64) -> u64 {
        a & b
    }

    fn unit(a: u64) -> bool {
        a == 1
    }

    fn inverse(a: u64) -> u64 {
        a
    }

    fn of(a: u64) -> u64 {
        a & 1
    }

    fn add_scaled(out: &mut [u64], x: &[u64], a: u64) {
        for i in 0..if a & 1 == 1 { out.len() } else { 0 } {
            out[i] ^= x[i];
        }
    }

    fn add_product(out: &mut [u64], x: &[u64], y: &[u64]) {
        for i in 0..out.len() {
            out[i] ^= x[i] & y[i];
        }
    }

    const BLOCK: usize = 8;

    fn add_rows(out: &mut [u64], rows: (&[u64], &[u64]), x: &[u64]) {
        bit_rows(out, rows.0, rows.1, x.as_chunks::<8>().0);
    }

    no_high!(u64);

    fn fill(out: &mut [u64], count: usize, value: u64) {
        out.fill((value & 1).wrapping_neg());
        if !count.is_multiple_of(64) {
            out[count / 64] &= mask(count % 64);
        }
    }

    fn add_lanes(out: &mut [u64], to: usize, x: &[u64], from: usize, len: usize) {
        let mut done = 0;
        while done < len {
            let (a, b) = (from + done, to + done);
            let take = (64 - b % 64).min(len - done);
            let mut v = x[a / 64] >> (a % 64);
            if a % 64 + take > 64 {
                v |= x[a / 64 + 1] << (64 - a % 64);
            }
            out[b / 64] ^= (v & mask(take)) << (b % 64);
            done += take;
        }
    }

    fn word(x: &[u64], i: usize) -> u64 {
        x[i]
    }

    fn add_bits(out: &mut [u64], to: usize, x: &[u64], from: usize, len: usize) {
        Bit::add_lanes(out, to, x, from, len);
    }

    fn get(x: &[u64], lane: usize) -> u64 {
        (x[lane / 64] >> (lane % 64)) & 1
    }

    fn put(x: &mut [u64], lane: usize, value: u64) {
        x[lane / 64] ^= (value & 1) << (lane % 64);
    }

    fn draw(s: &mut Stream, out: &mut [u64], count: usize, _: usize) {
        let mut bytes = vec![0u8; 8 * out.len()];
        s.squeeze(&mut bytes[..count.div_ceil(8)]);
        words_of(out, bytes.as_chunks::<8>().0);
        if !count.is_multiple_of(64) {
            out[count / 64] &= mask(count % 64);
        }
        bytes.zeroize();
    }

    fn encode(out: &mut Vec<u8>, x: &[u64], count: usize, _: usize) {
        wire::put_bits(out, x, count);
        if !count.is_multiple_of(8) {
            let last = out.len() - 1;
            out[last] &= mask(count % 8) as u8;
        }
    }

    fn decode(b: &[u8], out: &mut [u64], count: usize, _: usize) -> Result<(), Abort> {
        let mut words = wire::take_bits(b, count)?;
        out.copy_from_slice(&words);
        words.zeroize();
        Ok(())
    }
}

macro_rules! power {
    ($name:ident, $word:ty, $ring:expr, $block:expr, $rows:ident) => {
        #[inline(always)]
        fn $rows(out: &mut [$word], upper: &[u64], lower: &[u64], x: &[[$word; $block]]) {
            let (mut a, mut b) = ([0 as $word; $block], [0 as $word; $block]);
            let (upper, lower) = (&upper[..x.len()], &lower[..x.len()]);
            for c in 0..x.len() {
                let (first, second, block) = (upper[c] as $word, lower[c] as $word, &x[c]);
                for i in 0..$block {
                    a[i] = a[i].wrapping_add(block[i].wrapping_mul(first));
                    b[i] = b[i].wrapping_add(block[i].wrapping_mul(second));
                }
            }
            for i in 0..$block {
                out[i] = out[i].wrapping_add(a[i]);
                out[$block + i] = out[$block + i].wrapping_add(b[i]);
            }
        }

        impl Base for $name {
            type Word = $word;
            const RING: Ring = $ring;

            fn words(count: usize) -> usize {
                count
            }

            fn add(a: u64, b: u64) -> u64 {
                a.wrapping_add(b)
            }

            fn neg(a: u64) -> u64 {
                a.wrapping_neg()
            }

            fn mul(a: u64, b: u64) -> u64 {
                a.wrapping_mul(b)
            }

            fn unit(a: u64) -> bool {
                a & 1 == 1
            }

            fn inverse(a: u64) -> u64 {
                odd_inverse(a)
            }

            fn of(a: u64) -> u64 {
                a
            }

            fn add_scaled(out: &mut [$word], x: &[$word], a: u64) {
                let x = &x[..out.len()];
                for i in 0..out.len() {
                    out[i] = out[i].wrapping_add(x[i].wrapping_mul(a as $word));
                }
            }

            fn add_product(out: &mut [$word], x: &[$word], y: &[$word]) {
                let (x, y) = (&x[..out.len()], &y[..out.len()]);
                for i in 0..out.len() {
                    out[i] = out[i].wrapping_add(x[i].wrapping_mul(y[i]));
                }
            }

            const BLOCK: usize = $block;

            fn add_rows(out: &mut [$word], rows: (&[u64], &[u64]), x: &[$word]) {
                $rows(out, rows.0, rows.1, x.as_chunks::<$block>().0);
            }

            no_high!($word);
            no_bits!($word);

            fn fill(out: &mut [$word], count: usize, value: u64) {
                out[..count].fill(value as $word);
            }

            fn add_lanes(out: &mut [$word], to: usize, x: &[$word], from: usize, len: usize) {
                let (out, x) = (&mut out[to..to + len], &x[from..from + len]);
                for i in 0..len {
                    out[i] = out[i].wrapping_add(x[i]);
                }
            }

            fn get(x: &[$word], lane: usize) -> u64 {
                x[lane] as u64
            }

            fn put(x: &mut [$word], lane: usize, value: u64) {
                x[lane] = x[lane].wrapping_add(value as $word);
            }

            fn draw(s: &mut Stream, out: &mut [$word], count: usize, bits: usize) {
                let each = bits.div_ceil(8);
                let mut bytes = vec![0u8; each * count + 8];
                s.squeeze(&mut bytes[..each * count]);
                for i in 0..count {
                    let mut word = [0u8; 8];
                    word.copy_from_slice(&bytes[each * i..each * i + 8]);
                    out[i] = (u64::from_le_bytes(word) & mask(bits)) as $word;
                }
                bytes.zeroize();
            }

            fn encode(out: &mut Vec<u8>, x: &[$word], count: usize, bits: usize) {
                let (mut held, mut have) = (0u128, 0);
                out.reserve(wire::bytes(count, bits));
                for i in 0..count {
                    held |= ((x[i] as u64 & mask(bits)) as u128) << have;
                    have += bits;
                    while have >= 8 {
                        out.push(held as u8);
                        (held, have) = (held >> 8, have - 8);
                    }
                }
                if have > 0 {
                    out.push(held as u8);
                }
            }

            fn decode(b: &[u8], out: &mut [$word], count: usize, bits: usize) -> Result<(), Abort> {
                if b.len() != wire::bytes(count, bits) {
                    return Err(Abort::Malformed);
                }
                let (mut held, mut have, mut at) = (0u128, 0, 0);
                for i in 0..count {
                    while have < bits {
                        held |= (b[at] as u128) << have;
                        (have, at) = (have + 8, at + 1);
                    }
                    out[i] = (held as u64 & mask(bits)) as $word;
                    (held, have) = (held >> bits, have - bits);
                }
                if held == 0 { Ok(()) } else { Err(Abort::Malformed) }
            }
        }
    };
}

power!(Small, u32, Ring::Small, 32, small_rows);
power!(Wide, u64, Ring::Wide, 8, wide_rows);

fn signed(a: u64) -> u128 {
    a as i64 as u128
}

impl Base for Huge {
    type Word = u128;
    const RING: Ring = Ring::Huge;

    fn words(count: usize) -> usize {
        count
    }

    fn add(a: u64, b: u64) -> u64 {
        a.wrapping_add(b)
    }

    fn neg(a: u64) -> u64 {
        a.wrapping_neg()
    }

    fn mul(a: u64, b: u64) -> u64 {
        a.wrapping_mul(b)
    }

    fn unit(a: u64) -> bool {
        a & 1 == 1
    }

    fn inverse(a: u64) -> u64 {
        odd_inverse(a)
    }

    fn of(a: u64) -> u64 {
        a
    }

    fn add_scaled(out: &mut [u128], x: &[u128], a: u64) {
        for i in 0..out.len() {
            out[i] = out[i].wrapping_add(x[i].wrapping_mul(signed(a)));
        }
    }

    fn add_product(out: &mut [u128], x: &[u128], y: &[u128]) {
        for i in 0..out.len() {
            out[i] = out[i].wrapping_add(x[i].wrapping_mul(y[i]));
        }
    }

    const BLOCK: usize = 4;

    fn add_rows(out: &mut [u128], rows: (&[u64], &[u64]), x: &[u128]) {
        for c in 0..x.len() / 4 {
            let (first, second) = (signed(rows.0[c]), signed(rows.1[c]));
            for i in 0..4 {
                out[i] = out[i].wrapping_add(x[4 * c + i].wrapping_mul(first));
                out[4 + i] = out[4 + i].wrapping_add(x[4 * c + i].wrapping_mul(second));
            }
        }
    }

    fn add_high(out: &mut [u128], rows: (&[u64], &[u64]), x: &[u128]) {
        let mut sums = [0u64; 8];
        for c in 0..x.len() / 4 {
            for i in 0..4 {
                sums[i] = sums[i].wrapping_add((x[4 * c + i] as u64).wrapping_mul(rows.0[c]));
                sums[4 + i] = sums[4 + i].wrapping_add((x[4 * c + i] as u64).wrapping_mul(rows.1[c]));
            }
        }
        for i in 0..8 {
            out[i] = out[i].wrapping_add((sums[i] as u128) << 64);
        }
    }

    fn high(x: &[u128], lane: usize) -> u64 {
        (x[lane] >> 64) as u64
    }

    fn put_high(x: &mut [u128], lane: usize, value: u64) {
        x[lane] = x[lane].wrapping_add((value as u128) << 64);
    }

    no_bits!(u128);

    fn fill(out: &mut [u128], count: usize, value: u64) {
        out[..count].fill(signed(value));
    }

    fn add_lanes(out: &mut [u128], to: usize, x: &[u128], from: usize, len: usize) {
        for i in 0..len {
            out[to + i] = out[to + i].wrapping_add(x[from + i]);
        }
    }

    fn get(x: &[u128], lane: usize) -> u64 {
        x[lane] as u64
    }

    fn put(x: &mut [u128], lane: usize, value: u64) {
        x[lane] = x[lane].wrapping_add(value as u128);
    }

    fn draw(s: &mut Stream, out: &mut [u128], count: usize, _: usize) {
        let mut bytes = vec![0u8; 13 * count];
        s.squeeze(&mut bytes);
        let _ = Huge::decode(&bytes, out, count, 104);
        bytes.zeroize();
    }

    fn encode(out: &mut Vec<u8>, x: &[u128], count: usize, _: usize) {
        out.reserve(13 * count);
        for i in 0..count {
            out.extend_from_slice(&x[i].to_le_bytes()[..13]);
        }
    }

    fn decode(b: &[u8], out: &mut [u128], count: usize, _: usize) -> Result<(), Abort> {
        if b.len() != 13 * count {
            return Err(Abort::Malformed);
        }
        for i in 0..count {
            let mut word = [0u8; 16];
            word[..13].copy_from_slice(&b[13 * i..13 * (i + 1)]);
            out[i] = u128::from_le_bytes(word);
        }
        Ok(())
    }
}

/// Rows have under 2^17 entries, so sums of products under 2^46 fit a word.
#[inline(always)]
fn residue_rows(out: &mut [u32], upper: &[u64], lower: &[u64], x: &[[u32; 16]]) {
    let (mut a, mut b) = ([0u64; 16], [0u64; 16]);
    let (upper, lower) = (&upper[..x.len()], &lower[..x.len()]);
    for c in 0..x.len() {
        let (first, second, block) = (upper[c] as u32 as u64, lower[c] as u32 as u64, &x[c]);
        for i in 0..16 {
            a[i] = a[i].wrapping_add((block[i] as u64).wrapping_mul(first));
            b[i] = b[i].wrapping_add((block[i] as u64).wrapping_mul(second));
        }
    }
    for i in 0..16 {
        out[i] = ring::add(out[i], fq::reduce_word(a[i]));
        out[16 + i] = ring::add(out[16 + i], fq::reduce_word(b[i]));
    }
}

impl Base for Q {
    type Word = u32;
    const RING: Ring = Ring::Q;

    fn words(count: usize) -> usize {
        count
    }

    fn add(a: u64, b: u64) -> u64 {
        ring::add(a as u32, b as u32) as u64
    }

    fn neg(a: u64) -> u64 {
        ring::sub(0, a as u32) as u64
    }

    fn mul(a: u64, b: u64) -> u64 {
        ring::mul(a as u32, b as u32) as u64
    }

    fn unit(a: u64) -> bool {
        a != 0
    }

    fn inverse(a: u64) -> u64 {
        fq::inverse(a as u32) as u64
    }

    fn of(a: u64) -> u64 {
        a
    }

    fn add_scaled(out: &mut [u32], x: &[u32], a: u64) {
        for i in 0..out.len() {
            out[i] = ring::add(out[i], ring::mul(x[i], a as u32));
        }
    }

    fn add_product(out: &mut [u32], x: &[u32], y: &[u32]) {
        for i in 0..out.len() {
            out[i] = ring::add(out[i], ring::mul(x[i], y[i]));
        }
    }

    const BLOCK: usize = 16;

    fn add_rows(out: &mut [u32], rows: (&[u64], &[u64]), x: &[u32]) {
        residue_rows(out, rows.0, rows.1, x.as_chunks::<16>().0);
    }

    no_high!(u32);
    no_bits!(u32);

    fn fill(out: &mut [u32], count: usize, value: u64) {
        out[..count].fill(value as u32);
    }

    fn add_lanes(out: &mut [u32], to: usize, x: &[u32], from: usize, len: usize) {
        for i in 0..len {
            out[to + i] = ring::add(out[to + i], x[from + i]);
        }
    }

    fn get(x: &[u32], lane: usize) -> u64 {
        x[lane] as u64
    }

    fn put(x: &mut [u32], lane: usize, value: u64) {
        x[lane] = ring::add(x[lane], value as u32);
    }

    fn draw(s: &mut Stream, out: &mut [u32], count: usize, _: usize) {
        hash::residues(s, &mut out[..count]);
    }

    fn encode(out: &mut Vec<u8>, x: &[u32], count: usize, _: usize) {
        wire::put_values(out, &x[..count], 23);
    }

    fn decode(b: &[u8], out: &mut [u32], count: usize, _: usize) -> Result<(), Abort> {
        Small::decode(b, out, count, 23)?;
        let mut over = 0;
        for i in 0..count {
            over |= (mldsa::Q - 1).wrapping_sub(out[i]) >> 31;
        }
        if ct::open(over) == 0 { Ok(()) } else { Err(Abort::Malformed) }
    }
}

/// Planes of count lanes each, wiped on drop.
#[derive(Clone)]
#[cfg_attr(any(test, feature = "lab"), derive(Debug, PartialEq))]
pub struct Planes<B: Base> {
    /// The planes.
    pub planes: usize,
    /// The lanes of each.
    pub count: usize,
    /// Their words, plane after plane.
    pub data: Vec<B::Word>,
}

impl<B: Base> Drop for Planes<B> {
    fn drop(&mut self) {
        self.data.zeroize();
    }
}

impl<B: Base> Planes<B> {
    /// Zeros.
    pub fn new(planes: usize, count: usize) -> Planes<B> {
        Planes { planes, count, data: vec![B::Word::default(); planes * B::words(count)] }
    }

    /// Words of a plane.
    pub fn words(&self) -> usize {
        B::words(self.count)
    }

    /// Plane c.
    pub fn plane(&self, c: usize) -> &[B::Word] {
        let w = self.words();
        &self.data[c * w..(c + 1) * w]
    }

    /// The same, to change it.
    pub fn plane_mut(&mut self, c: usize) -> &mut [B::Word] {
        let w = self.words();
        &mut self.data[c * w..(c + 1) * w]
    }

    /// Adds a x, for planes of one form.
    pub fn add_scaled(&mut self, x: &Planes<B>, a: u64) {
        B::add_scaled(&mut self.data, &x.data, a);
    }

    /// Adds all lanes of x, plane by plane, to those from lane to on.
    pub fn add_at(&mut self, to: usize, x: &Planes<B>) {
        for c in 0..self.planes {
            B::add_lanes(self.plane_mut(c), to, x.plane(c), 0, x.count);
        }
    }

    /// The planes from..from + len.
    pub fn rows(&self, from: usize, len: usize) -> Planes<B> {
        let w = self.words();
        Planes { planes: len, count: self.count, data: self.data[from * w..(from + len) * w].to_vec() }
    }

    /// The lanes from..from + len of all planes.
    pub fn part(&self, from: usize, len: usize) -> Planes<B> {
        let mut out = Planes::new(self.planes, len);
        for c in 0..self.planes {
            B::add_lanes(out.plane_mut(c), 0, self.plane(c), from, len);
        }
        out
    }

    /// Appends all planes modulo 2^bits.
    pub fn encode(&self, out: &mut Vec<u8>, bits: usize) {
        for c in 0..self.planes {
            B::encode(out, self.plane(c), self.count, bits);
        }
    }

    /// From exactly these bytes. It frees no copy of the values, and a caller with stored points wipes its stack.
    pub fn decode(b: &[u8], planes: usize, count: usize, bits: usize) -> Result<Planes<B>, Abort> {
        let (mut out, each) = (Planes::new(planes, count), wire::bytes(count, bits));
        if b.len() != planes * each {
            return Err(Abort::Malformed);
        }
        let mut read = Ok(());
        for c in 0..planes {
            if read.is_ok() {
                read = B::decode(&b[c * each..(c + 1) * each], out.plane_mut(c), count, bits);
            }
        }
        read?;
        Ok(out)
    }
}

/// A public matrix, row after row.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Matrix {
    /// The rows.
    pub rows: usize,
    /// The columns.
    pub cols: usize,
    /// The entries.
    pub at: Vec<u64>,
    /// Modulo 2^128, what the digits from 64 on add to entries that keep their sign, or nothing.
    pub(crate) high: Vec<u64>,
}

impl Matrix {
    /// Zeros.
    pub fn new(rows: usize, cols: usize) -> Matrix {
        Matrix { rows, cols, at: vec![0; rows * cols], high: Vec::new() }
    }

    /// Row r.
    pub fn row(&self, r: usize) -> &[u64] {
        &self.at[r * self.cols..(r + 1) * self.cols]
    }

    /// Drops all rows but the first ones.
    pub fn keep(&mut self, rows: usize) {
        self.rows = rows;
        self.at.truncate(rows * self.cols);
        self.high.truncate(rows * self.cols);
    }

    /// Adds the product with the planes of x, one for each column, to the planes of out, one for each row.
    pub fn apply<B: Base>(&self, x: &Planes<B>, out: &mut Planes<B>) {
        assert!(x.planes == self.cols && out.planes == self.rows && x.count == out.count);
        let (w, size) = (x.words(), B::BLOCK);
        let mut block = vec![B::Word::default(); self.cols * size];
        let mut pair = vec![B::Word::default(); 2 * size];
        for b in 0..if self.cols == 0 { 0 } else { w.div_ceil(size) } {
            let (first, len) = (size * b, size.min(w - size * b));
            cut(&mut block, size, &x.data[first..], w, len);
            for h in 0..self.rows.div_ceil(2) {
                let (r, next) = (2 * h, (2 * h + 1).min(self.rows - 1));
                pair[..len].copy_from_slice(&out.data[r * w + first..][..len]);
                pair[size..size + len].copy_from_slice(&out.data[next * w + first..][..len]);
                B::add_rows(&mut pair, (self.row(r), self.row(next)), &block);
                if !self.high.is_empty() {
                    let (c, high) = (self.cols, &self.high);
                    B::add_high(
                        &mut pair,
                        (&high[r * c..(r + 1) * c], &high[next * c..(next + 1) * c]),
                        &block,
                    );
                }
                out.data[r * w + first..][..len].copy_from_slice(&pair[..len]);
                out.data[next * w + first..][..len].copy_from_slice(&pair[size..size + len]);
            }
        }
        block.zeroize();
        pair.zeroize();
    }

    /// The product with x.
    pub fn times<B: Base>(&self, x: &Planes<B>) -> Planes<B> {
        let mut out = Planes::new(self.rows, x.count);
        self.apply(x, &mut out);
        out
    }

    /// The inverse of a square matrix, if it has one.
    pub fn inverse<B: Base>(&self) -> Option<Matrix> {
        let (n, mut a, mut out) = (self.rows, self.clone(), Matrix::new(self.rows, self.rows));
        for i in 0..n {
            out.at[i * n + i] = 1;
        }
        let mut good = true;
        for c in 0..n {
            if good {
                good = eliminate::<B>(&mut a.at, &mut out.at, n, c);
            }
        }
        if good { Some(out) } else { None }
    }
}

/// Copies the first len words of each run of w words to the start of a block of this size.
#[inline(always)]
fn cut<W: Copy>(blocks: &mut [W], size: usize, x: &[W], w: usize, len: usize) {
    for c in 0..blocks.len() / size {
        blocks[c * size..c * size + len].copy_from_slice(&x[c * w..][..len]);
    }
}

/// Clears column c of a but for a 1 in row c, with the same steps on out. False if the column holds no unit from row c on.
fn eliminate<B: Base>(a: &mut [u64], out: &mut [u64], n: usize, c: usize) -> bool {
    let mut pivot = c;
    while pivot < n && !B::unit(a[pivot * n + c]) {
        pivot += 1;
    }
    if pivot == n {
        return false;
    }
    let by = B::inverse(a[pivot * n + c]);
    bring::<B>(a, n, (c, pivot), by);
    bring::<B>(out, n, (c, pivot), by);
    for r in 0..n {
        let factor = B::neg(a[r * n + c]);
        if r != c && factor != 0 {
            add_row::<B>(a, n, (r, c), factor);
            add_row::<B>(out, n, (r, c), factor);
        }
    }
    true
}

/// Swaps two rows, and scales the one that comes to row c.
fn bring<B: Base>(a: &mut [u64], n: usize, (c, pivot): (usize, usize), by: u64) {
    for k in 0..n {
        let x = a[pivot * n + k];
        a[pivot * n + k] = a[c * n + k];
        a[c * n + k] = B::mul(x, by);
    }
}

/// Adds a multiple of row c to row r.
fn add_row<B: Base>(a: &mut [u64], n: usize, (r, c): (usize, usize), by: u64) {
    for k in 0..n {
        a[r * n + k] = B::add(a[r * n + k], B::mul(by, a[c * n + k]));
    }
}

/// The points of a vector of wires at one party, in any ring.
#[derive(Clone)]
#[cfg_attr(any(test, feature = "lab"), derive(Debug, PartialEq))]
pub enum Data {
    /// No points.
    None,
    /// Over bits.
    Bit(Planes<Bit>),
    /// Modulo 2^17.
    Small(Planes<Small>),
    /// Modulo 2^64.
    Wide(Planes<Wide>),
    /// Modulo q.
    Q(Planes<Q>),
    /// Modulo 2^104.
    Huge(Planes<Huge>),
}

impl Data {
    /// Clears the digits of each word above those of its ring.
    pub(crate) fn cut(&mut self) {
        match self {
            Data::Small(x) => cut_small(&mut x.data),
            Data::Huge(x) => cut_huge(&mut x.data),
            _ => {}
        }
    }
}

fn cut_small(x: &mut [u32]) {
    for i in 0..x.len() {
        x[i] &= 0x1ffff;
    }
}

fn cut_huge(x: &mut [u128]) {
    for i in 0..x.len() {
        x[i] &= u128::MAX >> 24;
    }
}

/// The way between Data and planes of one ring.
pub trait Held: Base {
    /// The planes, if they lie in this ring.
    fn view(x: &Data) -> Option<&Planes<Self>>;
    /// As Data.
    fn hold(x: Planes<Self>) -> Data;
}

macro_rules! held {
    ($name:ident) => {
        impl Held for $name {
            fn view(x: &Data) -> Option<&Planes<$name>> {
                if let Data::$name(x) = x { Some(x) } else { None }
            }

            fn hold(x: Planes<$name>) -> Data {
                Data::$name(x)
            }
        }
    };
}

held!(Bit);
held!(Small);
held!(Wide);
held!(Q);
held!(Huge);

/// Runs an expression with a name for the type of a ring in which places compute.
macro_rules! on_ring {
    ($ring:expr, $b:ident, $body:expr) => {
        match $ring {
            $crate::base::Ring::Bit => {
                type $b = $crate::base::Bit;
                $body
            }
            $crate::base::Ring::Small => {
                type $b = $crate::base::Small;
                $body
            }
            $crate::base::Ring::Wide | $crate::base::Ring::Huge => {
                type $b = $crate::base::Wide;
                $body
            }
            $crate::base::Ring::Q => {
                type $b = $crate::base::Q;
                $body
            }
        }
    };
}

/// The same for any ring.
macro_rules! on_any {
    ($ring:expr, $b:ident, $body:expr) => {
        if $ring == $crate::base::Ring::Huge {
            type $b = $crate::base::Huge;
            $body
        } else {
            $crate::base::on_ring!($ring, $b, $body)
        }
    };
}

pub(crate) use on_any;
pub(crate) use on_ring;

/// The planes of Data whose ring the plan has fixed.
pub(crate) fn seen<B: Held>(x: &Data) -> &Planes<B> {
    B::view(x).expect("points of this ring")
}
