//! How vectors of numbers are written as bytes: each value takes a fixed number of bits, low bits first, with no gap.
//! A call that appends makes room for the values of its form, and wipes the old block of a list that must move.
use core::hint::black_box;

use crate::field::{Fp, Fq, Scalar};

/// The form of a vector: count values of this many bits, each below the modulus unless that is 0. It is packed, since
/// unused bytes would take in what lay on the stack.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C, packed(4))]
pub struct Vector {
    /// The number of values.
    pub count: usize,
    /// The bits of each.
    pub bits: u32,
    /// The bound on each, or 0 for none.
    pub modulus: u64,
}

impl Vector {
    /// Values mod P.
    pub const fn values(count: usize) -> Self {
        Self { count, bits: Fp::BITS, modulus: Fp::MODULUS }
    }

    /// Values mod q.
    pub const fn values_q(count: usize) -> Self {
        Self { count, bits: Fq::BITS, modulus: Fq::MODULUS }
    }

    /// Values of a field.
    pub const fn of<F: Scalar>(count: usize) -> Self {
        Self { count, bits: F::BITS, modulus: F::MODULUS }
    }

    /// Integers of this many bits.
    pub const fn integers(count: usize, bits: u32) -> Self {
        Self { count, bits, modulus: 0 }
    }

    /// Bytes.
    pub const fn bytes(count: usize) -> Self {
        Self::integers(count, 8)
    }

    /// The length in bytes.
    #[allow(clippy::len_without_is_empty)]
    pub const fn len(&self) -> usize {
        (self.count * self.bits as usize).div_ceil(8)
    }

    /// Appends values of at most 64 bits.
    pub fn write_words(&self, out: &mut Vec<u8>, values: &[u64]) {
        let (mut writer, mut i) = (Writer::new(), 0);
        room!(out, self.len());
        while i < values.len() {
            writer.push(out, values[i], self.bits);
            i += 1;
        }
        writer.end(out, values.len(), self);
    }

    /// Appends values of a field, which may be secret.
    pub fn write_values<F: Scalar>(&self, out: &mut Vec<u8>, values: &[F]) {
        let (mut writer, mut i) = (Writer::new(), 0);
        room!(out, self.len());
        while i < values.len() {
            writer.push(out, values[i].value(), self.bits);
            i += 1;
        }
        writer.end(out, values.len(), self);
    }

    /// Appends values of at most 64 bits, for tests.
    #[cfg(any(test, feature = "testing"))]
    pub fn write(&self, out: &mut Vec<u8>, values: impl IntoIterator<Item = u64>) {
        self.write_pieces(out, values.into_iter().map(|value| (value, self.bits)));
    }

    #[cfg(any(test, feature = "testing"))]
    fn write_pieces(&self, out: &mut Vec<u8>, pieces: impl Iterator<Item = (u64, u32)>) {
        let (mut written, mut pending, mut held, mut over) = (0, 0u128, 0, 0);
        out.reserve(self.len());
        for (piece, bits) in pieces {
            (over, written) = (over | piece.unbounded_shr(bits), written + bits as usize);
            (pending, held) = (pending | (piece as u128) << held, held + bits);
            if held >= 64 {
                out.extend((pending as u64).to_le_bytes());
                (pending, held) = (pending >> 64, held - 64);
            }
        }
        out.extend(&pending.to_le_bytes()[..held.div_ceil(8) as usize]);
        assert!(black_box(over) == 0, "a value is wider than its vector allows");
        assert_eq!(
            written,
            self.count * self.bits as usize,
            "a vector took more or fewer values than its form names"
        );
    }

    /// The values of a vector, with zeros past the end. A value that starts a byte or more past it panics.
    pub fn read_words(self, bytes: &[u8]) -> Vec<u64> {
        let (mut reader, mut values, mut i) = (Reader::new(), Vec::with_capacity(self.count), 0);
        while i < self.count {
            values.push(reader.take(bytes, self.bits));
            i += 1;
        }
        values
    }

    /// The values, for tests.
    #[cfg(any(test, feature = "testing"))]
    pub fn read(self, bytes: &[u8]) -> impl Iterator<Item = u64> {
        let mut bits = Bits(bytes, 0);
        (0..self.count).map(move |_| bits.take(self.bits))
    }

    /// Whether bytes of this length have each value in range and zero bits after the last. No branch reads a value.
    fn holds(self, bytes: &[u8]) -> bool {
        let used = self.count * self.bits as usize % 8;
        let free = self.modulus == 0 || self.modulus as u128 == 1 << self.bits;
        let closed = used == 0 || (!bytes.is_empty() && opened!(bytes[bytes.len() - 1] >> used == 0));
        closed && (free || opened!(black_box(self.over(bytes)) >> 63 == 0))
    }

    /// A word whose top bit is set if a value is at or above the modulus.
    fn over(self, bytes: &[u8]) -> u64 {
        let (mut reader, top, mut over, mut i) = (Reader::new(), self.modulus - 1, 0, 0);
        while i < self.count {
            over |= top.wrapping_sub(reader.take(bytes, self.bits));
            i += 1;
        }
        over
    }
}

/// The bits that wait for a whole word, and whether a value was too wide.
struct Writer {
    pending: u128,
    held: u32,
    over: u128,
}

impl Writer {
    fn new() -> Self {
        Self { pending: 0, held: 0, over: 0 }
    }

    /// Adds a value of at most 64 bits, and appends each word that it fills.
    fn push(&mut self, out: &mut Vec<u8>, value: u64, bits: u32) {
        self.over |= value as u128 >> bits;
        self.pending |= (value as u128) << self.held;
        self.held += bits;
        if self.held >= 64 {
            put(out, self.pending as u64, 8);
            self.pending >>= 64;
            self.held -= 64;
        }
    }

    /// Appends the last bytes.
    fn end(self, out: &mut Vec<u8>, count: usize, vector: &Vector) {
        put(out, self.pending as u64, self.held.div_ceil(8));
        // Values may be secret, so one test follows them all.
        assert!(opened!(black_box(self.over) == 0), "a value is wider than its vector allows");
        let bits = vector.bits as usize;
        assert!(
            count * bits == vector.count * bits,
            "a vector took more or fewer values than its form names"
        );
    }
}

/// The bits read but not yet taken, and the next byte.
struct Reader {
    pending: u128,
    held: u32,
    at: usize,
    /// The bit at which the next value starts.
    start: usize,
}

impl Reader {
    fn new() -> Self {
        Self { pending: 0, held: 0, at: 0, start: 0 }
    }

    /// The next value of at most 64 bits. A value may run past the end, but must not start there.
    fn take(&mut self, bytes: &[u8], bits: u32) -> u64 {
        assert!(self.start / 8 <= bytes.len(), "a vector is read past the end of its bytes");
        self.start += bits as usize;
        if self.held < bits {
            self.pending |= (word(bytes, self.at) as u128) << self.held;
            self.held += 64;
            self.at += 8;
        }
        let value = (self.pending & ((1u128 << bits) - 1)) as u64;
        self.pending >>= bits;
        self.held -= bits;
        value
    }
}

/// Appends the low bytes of a word.
#[inline]
fn put(out: &mut Vec<u8>, word: u64, count: u32) {
    let mut k = 0;
    while k < count {
        out.push((word >> (8 * k)) as u8);
        k += 1;
    }
}

/// Eight bytes from this place on as a number, with zeros past the end.
#[inline]
fn word(bytes: &[u8], at: usize) -> u64 {
    let (mut word, mut k) = (0, 0);
    while k < 8 {
        if at + k < bytes.len() {
            word |= (bytes[at + k] as u64) << (8 * k);
        }
        k += 1;
    }
    word
}

/// Reads bits, with zeros past the end, for tests. A value that starts a byte or more past it panics.
#[cfg(any(test, feature = "testing"))]
pub struct Bits<'a>(pub &'a [u8], pub usize);

#[cfg(any(test, feature = "testing"))]
impl Bits<'_> {
    /// The next value of this many bits.
    #[inline]
    pub fn take(&mut self, bits: u32) -> u64 {
        let (rest, mut word) = (&self.0[self.1 / 8..], [0; 16]);
        let count = if rest.len() < 16 { rest.len() } else { 16 };
        word[..count].copy_from_slice(&rest[..count]);
        let value = (u128::from_le_bytes(word) >> (self.1 % 8)) as u64;
        self.1 += bits as usize;
        value & u64::MAX.unbounded_shr(64 - bits)
    }
}

/// The bytes of a vector of field elements.
pub fn write_values<F: Scalar>(values: &[F]) -> Vec<u8> {
    let mut out = Vec::new();
    Vector::of::<F>(values.len()).write_values(&mut out, values);
    out
}

/// All values of a vector of field elements. No two counts of values take the same number of bytes.
pub fn read_values<F: Scalar>(bytes: &[u8]) -> Vec<F> {
    let mut values = Vec::new();
    read_into(bytes, &mut values);
    values
}

/// Appends all values of a vector of field elements, which may be secret, to a list that the caller wipes.
pub fn read_into<F: Scalar>(bytes: &[u8], values: &mut Vec<F>) {
    let count = 8 * bytes.len() / F::BITS as usize;
    let (mut reader, mut i) = (Reader::new(), 0);
    room!(values, count);
    while i < count {
        values.push(F::reduce(reader.take(bytes, F::BITS)));
        i += 1;
    }
}

/// The length of vectors in a row.
pub fn len(vectors: &[Vector]) -> usize {
    let (mut len, mut i) = (0, 0);
    while i < vectors.len() {
        len += vectors[i].len();
        i += 1;
    }
    len
}

/// Whether bytes have the length and the ranges of these vectors in a row.
pub fn fits(vectors: &[Vector], bytes: &[u8]) -> bool {
    let (mut fits, mut at, mut i) = (bytes.len() == len(vectors), 0, 0);
    while fits && i < vectors.len() {
        let end = at + vectors[i].len();
        fits = vectors[i].holds(&bytes[at..end]);
        at = end;
        i += 1;
    }
    fits
}

impl Vector {
    /// Appends values of 65 to 128 bits, each as its low word and then its high bits.
    pub fn write_wide(&self, out: &mut Vec<u8>, values: &[u128]) {
        assert!(64 < self.bits && self.bits <= 128, "a wide value has 65 to 128 bits");
        let (mut writer, mut i) = (Writer::new(), 0);
        room!(out, self.len());
        while i < values.len() {
            writer.push(out, values[i] as u64, 64);
            writer.push(out, (values[i] >> 64) as u64, self.bits - 64);
            i += 1;
        }
        writer.end(out, values.len(), self);
    }

    /// The values of a vector of 65 to 128 bits a value.
    pub fn read_wide(self, bytes: &[u8]) -> Vec<u128> {
        assert!(64 < self.bits && self.bits <= 128, "a wide value has 65 to 128 bits");
        let (mut reader, mut values, mut i) = (Reader::new(), Vec::with_capacity(self.count), 0);
        while i < self.count {
            let low = reader.take(bytes, 64);
            let high = reader.take(bytes, self.bits - 64);
            values.push(low as u128 | (high as u128) << 64);
            i += 1;
        }
        values
    }
}

#[cfg(test)]
mod tests;
