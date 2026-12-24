//! Vectors of bounded integers as bytes: low bit first, each vector filled up to a byte with zero bits.
use crate::Abort;
use crate::hash::width;
use core::hint::black_box;
use zeroize::Zeroizing;

/// The bytes of count values below a modulus.
pub const fn length(count: usize, modulus: u64) -> usize {
    (count * width(modulus) as usize + 7) / 8
}

/// Appends the low bytes of a word.
fn put(out: &mut Vec<u8>, word: u64, count: u32) {
    out.extend_from_slice(&word.to_le_bytes()[..count as usize]);
}

/// Appends values below a modulus of at most 62 bits. It branches on no value.
pub fn write(out: &mut Vec<u8>, values: &[u64], modulus: u64) {
    let (bits, mut pending, mut held) = (width(modulus), 0u128, 0u32);
    for i in 0..values.len() {
        pending |= (values[i] as u128) << held;
        held += bits;
        if held >= 64 {
            put(out, pending as u64, 8);
            pending >>= 64;
            held -= 64;
        }
    }
    put(out, pending as u64, (held + 7) / 8);
}

/// The eight bytes from this place on as a number, with zero bytes past the end.
fn word(bytes: &[u8], at: usize) -> u64 {
    let mut eight = [0; 8];
    if at < bytes.len() {
        let end = if bytes.len() - at < 8 { bytes.len() } else { at + 8 };
        eight[..end - at].copy_from_slice(&bytes[at..end]);
    }
    u64::from_le_bytes(eight)
}

/// Reads count values, and refuses another length, a value that is not below the modulus, or a filling bit that is
/// set. One test follows all values.
pub fn read(bytes: &[u8], count: usize, modulus: u64) -> Result<Zeroizing<Vec<u64>>, Abort> {
    if bytes.len() != length(count, modulus) {
        return Err(Abort::Malformed);
    }
    let (bits, mut values) = (width(modulus), Zeroizing::new(vec![0u64; count]));
    let (mut pending, mut held, mut at, mut over) = (0u128, 0u32, 0, 0u64);
    for i in 0..count {
        if held < bits {
            pending |= (word(bytes, at) as u128) << held;
            held += 64;
            at += 8;
        }
        values[i] = pending as u64 & (u64::MAX >> (64 - bits));
        pending >>= bits;
        held -= bits;
        // The difference is negative exactly if the value is too large.
        over |= (modulus - 1).wrapping_sub(values[i]);
    }
    if black_box(over) >> 63 == 0 && pending == 0 { Ok(values) } else { Err(Abort::Malformed) }
}

/// The encoded parts of a hash input: each part is encode_string of NIST SP 800-185, its length in bits by
/// left_encode and then its bytes. Inputs may hold secrets, so they are wiped on drop.
pub struct Parts(Zeroizing<Vec<u8>>);

impl Parts {
    /// No part. An input with a secret fits the first allocation or ends in its one secret: no copy is left.
    pub fn new() -> Self {
        Parts(Zeroizing::new(Vec::with_capacity(512)))
    }

    /// Appends one part.
    pub fn part(&mut self, bytes: &[u8]) {
        let bits = 8 * bytes.len() as u64;
        let mut length = 1u32;
        while length < 8 && bits >> (8 * length) != 0 {
            length += 1;
        }
        self.0.push(length as u8);
        for i in 0..length {
            self.0.push((bits >> (8 * (length - 1 - i))) as u8);
        }
        self.0.extend_from_slice(bytes);
    }

    /// The same, for a chain of calls.
    pub fn with(mut self, bytes: &[u8]) -> Self {
        self.part(bytes);
        self
    }

    /// Appends a number below 2^16 as a part of two bytes, low byte first.
    pub fn number(&mut self, x: usize) {
        self.part(&(x as u16).to_le_bytes());
    }

    /// The encoded parts.
    pub fn bytes(&self) -> &[u8] {
        &self.0
    }
}

impl Default for Parts {
    fn default() -> Self {
        Self::new()
    }
}

/// Piece i of bytes that are cut into pieces of one size. The caller has tested the length.
pub fn piece(bytes: &[u8], size: usize, i: usize) -> &[u8] {
    &bytes[size * i..size * (i + 1)]
}
