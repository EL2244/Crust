//! A reference verifier of two-layer Moraine, an aggregate of ML-DSA-65 signatures. Each module follows one section of
//! the specifications in specs/ (moraine-two-layer.md, aggregate-proof-system.md, aggregate-inner-proof.md), and each
//! function one step, under the name that the specifications give it.
#![forbid(unsafe_code)]

pub mod aggregate;
pub mod circuit;
pub mod code;
pub mod constants;
pub mod field;
pub mod inner;
pub mod inner_hash;
pub mod meaning;
pub mod message;
pub mod oracle;
pub mod outer;
pub mod outer_hash;
#[cfg(test)]
mod plant;
pub mod register;
pub mod tables;

/// Why a call refused. The names are those of the specifications.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// Register: a list with no key.
    Empty,
    /// Register: more than 16,128 keys.
    TooMany,
    /// Register: key j repeats key i (the least such j, then the least such i).
    Duplicate(usize, usize),
    /// Register: a zero weight, or a total of 2^64 or more.
    Weights,
    /// Register: keys i and j have one address.
    SameAddress(usize, usize),
    /// Register: key i's matrix is short, or its ExpandA passes the bound of the crate mldsa on draws.
    Short(usize),
    /// Rebuild: the list does not give this header.
    OtherHeader,
    /// Open: bytes of a wrong form.
    Malformed,
    /// Open: another version.
    UnknownVersion,
    /// Open: the bytes do not hash to the identifier.
    WrongId,
    /// The caller's arguments: a malformed message, pair list or need, no pair list or more than four, a listed index
    /// outside the list, no tables for the system or class, or a statement of another form.
    Unsupported,
    /// The bytes have a wrong length.
    Length,
    /// A bitmap names no key, too many, or keys that a shard lacks.
    Bitmap,
    /// The entries do not cover the pair lists as they must.
    Cover,
    /// Verify: the signers' weight misses the need.
    BelowNeed,
    /// A test of a proof failed; the text names the test.
    Proof(&'static str),
}

/// Proof words read from the front; a read past the end refuses.
pub struct Reader<'a> {
    words: &'a [u64],
    at: usize,
}

impl<'a> Reader<'a> {
    /// A reader at the first word.
    pub fn new(words: &'a [u64]) -> Self {
        Reader { words, at: 0 }
    }
    /// The next n words.
    pub fn take(&mut self, n: usize) -> Result<&'a [u64], Refusal> {
        if n > self.words.len() - self.at {
            return Err(Refusal::Proof("a read past the end"));
        }
        self.at += n;
        Ok(&self.words[self.at - n..self.at])
    }
    /// Whether every word has been read.
    pub fn done(&self) -> bool {
        self.at == self.words.len()
    }
}

/// Bytes as little-endian words; the length must be a multiple of 8.
pub fn words_of(bytes: &[u8]) -> Vec<u64> {
    let mut w = Vec::with_capacity(bytes.len() / 8);
    for c in bytes.as_chunks::<8>().0 {
        w.push(u64::from_le_bytes(*c));
    }
    w
}
