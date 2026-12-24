//! Messages (scheme, section 4).

use crate::padding::pad;
use crate::padding::padded;

/// The longest message, in bytes.
pub(crate) const MAX_M_PRIME: usize = 207;

/// A message: the string M' that FIPS 204 hashes after tr, of at most 207 bytes.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
#[repr(C)]
pub struct Message {
    len: usize,
    /// The 27 words that the circuits read.
    words: [u64; 27],
    /// M', filled with zeros.
    mprime: [u8; MAX_M_PRIME + 1],
}

/// The function that gave the 64-byte digest of a pre-hashed message.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PreHash {
    /// SHA-512.
    Sha512,
    /// SHA3-512.
    Sha3_512,
    /// SHAKE256.
    Shake256,
}

/// The context has more than 255 bytes, or the message passes its limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TooLong;

impl AsRef<Self> for Message {
    fn as_ref(&self) -> &Self {
        self
    }
}

/// Reads the first n words of M'.
#[inline(always)]
fn read_words(words: &mut [u64; 27], mprime: &[u8; MAX_M_PRIME + 1], n: usize) {
    for i in 0..n {
        let mut eight = [0; 8];
        eight.copy_from_slice(&mprime[8 * i..8 * i + 8]);
        words[i] = u64::from_le_bytes(eight)
    }
}

impl Message {
    /// The pure form: 0, the context's length, the context and the body (FIPS 204, Algorithm 2).
    #[inline]
    pub fn new(ctx: &[u8], msg: &[u8]) -> Result<Self, TooLong> {
        Self::made(0, ctx, msg)
    }
    /// The pre-hashed form: 1, the context's length, the context, the function's identifier and the digest
    /// (FIPS 204, Algorithm 4). The caller computes the digest of the body.
    pub fn prehashed(ctx: &[u8], function: PreHash, digest: &[u8; 64]) -> Result<Self, TooLong> {
        let mut rest = [0; 11 + 64];
        rest[..10].copy_from_slice(&[0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02]);
        rest[10] = match function {
            PreHash::Sha512 => 3,
            PreHash::Sha3_512 => 10,
            PreHash::Shake256 => 12,
        };
        rest[11..].copy_from_slice(digest);
        Self::made(1, ctx, &rest)
    }
    #[inline]
    fn made(form: u8, ctx: &[u8], rest: &[u8]) -> Result<Self, TooLong> {
        let count = u8::try_from(ctx.len()).map_err(|_| TooLong)?;
        if rest.len() > MAX_M_PRIME || 2 + ctx.len() + rest.len() > MAX_M_PRIME {
            return Err(TooLong);
        }
        let mut m = Self { len: 2 + ctx.len() + rest.len(), words: [0; 27], mprime: [0; MAX_M_PRIME + 1] };
        m.mprime[..2].copy_from_slice(&[form, count]);
        m.mprime[2..2 + ctx.len()].copy_from_slice(ctx);
        m.mprime[2 + ctx.len()..m.len].copy_from_slice(rest);
        read_words(&mut m.words, &m.mprime, m.len.div_ceil(8));
        pad(&mut m.words, m.len);
        Ok(m)
    }
    /// The message of this length with these words, which come from a message.
    pub(crate) fn again(len: usize, body: &[u64]) -> Self {
        let mut mprime = [0; MAX_M_PRIME + 1];
        for i in 0..body.len().min(mprime.len() / 8) {
            mprime[8 * i..8 * i + 8].copy_from_slice(&body[i].to_le_bytes())
        }
        Self { len, words: padded(len, body), mprime }
    }
    pub(crate) fn mprime(&self) -> &[u8] {
        &self.mprime[..self.len]
    }
    pub(crate) fn words(&self) -> &[u64; 27] {
        &self.words
    }
}
