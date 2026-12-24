//! The statement of the registered form, which the prover and the verifier build alike.
//! It also holds the statement's words in message 0, as moraine-flat.md, section 8, lists them.
//! It builds words(M') for the slot circuit's 27 message positions (moraine-two-layer.md, section 4).
use super::Header;
use super::header::Name;
use crate::Check;
use crate::Refused;
use crate::pins::RegisteredPin;
use crate::primes;
use crate::statement::put_words;
use crate::statement::words;
use crate::transcript::Digest;
use alloc::vec::Vec;

/// The count of words in words(M'), one for each message position of the slot circuit.
pub const PUBLIC_WORDS: usize = 27;
/// The longest M' that the registered form accepts, in bytes.
pub const MAX_MESSAGE_BYTES: usize = 207;
/// The longest M' that fits, after tr, in one block of SHAKE256.
const SHORT_MESSAGE_BYTES: usize = 71;

/// Returns words(M'): M' with SHAKE256's padding, in little-endian words, or None if M' is too long.
///
/// The last word is all ones if M' needs a second block of SHAKE256, and zero otherwise.
pub fn public_words(message: &[u8]) -> Option<[u64; PUBLIC_WORDS]> {
    // One byte past the longest message, so that the final pad bit of a long message fits at byte 207.
    let mut bytes = [0; MAX_MESSAGE_BYTES + 1];
    if message.len() > MAX_MESSAGE_BYTES {
        return None;
    }
    bytes[..message.len()].copy_from_slice(message);
    bytes[message.len()] ^= 0x1f;
    let long = message.len() > SHORT_MESSAGE_BYTES;
    let (last, flag) = if long { (MAX_MESSAGE_BYTES, u64::MAX) } else { (SHORT_MESSAGE_BYTES, 0) };
    bytes[last] ^= 0x80;
    // The bytes fill the first 26 words, so the last word keeps this value and selects long messages.
    let mut public = [flag; PUBLIC_WORDS];
    public[..PUBLIC_WORDS - 1].copy_from_slice(&words(&bytes));
    Some(public)
}

/// Whether each index lies below `keys`.
fn all_below(indices: &[usize], keys: usize) -> bool {
    for j in 0..indices.len() {
        if indices[j] >= keys {
            return false;
        }
    }
    true
}

/// The statement of the registered form: what message 0 holds before the salt and the slot oracle's root.
#[derive(Clone, Copy)]
pub struct Statement<'a> {
    /// The fixed parameters of the registered form for this category and class.
    pub pin: &'a RegisteredPin,
    /// The count of keys in the list, nk.
    pub keys: usize,
    /// The name of the key list, the key of tree 0.
    pub name: Name,
    /// The root of tree 0, rg, from the header.
    pub root: Digest,
    /// The bitmap's bytes, as the object holds them.
    bitmap: &'a [u8],
    /// The set indices, rising. The signer at index `indices[j]` is in slot j of the proof.
    pub indices: &'a [usize],
    /// The words words(M') of the one message.
    pub public: [u64; PUBLIC_WORDS],
    /// The bytes of the digest ct.
    pub ct: &'a [u8],
}
impl<'a> Statement<'a> {
    /// Builds the statement from the header, with `indices` the set bits of the bitmap, rising.
    ///
    /// Refuses Unsupported if no index is set, if the slots in use exceed the class, or if an index is not below nk.
    /// Refuses Proof if ct has another length than the class fixes.
    pub fn new(
        pin: &'a RegisteredPin,
        header: &Header,
        bitmap: &'a [u8],
        indices: &'a [usize],
        public: [u64; PUBLIC_WORDS],
        ct: &'a [u8],
    ) -> Result<Self, Refused> {
        let room = 1 << pin.base.n;
        let listed = all_below(indices, header.keys) && header.keys <= room;
        if indices.is_empty() || pin.base.slots(indices.len()) > room || !listed {
            return Err(Refused::Unsupported);
        }
        if ct.len() != primes::ct_bytes(&pin.base) {
            return Err(Refused::Proof(Check::ObjectShort));
        }
        Ok(Self { pin, keys: header.keys, name: header.name, root: header.root, bitmap, indices, public, ct })
    }
    /// Returns the count of slots in use, s': the signers, then the slots of the error digits.
    pub fn slots(self) -> usize {
        self.pin.base.slots(self.indices.len())
    }
    /// Returns the statement's words in message 0: nk, the bitmap, s, the name, rg, words(M') and ct.
    ///
    /// The salt and the slot oracle's root follow these words in message 0.
    pub fn words(self) -> Vec<u64> {
        let mut o = Vec::new();
        o.push(self.keys as u64);
        put_words(&mut o, self.bitmap);
        o.push(self.indices.len() as u64);
        o.extend_from_slice(&self.name);
        o.extend_from_slice(&self.root);
        o.extend_from_slice(&self.public);
        put_words(&mut o, self.ct);
        o
    }
}
