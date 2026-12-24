//! The aggregate for unregistered keys (version byte 0x79). No header exists: the caller lists keys with
//! their messages.

use crate::api::Refusal;
use crate::api::message::PreHash;
use crate::api::message::TooLong;
use crate::forms::any_keys;
pub use crate::forms::any_keys::MOST_BLOCKS;
pub use crate::forms::any_keys::MOST_ENTRIES;
pub use crate::forms::any_keys::records::Key;
pub use crate::forms::any_keys::records::KeyLength;
use crate::pins::TABLE_DIGESTS;
use crate::systems::others;
pub use crate::systems::others::Systems;
use alloc::vec::Vec;

/// A message: the string M' that FIPS 204 hashes after tr, of any length.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Message(Vec<u8>);
impl Message {
    /// The pure form (FIPS 204, Algorithm 2). The context has at most 255 bytes.
    pub fn new(ctx: &[u8], msg: &[u8]) -> Result<Self, TooLong> {
        Self::made(0, ctx, msg)
    }
    /// The pre-hashed form (FIPS 204, Algorithm 4). The caller computes the digest of the body.
    pub fn prehashed(ctx: &[u8], function: PreHash, digest: &[u8; 64]) -> Result<Self, TooLong> {
        let short = crate::api::message::Message::prehashed(&[], function, digest)?;
        Self::made(1, ctx, &short.mprime()[2..])
    }
    fn made(form: u8, ctx: &[u8], rest: &[u8]) -> Result<Self, TooLong> {
        let count = u8::try_from(ctx.len()).map_err(|_| TooLong)?;
        let mut text = Vec::with_capacity(2 + ctx.len() + rest.len());
        text.extend_from_slice(&[form, count]);
        text.extend_from_slice(ctx);
        text.extend_from_slice(rest);
        Ok(Self(text))
    }
    /// The message that is this string, for the tests at loading.
    pub(crate) fn raw(mprime: &[u8]) -> Self {
        Self(mprime.to_vec())
    }
    /// The string M'.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }
}
/// The entries under one lifetime.
pub(crate) fn plain<'a>(entries: &[(&'a Key, &'a Message)]) -> Vec<(&'a Key, &'a Message)> {
    entries.to_vec()
}
/// Decodes and tests each system of the form. A caller keeps the value for all checks.
pub fn load() -> Systems {
    others::load_any()
}
/// VerifyAny: Ok if each listed key signed its message or is corrupt. The order of the entries does not
/// matter. No proof binds the count of repeats, and one key may stand with several messages, so a caller
/// that counts signers counts distinct keys (unregistered keys, section 8).
pub fn verify(s: &Systems, entries: &[(&Key, &Message)], b: &[u8]) -> Result<(), Refusal> {
    any_keys::verify_in(s, TABLE_DIGESTS, &entries[..entries.len().min(MOST_ENTRIES + 1)], b)
}
/// The longest aggregate over n entries.
pub fn max_len(n: usize) -> usize {
    any_keys::max_len_in(&others::load(others::Form::AnyKeys, &[]), n.min(MOST_ENTRIES))
}
