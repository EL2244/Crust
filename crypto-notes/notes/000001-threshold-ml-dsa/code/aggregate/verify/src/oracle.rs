//! The calls of the outer hash (aggregate-proof-system.md, section 3; moraine-two-layer.md, section 3).
//! Module plain writes each input out and hashes it whole. Module quick gives the same words from saved
//! states, several calls at a time.
#[cfg_attr(
    all(target_arch = "x86_64", feature = "vector"),
    allow(dead_code, reason = "the fast forms are tested against a part")
)]
pub(crate) mod plain;
#[cfg(all(target_arch = "x86_64", feature = "vector"))]
#[allow(unsafe_code)]
pub(crate) mod quick;
#[cfg(not(all(target_arch = "x86_64", feature = "vector")))]
pub(crate) use crate::oracle::plain::*;
#[cfg(all(target_arch = "x86_64", feature = "vector"))]
pub(crate) use crate::oracle::quick::*;

/// Words of a list's salt.
pub(crate) const SALT_WORDS: usize = aggregate_hash::frame::LIST_SALT_WORDS;
/// The streams that keys and slots expand to.
#[derive(Clone, Copy)]
pub(crate) enum Stream {
    /// A key's matrix under the module digest.
    Matrix,
    /// A key's pair under the ring digest.
    RingPair,
    /// A slot's pair in the table for unregistered keys, under the table's salt.
    AnyPair([u64; SALT_WORDS]),
}

#[cfg(test)]
pub(crate) mod tests;
