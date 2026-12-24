//! Domains of the inner hash, and two constants (scheme, section 3).

/// A bound on the keys of a list, which caps the bytes that Open hashes.
pub(crate) const MAX_KEYS: u64 = 1 << 16;

/// Word 1 of the statement of an outer proof.
pub(crate) const OUTER_LEVEL: u64 = crate::inner_hash::OUTER_TAG;

/// A shard's descriptor.
pub(crate) const SHARD: u64 = 0x1d;
/// A node of the tree of shards.
pub(crate) const INDEX: u64 = 0x1e;
/// A system's key and its pieces.
pub(crate) const KEY: u64 = 0x20;
