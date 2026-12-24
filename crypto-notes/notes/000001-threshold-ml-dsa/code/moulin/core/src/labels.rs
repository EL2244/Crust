//! The labels of the hash functions. A whole label is the prefix and then a name that starts with a family,
//! as in "moulin-u/echo". Several crates and designs share a family, so other inputs must keep them apart.

/// What every label starts with.
pub const PREFIX: &[u8] = b"moulin-";

/// Expands a seed into a stream of fresh bytes.
pub const SEED: &str = "core/seed";

/// Expands a party's draw key into the streams of its samplers.
pub const DRAW: &str = "core/draw";
