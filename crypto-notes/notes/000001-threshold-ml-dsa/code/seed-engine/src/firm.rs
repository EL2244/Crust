//! Firm batches and runs, in which an honest coordinator can name cheaters among 3f + 1 holders
//! (sections 2 to 6 of specs/exact-robust.md).
pub mod account;
pub mod audit;
pub mod certificate;
pub mod claims;
pub mod crew;
pub mod dispute;
pub mod fit;
pub mod lanes;
pub mod mirror;
pub(crate) mod pads;
pub(crate) mod probe;
pub mod sketch;
pub mod spot;
mod sweep;
pub mod tally;
#[cfg(test)]
mod tests;
pub(crate) mod words;

pub use crate::lam::Lam;
pub use crate::store::Data;

/// Clears the bits past the last lane of each plane.
pub(crate) fn cleared(mut planes: Vec<u64>, count: usize) -> Data {
    let words = count.div_ceil(64);
    for c in 0..if count.is_multiple_of(64) { 0 } else { planes.len() / words } {
        planes[(c + 1) * words - 1] &= (1 << (count % 64)) - 1;
    }
    Data::Words(planes)
}

/// What the coordinator makes of the messages of a step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// It names these holders.
    Named(crate::Set),
    /// It counts these holders as late.
    Late(crate::Set),
    /// The call came out of turn.
    Order,
}

/// Rules that tests leave out, beside those of crate::rule.
pub mod rule {
    /// The list of a tally gives the root.
    pub const COMMIT: u64 = 1 << 52;
    /// The salt of a commit.
    pub const SALT: u64 = 1 << 53;
    /// Words read the name and the digest.
    pub const WORD_VIEW: u64 = 1 << 54;
    /// A preimage for each note of the lock.
    pub const LOCK: u64 = 1 << 55;
    /// Bundles of runs take no more slots than the online parties pass 2f.
    pub const SPAN: u64 = 1 << 56;
    /// A point of a key leaves on two signatures only.
    pub const TWO_SIGNATURES: u64 = 1 << 41;
    /// Claims fit among all preparers, and not among 2f of them.
    pub const FIT_ALL: u64 = 1 << 42;
    /// Close drops the entry of an open tally.
    pub const AUDIT_LABELS: u64 = 1 << 43;
    /// The power of two on a point of a smaller ring in an account.
    pub const POWER: u64 = 1 << 51;
    /// No step shows the word of Join.
    pub const JOIN_WORD: u64 = 1 << 57;
    /// The test from level to level, which one panel for all levels allows.
    pub const ONE_PANEL: u64 = 1 << 58;
    /// A prover sends nothing if a row is not zero.
    pub const TRUE_ROWS: u64 = 1 << 59;
    /// A holder answers on a valid signature only.
    pub const SIGNED: u64 = 1 << 60;
    /// The veil.
    pub const VEIL: u64 = 1 << 61;
    /// The last coin of an account reads x.
    pub const THETA: u64 = 1 << 62;
    /// The rows of tallies in accounts.
    pub const TALLY_ROWS: u64 = 1 << 63;
}
