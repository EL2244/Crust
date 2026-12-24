//! Rules that tests leave out.

/// Whether a rule is in force. Without the feature lab all are.
#[inline(always)]
pub(crate) fn holds(without: u64, rule: u64) -> bool {
    !cfg!(feature = "lab") || without & rule == 0
}

/// An audited attempt takes no mark.
pub const AUDITED: u64 = 1;
/// The audited set enters the chain of the run.
pub const AUDIT_VIEW: u64 = 1 << 1;
/// The coordinator tests each Commit against its root.
pub const ROOT: u64 = 1 << 2;
/// The coordinator asks for single keys if a sum of term keys is off.
pub const TERM_KEYS: u64 = 1 << 3;
/// The mask of u never opens.
#[cfg(feature = "lab")]
pub const MASK_OF_U: u64 = 1 << 4;
/// A batch under the short name of a held one is refused.
pub const NEW_BATCH: u64 = 1 << 5;
/// The showing of the chain in a dispute.
pub const HEIGHT: u64 = 1 << 16;
/// One answer to a dispute.
pub const ONE_ANSWER: u64 = 1 << 17;
/// The showing of the accept key before sums and points of a response.
pub const SHOWING: u64 = 1 << 18;
/// The position has a sent body.
#[cfg(feature = "lab")]
pub const SENT: u64 = 1 << 19;
/// A held list frees nothing.
pub const HELD: u64 = 1 << 20;
/// The digest of a sketch reads the height and the view.
pub const SKETCH_VIEW: u64 = 1 << 21;
/// A listed attempt is free.
pub const FREE: u64 = 1 << 22;
/// The mark on a masked kit.
pub const KIT_MARK: u64 = 1 << 23;
/// Signers lie among the preparers of each item.
pub const AMONG: u64 = 1 << 24;
/// The items of a list are distinct.
pub const DISTINCT: u64 = 1 << 25;
/// The chain starts on the key of the coin.
pub const COIN_KEY: u64 = 1 << 26;
/// The chain of a keeper takes its key.
pub const KEEPER_KEY: u64 = 1 << 27;
/// The key of a pair is formed again from the seeds before a sketch is signed.
pub const FROM_SEEDS: u64 = 1 << 29;
/// A signer signs the sketch that it has formed.
#[cfg(feature = "lab")]
pub const OWN_SKETCH: u64 = 1 << 30;
/// The constant of the row of a dispute does not travel.
#[cfg(feature = "lab")]
pub const CONSTANT: u64 = 1 << 28;
