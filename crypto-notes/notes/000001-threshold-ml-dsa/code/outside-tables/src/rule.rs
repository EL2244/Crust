//! Rules that tests leave out under the feature lab, one bit for each.

/// Whether a rule is in force. Only tests leave rules out.
#[inline(always)]
pub(crate) fn holds(without: u64, rule: u64) -> bool {
    !cfg!(feature = "lab") || without & rule == 0
}

/// The test of the seeds of a coin against their commitments.
pub const COIN_TEST: u64 = 1;
/// The commitments lie under the MACs of the hand-off.
pub const VERDICT: u64 = 1 << 1;
/// Closing spends the items of a list.
pub const CLOSING: u64 = 1 << 2;
/// Respond comes after Answer.
pub const RESPOND_AFTER: u64 = 1 << 3;
/// Take needs a live batch.
pub const LIVE: u64 = 1 << 4;
/// Answer needs a showing of 0 at the position before.
pub const ORDER: u64 = 1 << 5;
/// A spent attempt is never freed.
pub const FINAL: u64 = 1 << 6;
/// The test of a showing.
pub const SHOWING: u64 = 1 << 7;
/// Each token has a mark of its own.
pub const TOKEN_MARK: u64 = 1 << 8;
/// The label of a token names the attempt.
pub const TOKEN_ATTEMPT: u64 = 1 << 9;
/// The wraps.
pub const WRAPS: u64 = 1 << 10;
/// The screens.
pub const SCREENS: u64 = 1 << 11;
/// A factor for each token.
pub const FACTORS: u64 = 1 << 12;
/// Both tokens in the stream on the response.
pub const BOTH_TOKENS: u64 = 1 << 13;
/// Each kit has factors of its own.
pub const KIT_FACTORS: u64 = 1 << 14;
/// The mark on a masked kit.
pub const KIT_MARK: u64 = 1 << 15;
/// The pads among makers.
pub const MAKER_PADS: u64 = 1 << 16;
/// The items of a list are distinct.
pub const DISTINCT: u64 = 1 << 17;
/// A refusal ends the list, and Mask needs seeds that have passed their test.
pub const PASSED: u64 = 1 << 18;
/// A pad names the digest of its view.
pub const DIGEST: u64 = 1 << 19;
/// Pick counts as it comes. With this rule left out it gives nothing at position 1.
#[cfg(feature = "lab")]
pub const PICK: u64 = 1 << 20;
