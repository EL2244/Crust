//! Rules that tests leave out under the feature lab, one bit for each.

/// Whether a rule is in force. Only tests leave rules out.
#[inline(always)]
pub(crate) fn holds(without: u64, rule: u64) -> bool {
    !cfg!(feature = "lab") || without & rule == 0
}

/// The wrap on the point of the number.
pub const WRAP: u64 = 1;
/// The blind on the coin in Number.
pub const COIN_BLIND: u64 = 1 << 1;
/// A blind for each signer.
pub const EACH_BLIND: u64 = 1 << 2;
/// The MACs lie inside the wrap.
pub const WRAPPED_MACS: u64 = 1 << 3;
/// A keeper tests the MACs.
pub const MACS: u64 = 1 << 4;
/// A keeper, or with absent holders a signer, takes its own point from memory.
pub const OWN_POINT: u64 = 1 << 5;
/// A keeper, or with absent holders a signer, releases only after true.
pub const TRUE: u64 = 1 << 6;
/// The cover on the number.
pub const COVER: u64 = 1 << 7;
/// A listed attempt is never freed, but by a true showing of an earlier position.
pub const ATTEMPT_ONCE: u64 = 1 << 8;
/// A listed coin is never freed.
pub const COIN_ONCE: u64 = 1 << 9;
/// A listed kit is never freed.
pub const KIT_ONCE: u64 = 1 << 10;
/// The digest in the label of a pad.
pub const DIGEST: u64 = 1 << 11;
/// A pad for each owner.
pub const OWNER: u64 = 1 << 12;
/// The key for next in the chain.
pub const NEXT_KEY: u64 = 1 << 13;
/// A showing frees later attempts only.
pub const LATER: u64 = 1 << 14;
/// A showing is tested.
pub const SHOWING: u64 = 1 << 15;
/// The position in the label of a pad.
pub const POSITION: u64 = 1 << 16;
/// The use in the label of a pad.
pub const USE: u64 = 1 << 17;
/// The test runs at each position.
pub const EACH_TRACE: u64 = 1 << 18;
/// The numbers, or the polynomials, in d_3.
pub const TOLD: u64 = 1 << 19;
/// The challenges in d_2.
pub const CHALLENGE: u64 = 1 << 20;
/// mu in d_1.
pub const MU: u64 = 1 << 21;
/// The kit of each position in d_1, and not only the set of kits.
pub const PAIRS: u64 = 1 << 22;
/// A keeper tests the MACs on given points too.
pub const GIVEN_MACS: u64 = 1 << 23;
/// A showing forgets the list.
pub const FORGET: u64 = 1 << 24;
/// With absent holders, a signer tests the key that it is shown.
pub const OWN_KEY: u64 = 1 << 25;
/// A batch of attempts takes a load on its own number of slots.
pub const LOAD_SLOTS: u64 = 1 << 26;
/// The position in the label of a key.
#[cfg(feature = "lab")]
pub const KEY_POSITION: u64 = 1 << 27;
/// The tests that tie both copies of a generated key.
pub const TIE: u64 = 1 << 40;
