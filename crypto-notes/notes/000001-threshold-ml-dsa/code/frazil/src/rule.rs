//! Rules that tests leave out under the feature lab, one bit for each.

/// Whether a rule is in force. Only tests leave rules out.
#[inline(always)]
pub(crate) fn holds(without: u64, rule: u64) -> bool {
    !cfg!(feature = "lab") || without & rule == 0
}

/// The key of the coin in the chain.
pub const COIN_KEY: u64 = 1;
/// A known value sums over all sets without its owner. Without it one set serves each owner.
pub const ALL_SETS: u64 = 1 << 1;
/// 2T - M > f.
pub const SIZES: u64 = 1 << 2;
/// The items of a list are distinct.
pub const DISTINCT: u64 = 1 << 3;
/// Reclaim tests the shown key.
pub const SHOWING: u64 = 1 << 4;
/// Reclaim forgets the list.
pub const FORGET: u64 = 1 << 5;
/// The reject key in the chain.
pub const REJECT_KEY: u64 = 1 << 6;
/// The key of a keeper in its chain.
pub const KEEPER_KEY: u64 = 1 << 7;
/// The mark on a kit.
pub const KIT_MARK: u64 = 1 << 8;
/// The digest in the label of a pad.
pub const DIGEST: u64 = 1 << 9;
/// The position in the label of a pad.
pub const POSITION: u64 = 1 << 10;
/// The coin is hidden.
pub const HIDDEN_COIN: u64 = 1 << 11;
/// Commit is sent once.
pub const COMMIT_ONCE: u64 = 1 << 12;
/// Covers on rows.
pub const COVERS: u64 = 1 << 13;
/// The covers of the other garblers.
pub const OTHER_COVERS: u64 = 1 << 14;
/// The number of the row in the place of a pad.
pub const ROW_NUMBER: u64 = 1 << 15;
/// The term in Gamma.
pub const GAMMA: u64 = 1 << 16;
/// An item is listed only while it is free.
pub const FREE: u64 = 1 << 17;
/// The coin in the rounding of a scaled piece.
pub const FAIR_ROUNDING: u64 = 1 << 18;
/// The sign is lifted on all bits that its weight needs. Adders lift no sign and do not read this rule.
pub const SIGN: u64 = 1 << 19;
/// Coins, keys, seeds and blinds of fixed signers take the form of the signers.
pub const SIGNED_FORM: u64 = 1 << 20;
/// The senders of a move outnumber the degree of its masks.
pub const SENDERS: u64 = 1 << 21;
/// With fixed signers mu comes from the second family.
pub const SECOND_MU: u64 = 1 << 22;
/// A holder tests the body of the request of a move.
pub const MOVE_BODY: u64 = 1 << 23;
/// The second family has the bound on cheaters of the profile.
pub const MOVE_BOUND: u64 = 1 << 24;
/// No body and no term for a key leaves before the approval.
pub const APPROVAL: u64 = 1 << 25;
/// A late approval names the list.
pub const APPROVED_LIST: u64 = 1 << 26;
/// A late approval gives the mu of the list.
pub const APPROVED_MESSAGE: u64 = 1 << 27;
/// All holders or all signers guard a batch. Without it the first f + 1 holders do, on the plain panels.
#[cfg(feature = "sealed")]
pub const GUARDS: u64 = 1 << 40;
/// Private seeds come from the own key and the name alone.
#[cfg(feature = "sealed")]
pub const SEEDS: u64 = 1 << 41;
/// Tags on the keys of the coin.
#[cfg(feature = "sealed")]
pub const TAGS: u64 = 1 << 42;
/// Items serve the signers that their batch names.
#[cfg(feature = "sealed")]
pub const NAMED: u64 = 1 << 43;
/// A group of places lies in one nonce.
#[cfg(feature = "levers")]
pub const GROUPS: u64 = 1 << 48;
/// A piece has a fair bit in each column. Without it the top column holds zeros.
#[cfg(feature = "levers")]
pub const PIECES: u64 = 1 << 49;
/// d_1 hashes whether the index goes first.
#[cfg(feature = "levers")]
pub const FORM: u64 = 1 << 56;
/// The rest of a body stays under the stream of the body.
#[cfg(feature = "levers")]
pub const REST_CHAIN: u64 = 1 << 57;
/// Zero bytes stand ahead of the point of a response.
#[cfg(feature = "levers")]
pub const ZEROS: u64 = 1 << 58;
/// A batch names a set that the caller has admitted.
#[cfg(feature = "sealed")]
pub const ADMITTED: u64 = 1 << 44;
