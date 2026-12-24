//! Rules that tests leave out under the feature lab, one bit for each.

/// The margin of the window.
pub const MARGIN: u64 = 1;
/// The test that a challenge is admitted.
pub const ADMITTED: u64 = 1 << 1;
/// Pads after the message.
pub const PADS: u64 = 1 << 2;
/// The last seven bytes of each reply, which hold D at the last stage, in the digest of a view.
pub const VIEW: u64 = 1 << 3;
/// The name of the kit in the digest.
pub const KIT_NAME: u64 = 1 << 4;
/// A block or a nonce is erased when it serves.
pub const SPEND: u64 = 1 << 5;
/// An item keeps its signers.
pub const SETS: u64 = 1 << 6;
/// A block keeps its stage.
pub const STAGE: u64 = 1 << 7;
/// A batch locks its items.
pub const LOCK: u64 = 1 << 8;
/// A failed batch drops its items.
pub const DROP_AT_FAIL: u64 = 1 << 9;
/// The blocks of a void attempt are dropped.
pub const VOID: u64 = 1 << 10;
/// Each step is answered once and in order.
pub const ONCE: u64 = 1 << 11;
/// The wrap of a keeper's last values, and of the values in K of Answer.
pub const WRAP: u64 = 1 << 12;
/// The pads of a pair go on from block to block.
pub const PADS_GO_ON: u64 = 1 << 13;
/// The wire on the top in the release.
pub const TOP_WIRE: u64 = 1 << 14;
/// The wire on the low part.
pub const LOW_WIRE: u64 = 1 << 15;
/// The wire on D.
pub const MASK_WIRE: u64 = 1 << 16;
/// The wire on the verdict.
pub const TEST_WIRE: u64 = 1 << 17;
/// Check by tags.
pub const TAGS: u64 = 1 << 18;
/// A kit lies in the pool that the nonce names.
pub const POOL: u64 = 1 << 19;
/// An attempt closes at a failed public test.
pub const CLOSE: u64 = 1 << 20;
/// Only listed attempts are void. Without it all are.
pub const TRUE_VOIDS: u64 = 1 << 21;
/// Hand pads.
pub const HANDS: u64 = 1 << 22;
/// Blinds for each keeper.
pub const BLINDS: u64 = 1 << 23;
/// The message in the digest of a view.
pub const MESSAGE: u64 = 1 << 24;
/// Fresh noise for each attempt.
pub const NOISE: u64 = 1 << 25;
/// The term in Gamma.
pub const GAMMA: u64 = 1 << 26;
/// The sign is lifted modulo 2^17. Without it the modulus is 2^12.
pub const SIGN: u64 = 1 << 27;
/// A kit leaves the list of kits when it serves.
pub const KIT_ONCE: u64 = 1 << 28;
/// The seals on the top and the stages read the tags.
#[cfg(feature = "sealed")]
pub const SEALS: u64 = 1 << 29;
/// Batches of a sealed key name signers that the caller has admitted.
#[cfg(feature = "sealed")]
pub const NAMED: u64 = 1 << 30;
/// Key generation stops unless the key test passes. This bit lies above those of the engine, which stand beside it.
pub const KEY_TEST: u64 = 1 << 48;
