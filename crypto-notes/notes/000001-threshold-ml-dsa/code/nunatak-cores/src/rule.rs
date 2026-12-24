//! Rules on items and on signing that tests leave out under the feature lab, one bit for each.
/// An item that opens is spent.
pub const SPEND: u64 = 1;
/// A carried item serves in its own part.
pub const PART: u64 = 1 << 1;
/// A carried item keeps its signers and preparers.
pub const SETS: u64 = 1 << 2;
/// Joining closes the earlier attempt and locks the item.
pub const LOCK: u64 = 1 << 3;
/// A failed batch drops the items that it names.
pub const DROP_AT_FAIL: u64 = 1 << 4;
/// A void attempt drops its blocks.
pub const VOID: u64 = 1 << 5;
/// Each step is answered once.
pub const ONCE: u64 = 1 << 6;
/// Check before the release.
pub const TAGS: u64 = 1 << 7;
/// Pads on each message.
pub const PADS: u64 = 1 << 8;
/// Pads read the attempt.
pub const PAD_ATTEMPT: u64 = 1 << 9;
/// Pads read the step.
pub const PAD_STEP: u64 = 1 << 10;
/// Pads read the message.
pub const PAD_MESSAGE: u64 = 1 << 11;
/// Pads read all earlier replies.
pub const PAD_VIEW: u64 = 1 << 12;
/// The pads of a tag name its receiver.
pub const TAG_TARGET: u64 = 1 << 13;
/// The margin of 16 beta in the window of a block.
pub const MARGIN: u64 = 1 << 14;
/// The public remainder in the window.
pub const REMAINDER: u64 = 1 << 15;
/// The test for the range of the masks.
pub const MASK_RANGE: u64 = 1 << 16;
/// The count of hints.
pub const HINTS: u64 = 1 << 17;
/// The window of the nonce.
pub const NONCE_RANGE: u64 = 1 << 18;
/// One MAC from each approver.
pub const APPROVALS: u64 = 1 << 19;
