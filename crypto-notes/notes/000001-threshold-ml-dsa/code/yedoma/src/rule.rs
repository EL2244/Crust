//! Rules on items and on signing that tests leave out under the feature lab, one bit for each.
/// K is spent with its first round.
pub const SPEND_KEPT: u64 = 1;
/// A gate is spent.
pub const SPEND_GATE: u64 = 1 << 1;
/// An item keeps its preparers and its online set.
pub const SETS: u64 = 1 << 2;
/// Joining closes the earlier attempt and locks the part.
pub const LOCK: u64 = 1 << 3;
/// A failed batch drops the parts that it names.
pub const DROP_AT_FAIL: u64 = 1 << 4;
/// An approver's caller approves.
pub const APPROVES: u64 = 1 << 5;
/// The test on the MACs of approval.
pub const MACS: u64 = 1 << 6;
/// All of a varying online set send Top.
pub const TOP_FROM_ALL: u64 = 1 << 7;
/// A request names an item once.
pub const TWICE: u64 = 1 << 8;
/// Each check 1 of a run takes a gate of its own.
pub const NEXT_GATE: u64 = 1 << 9;
/// A kept approval serves its own message and sets.
pub const KEPT_APPROVAL: u64 = 1 << 10;
/// The streams of a run name the attempt.
pub const LABELS: u64 = 1 << 11;
/// The approvers are online.
pub const INSIDE: u64 = 1 << 12;

/// The rows of Fetch. This bit and those up to the checks count among the rules of the engine.
pub const FETCH_ROWS: u64 = 1 << 44;
/// The rows of Shift.
pub const SHIFT_ROWS: u64 = 1 << 45;
/// The rows of Mark.
pub const MARK_ROWS: u64 = 1 << 46;
/// The rows of Top.
pub const TOP_ROWS: u64 = 1 << 47;
/// Checks 1, 2 and 3.
pub const CHECKS: [u64; 3] = [1 << 48, 1 << 49, 1 << 50];

/// For batches: the size of the pools of nonces and of digits. Without it some lines are missing.
pub const POOLS: [u64; 2] = [1 << 55, 1 << 56];
/// A place that lacks its digit does not open.
pub const LACKING: u64 = 1 << 57;

/// What tests may change. The library as it ships keeps all rules and the standard's bound.
#[derive(Clone, Copy)]
pub struct Limits {
    /// The rules on items and on signing that are left out.
    pub without: u64,
    /// The rules of the engine that runs leave out.
    #[cfg_attr(not(feature = "lab"), allow(dead_code))]
    pub engine: u64,
    /// The most hints.
    pub hints: usize,
}

impl Limits {
    /// All rules.
    pub const ALL: Limits = Limits { without: 0, engine: 0, hints: 55 };

    /// Whether a rule holds.
    pub fn holds(&self, rule: u64) -> bool {
        !cfg!(feature = "lab") || self.without & rule == 0
    }
}
