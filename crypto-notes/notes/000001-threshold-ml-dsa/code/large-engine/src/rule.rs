//! Rules that tests leave out under the feature lab.

/// Whether a rule is left out.
pub fn off(without: u64, rule: u64) -> bool {
    cfg!(feature = "lab") && without & rule != 0
}

/// The order of the ends in the MAC of a list.
pub const LIST_ENDS: u64 = 1 << 61;
/// The own point in a list.
pub const LIST_OWN: u64 = 1 << 62;
/// The MACs of a list.
pub const LIST_MACS: u64 = 1 << 63;
/// The MACs of Join.
pub const JOIN: u64 = 1 << 40;
/// The first echo.
pub const FIRST: u64 = 1 << 41;
/// The second echo.
pub const SECOND: u64 = 1 << 42;
/// The notes in the chain.
pub const NOTES: u64 = 1 << 43;
/// The test of form.
pub const FORM: u64 = 1 << 44;
/// The last sums in the name of the last list.
pub const LAST_SUM: u64 = 1 << 45;
/// The rank of the mix.
pub const MIX: u64 = 1 << 46;
/// The order of the ends in the MAC of Join or of an echo.
pub const ECHO_ENDS: u64 = 1 << 47;
/// The echo of the set-up of keys of three.
pub const GROUP_ECHO: u64 = 1 << 48;
/// No rule, but a hook: on bits, the coin of each level is a node.
#[cfg(feature = "lab")]
pub const ON_NODE: u64 = 1 << 49;
/// The rows of kept places and of the bits of lifts.
pub const KEPT_ROWS: u64 = 1 << 32;
/// The row of the root of a lift.
pub const ROOT_ROW: u64 = 1 << 33;
/// The row of iota.
pub const IOTA_ROW: u64 = 1 << 34;
/// The rows of domains.
pub const DOMAIN: u64 = 1 << 35;
/// The raised entry of a single wire in the test of form.
pub const RAISED: u64 = 1 << 36;
/// The blind of the last sum.
pub const BLIND: u64 = 1 << 37;
/// The entry y_0.
pub const Y0: u64 = 1 << 38;
/// The entry x_0.
pub const X0: u64 = 1 << 39;
