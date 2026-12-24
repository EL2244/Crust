//! The opening's parameters (specs/aggregate-inner-proof.md, section 9). It defines the groups of oracles,
//! the levels of the recursion with their grinding, and the steps where a group joins. Section 1 of that file
//! gives each class's levels and grinding bits. The submodules `codes` and `rounds` hold the rest and are
//! built only with the feature `wide`.
#[cfg(feature = "wide")]
use super::errors;
#[cfg(feature = "wide")]
use super::errors::Ledger;
#[cfg(feature = "wide")]
use crate::boolean::commit::LIMBS;
use crate::boolean::commit::OracleShape;
#[cfg(feature = "wide")]
use crate::boolean::merkle::DIG;

/// The largest list parameter of a level.
pub const LIST_MAX: usize = 1024;
/// The largest list parameter of a group, taken from the outer proof's parameters.
#[cfg(feature = "wide")]
const GROUP_LIST_MAX: usize = crate::outer::params::M0_MAX as usize;
/// Returns log2 of the ring switch's error numerator `2^32 + 2^31`, for its two challenges `ch_0` and `ch_1`.
/// See specs/aggregate-inner-proof.md, section 11.
#[cfg(feature = "wide")]
pub fn ring_log() -> f64 {
    (2f64.powi(32) + 2f64.powi(31)).log2()
}
/// The steps of `xi` that each ring-switch challenge serves: step `i` uses `ch_(i div 32)` (section 9).
pub const RING_STEP: usize = 32;
/// Reorders a cap of whole digests between index order and the order in which it is sent (section 9).
/// The pair sent `j`-th holds entries `2 rev(j)` and `2 rev(j) + 1`, so the map is its own inverse.
#[cfg(feature = "wide")]
pub fn cap_in_sent_order(cap: &[u64]) -> Vec<u64> {
    let d: Vec<&[u64]> = cap.chunks(DIG).collect();
    crate::outer::opening::cap_order(&d).concat()
}
/// The cap bits of a commitment opened by `queries` queries: `f0 + 1` for the largest family `f0`, at most
/// `depth`.
#[cfg(feature = "wide")]
pub fn cap_bits(queries: usize, depth: usize) -> usize {
    let f0 = queries.ilog2() as usize;
    (f0 + 1).min(depth)
}
/// A group of oracles that share a message length and a rate and are opened at the same rows (section 9).
#[derive(Clone, Debug)]
pub struct Group {
    /// The column bits: every column number lies below `2^kappa`.
    pub kappa: usize,
    /// The row bits: log2 of the length of each column's message.
    pub log_msg: usize,
    /// Log2 of the inverse rate of the code.
    pub log_inv_rate: usize,
    /// The count of queries that open the group.
    pub queries: usize,
    /// The level that each oracle's shape carries.
    pub level: u32,
    /// For each oracle, the column numbers, below `2^kappa`, of its sent columns; other columns are zero.
    pub oracles: Vec<Vec<usize>>,
}
impl Group {
    /// Returns the shape of oracle `o`'s commitment.
    pub fn shape(&self, o: usize) -> OracleShape {
        OracleShape {
            ncols: self.oracles[o].len(),
            log_msg: self.log_msg,
            log_inv_rate: self.log_inv_rate,
            level: self.level,
        }
    }
}
/// A level of the opening, which commits the running table as `2^fold` columns (section 9).
#[derive(Clone, Copy, Debug)]
pub struct Level {
    /// Log2 of the count of columns that the level commits.
    pub fold: usize,
    /// Log2 of the inverse rate of the level's code.
    pub log_inv_rate: usize,
    /// The count of queries that open the level.
    pub queries: usize,
}
/// The opening's parameters: its groups, its levels and its grinding bits.
#[derive(Clone, Debug)]
pub struct Params {
    /// The groups; group 0 has the longest message, and a later group joins when the running table has its
    /// length.
    pub groups: Vec<Group>,
    /// The levels, in the order of the recursion.
    pub levels: Vec<Level>,
    /// The grinding bits at each step of the recursion, `pow_l` for level `l`.
    pub pows: Vec<u32>,
}

/// Returns log2 of `2^a + 2^b` without computing either power in full.
#[cfg(feature = "wide")]
fn lse(a: f64, b: f64) -> f64 {
    let m = a.max(b);
    m + (2f64.powf(a - m) + 2f64.powf(b - m)).log2()
}
/// One step of the opening's recursion, as prover and verifier both walk it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Boundary {
    /// The variables of the running table before a join.
    pub size: usize,
    /// The group that joins at this step, if one does.
    pub join: Option<usize>,
    /// The count of rounds that follow this step.
    pub rounds: usize,
    /// Whether this is the last step.
    pub last: bool,
}

#[cfg(feature = "wide")]
mod codes;
#[cfg(feature = "wide")]
mod rounds;
#[cfg(feature = "wide")]
pub use codes::*;

/// A whole schedule: each group's queries, each level's parameters and the grinding bits of each step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Schedule {
    /// The count of queries of each group.
    pub queries: &'static [usize],
    /// Each level as the triple of fold, log2 inverse rate and queries.
    pub levels: &'static [(usize, usize, usize)],
    /// The grinding bits of each step.
    pub pows: &'static [u32],
}

#[cfg(feature = "wide")]
impl Params {
    /// Builds the parameters of a pinned schedule on these groups, with no search.
    /// Panics unless the schedule has one query count for each group; the result then passes through `gate`.
    pub fn pinned(mut groups: Vec<Group>, pin: &Schedule, bits: f64) -> Self {
        assert_eq!(groups.len(), pin.queries.len());
        for (g, &q) in groups.iter_mut().zip(pin.queries) {
            g.queries = q
        }
        let level = |&(fold, log_inv_rate, queries)| Level { fold, log_inv_rate, queries };
        Self { groups, levels: pin.levels.iter().map(level).collect(), pows: pin.pows.to_vec() }.gate(bits)
    }
}
