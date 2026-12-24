//! The engine on seeds: 2f + 1 or more parties run a program on shared bits and numbers through a coordinator that
//! may lie, and each party passes only on one true view (specs/seed-engine.md).
//!
//! A [program::Program] lists sources, places, claims and ties, and gives a [program::Plan]. A party runs it as a
//! [run::Run], and the coordinator as a [relay::Relay]. Between two rounds the caller reads points, values and public
//! replies, and gives the run what only the caller can compute.
#![forbid(unsafe_code)]

mod bundle;
mod check;
pub mod draw;
mod ext;
pub mod family;
#[cfg(feature = "firm")]
pub mod firm;
pub mod fp;
pub mod fq;
pub mod gr;
pub mod hash;
pub mod k;
pub mod keys;
#[cfg(feature = "lab")]
pub mod lab;
mod lam;
mod lanes;
pub mod large;
pub mod lifts;
mod link;
pub mod long;
pub mod name;
mod pads;
mod pick;
pub mod pieces;
pub mod prime;
pub mod program;
pub mod relay;
pub mod roots;
pub mod run;
#[cfg(feature = "sealed")]
pub mod sealed;
pub mod setup;
pub mod small;
mod store;
mod terms;
pub mod wire;

// The terms have four bits for the version.
const _: () = assert!(1 <= keys::VERSION && keys::VERSION <= 16);

/// A set of holders, one bit for each number.
pub type Set = u32;

/// Why a party or the coordinator refuses an input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abort {
    /// The input has another length, or a value lies outside its range.
    Malformed,
    /// The input names another key, set-up or salt, departs from the profile, or comes out of turn.
    Order,
    /// The input names an item that is missing, used, locked or in another role.
    Used,
    /// Join, a MAC of the set-up, a public test, the verdict or a tag fails.
    Test,
}

/// Rules that tests leave out under the feature lab, one bit for each. Most are rows of the table of attacks in
/// proofs/seed-engine.md.
pub mod rule {
    /// Whether one of these rules is left out. Never in the library as it ships.
    #[inline(always)]
    pub(crate) fn off(without: u64, rules: u64) -> bool {
        cfg!(any(test, feature = "lab")) && without & rules != 0
    }

    /// Rows of kept places.
    pub const KEPT_ROWS: u64 = 1;
    /// Rows of open places.
    pub const OPEN_ROWS: u64 = 1 << 1;
    /// Own claims of the program.
    pub const CLAIMS: u64 = 1 << 2;
    /// The sums of the link, as a tested wire.
    pub const LINK_SUMS: u64 = 1 << 3;
    /// The claims A B = c.
    pub const TREE_PRODUCTS: u64 = 1 << 4;
    /// The last claim of the tree.
    pub const TREE_LAST: u64 = 1 << 5;
    /// Each part of a list enters the coins of the tree.
    pub const TREE_COINS: u64 = 1 << 6;
    /// A weight for each tie.
    pub const TIE_WEIGHTS: u64 = 1 << 7;
    /// The rows of the opened coins.
    pub const COIN_ROWS: u64 = 1 << 8;
    /// The weights of the batch read the last lists.
    pub const WEIGHTS: u64 = 1 << 9;
    /// The coin of a level reads its replies.
    pub const LEVEL_COINS: u64 = 1 << 10;
    /// Blinds.
    pub const BLINDS: u64 = 1 << 11;
    /// One blind for each target.
    pub const BLIND_TARGET: u64 = 1 << 12;
    /// One blind for each tested wire.
    pub const BLIND_WIRE: u64 = 1 << 13;
    /// The pads of Verdict name the target.
    pub const VERDICT_TARGET: u64 = 1 << 14;
    /// The pads of Verdict read the digest.
    pub const VERDICT_VIEW: u64 = 1 << 15;
    /// An outsider's own pads.
    pub const OUTSIDER_PADS: u64 = 1 << 16;
    /// The last mask.
    pub const LAST_MASK: u64 = 1 << 17;
    /// The pads of a round read the digest.
    pub const ROUND_VIEW: u64 = 1 << 18;
    /// The own salt.
    pub const OWN_SALT: u64 = 1 << 19;
    /// Both ends in order in Join.
    pub const JOIN_ENDS: u64 = 1 << 20;
    /// The echo of the set-up.
    pub const SETUP_ECHO: u64 = 1 << 21;
    /// A mask for each loose value.
    pub const LOOSE_MASKS: u64 = 1 << 22;
    /// A weight for each packed row.
    pub const ROW_WEIGHTS: u64 = 1 << 23;
    /// Covers.
    pub const COVERS: u64 = 1 << 24;
    /// The sums of the link modulo p, as a tested wire.
    pub const SHORT_SUMS: u64 = 1 << 32;
    /// The chain reads the hashes of parts.
    pub const PART_HASHES: u64 = 1 << 25;
    /// One blind for the Open of each slot.
    pub const SLOT_BLINDS: u64 = 1 << 26;
    /// The parts of the gap of the ties in the slots from 1 on.
    pub const TIE_SLOTS: u64 = 1 << 33;
    /// The test of each Verdict of a run.
    pub const CHECKS: u64 = 1 << 36;
    /// All online parties send Open.
    pub const OPEN_FROM_ALL: u64 = 1 << 37;
    /// The rows of places of degree three.
    pub const EARLY_ROWS: u64 = 1 << 39;
    /// The attempts of a run have distinct names.
    pub const NAMES: u64 = 1 << 40;
}
