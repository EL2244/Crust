//! Commitments by one sample for Glaze on a lasting key (specs/glaze-lasting-samples.md): samples and the MACs that each
//! pair rounds from them, the member, the set-up, the store and the proof of a score. The signer is glaze-lasting-levers.
//! Here Abort::Column is a failed digit test of any kind or a long key past its bits.
#![forbid(unsafe_code)]
// A remainder is written with %, as in the files that are read by path.
#![allow(clippy::manual_is_multiple_of)]
// The calls for sessions and proofs have their callers in glaze-lasting-levers, which reads these files by path.
#![allow(dead_code)]

// The files of glaze-joined and glaze-lasting that serve here unchanged. Some of their items have no caller here.
#[allow(dead_code)]
#[path = "../../joined/src"]
mod joined {
    pub mod short;
}
#[allow(dead_code)]
#[path = "../../lasting/src"]
mod lasting {
    pub mod draws;
    pub mod error;
    pub mod lanes;
    pub mod pairs;
    pub mod ring;
    pub mod trees;
    pub mod zq;
}
/// The scan of moulin-core, on the streams of leaves. As there, a lazy cell holds its table.
#[allow(dead_code)]
#[path = "../../../moulin/core/src/gauss"]
mod gauss {
    use moulin_core::gauss::tables;
    #[cfg(not(lean))]
    macro_rules! table {
        ($t:path, $form:path) => {
            &*$t
        };
    }
    #[cfg(lean)]
    macro_rules! table {
        ($t:path, $form:path) => {
            &$form()
        };
    }
    pub mod scan;
}
mod hash;
use glaze_joined::form;
#[cfg(feature = "lab")]
pub use joined::short;
#[cfg(not(feature = "lab"))]
use joined::short;
pub use lasting::error;
#[cfg(feature = "lab")]
pub use lasting::{draws, lanes, pairs, ring, trees, zq};
#[cfg(not(feature = "lab"))]
use lasting::{draws, lanes, pairs, ring, trees, zq};
use moulin_core::secret;

#[cfg(feature = "lab")]
pub mod deal;
pub mod member;
pub mod params;
pub mod setup;
pub mod store;

// The calls of these parts must run once and in their order. The set-up, and pool and signer of glaze-lasting-levers,
// see to that, so only tests reach them.
#[cfg(feature = "lab")]
pub mod beside;
#[cfg(not(feature = "lab"))]
mod beside;
#[cfg(feature = "lab")]
pub mod field;
#[cfg(not(feature = "lab"))]
mod field;
#[cfg(feature = "lab")]
pub mod inner;
#[cfg(not(feature = "lab"))]
mod inner;
#[cfg(feature = "lab")]
pub mod relation;
#[cfg(not(feature = "lab"))]
mod relation;
#[cfg(feature = "lab")]
pub mod samples;
#[cfg(not(feature = "lab"))]
mod samples;
#[cfg(feature = "lab")]
pub mod wide;
#[cfg(not(feature = "lab"))]
mod wide;
