//! Glaze on a lasting key with six levers on the session (specs/glaze-lasting-levers.md), on the store and the proofs of
//! glaze-lasting-samples.
#![forbid(unsafe_code)]
// A remainder is written with %, as in the files that are read by path.
#![allow(clippy::manual_is_multiple_of)]

// The files of three crates that serve here unchanged. Some of their items have no caller here.
#[allow(dead_code)]
#[path = "../../joined/src"]
mod joined {
    pub mod nonce;
    pub mod short;
}
#[allow(dead_code)]
#[path = "../../lasting/src"]
mod lasting {
    pub mod draws;
    pub mod error;
    pub mod lanes;
    pub mod pairs;
    pub mod strings;
    pub mod trees;
    pub mod zq;
}
#[allow(dead_code)]
#[path = "../../lasting-samples/src"]
mod sampled {
    pub mod beside;
    #[cfg(feature = "lab")]
    pub mod deal;
    pub mod field;
    pub mod hash;
    pub mod inner;
    pub mod member;
    pub mod params;
    pub mod relation;
    pub mod samples;
    pub mod setup;
    pub mod store;
    pub mod wide;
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
use glaze_joined::form;
#[cfg(test)]
use glaze_joined::rows;
#[cfg(feature = "lab")]
pub use joined::{nonce, short};
#[cfg(not(feature = "lab"))]
use joined::{nonce, short};
#[cfg(feature = "lab")]
pub use lasting::{draws, lanes, pairs, strings, trees, zq};
#[cfg(not(feature = "lab"))]
use lasting::{draws, lanes, pairs, strings, trees, zq};
// Here Abort::Column is a failed digit test of any kind or a long key past its bits, and Abort::Proof is a part of a
// proof that is out of form, past the bound on z or off its node.
pub use lasting::error;
use sampled::hash;
#[cfg(feature = "lab")]
pub use sampled::{beside, deal, field, inner, relation, samples, wide};
#[cfg(not(feature = "lab"))]
use sampled::{beside, field, inner, relation, samples, wide};

use moulin_core::secret;
pub use sampled::{member, params, setup, store};

pub mod class;
pub mod coordinator;
pub mod pool;
pub mod sign;

mod chain;
// The calls of these parts must run once and in their order. Pool and signer see to that, so only tests reach them.
#[cfg(feature = "lab")]
pub mod check;
#[cfg(not(feature = "lab"))]
mod check;
#[cfg(feature = "lab")]
pub mod claims;
#[cfg(not(feature = "lab"))]
mod claims;
#[cfg(feature = "lab")]
pub mod layout;
#[cfg(not(feature = "lab"))]
mod layout;
#[cfg(feature = "lab")]
pub mod matrix;
#[cfg(not(feature = "lab"))]
mod matrix;
#[cfg(feature = "lab")]
pub mod program;
#[cfg(not(feature = "lab"))]
mod program;
#[cfg(feature = "lab")]
pub mod ring;
#[cfg(not(feature = "lab"))]
mod ring;
#[cfg(feature = "lab")]
pub mod session;
#[cfg(not(feature = "lab"))]
mod session;
