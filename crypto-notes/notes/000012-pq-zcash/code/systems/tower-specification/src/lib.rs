//! The ledger of the tower design. Section numbers in comments are those of its specification.
pub mod archive;
pub mod backend;
pub mod blake3;
pub mod bundle;
pub mod checks;
pub mod device;
pub mod history;
pub mod keccak;
pub mod lockstep;
pub mod net;
pub mod node;
pub mod policy;
pub mod pool;
#[cfg_attr(feature = "graded", path = "wide_signer.rs")]
pub mod signer;
pub mod spread;
pub mod state;
pub mod statement;
pub mod synthetic;
pub mod tower;
pub mod tree;
pub mod vars;
pub mod wallet;
pub mod wire;
pub mod word;

// The names under which the wide signer's source expects words and BLAKE3.
#[cfg(feature = "graded")]
use word::W;
#[cfg(feature = "graded")]
mod prim {
    pub use crate::blake3::{compress_wide as compress64, IV};
}
#[cfg(feature = "graded")]
fn bytes(w: &[W]) -> Vec<u8> {
    word::limbs_to_bytes(w.as_flattened())
}
