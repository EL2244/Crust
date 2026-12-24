//! Step relations of the prime design as circuits over BLAKE3 calls, a registry that proves them, and a toy chain that drives them.
pub use prover::field;
/// The circuit builder of the proof library, with the places of words in a block.
pub mod circuit {
    pub use prover::block::{CTL, J_AND, J_C, J_CO, J_CUR, J_K, J_LF, J_M, J_OUT, J_T, J_X, J_Y};
    pub use prover::{cx::*, matrix::*, shape::Shape};
}
/// BLAKE3 on words.
pub mod hash {
    pub use prover::hash::{bytes_of as by, compress, compress64, Dg, END, IVW, ROOT, START};
    pub fn plain(w: &[u64]) -> Dg {
        prover::hash::plain(by(w))
    }
}
pub mod auth;
pub mod base;
pub mod chain;
pub mod checks;
pub mod circuits;
pub mod edge;
pub mod files;
pub mod forge;
pub mod gadgets;
pub mod history;
pub mod large;
pub mod matrix;
pub mod network;
pub mod registry;
pub mod signer192;
pub mod small;
pub mod step;
pub mod wide;
