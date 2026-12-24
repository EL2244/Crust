//! The prover of the recursive design, with the product constraints for ML-DSA.
pub use prover::*;
pub mod region {
    pub use prover::region::*;
    /// Tag of segments that multiply digit bits.
    pub const DIGITS: u32 = !0;
}
#[rustfmt::skip]
#[path = "../../../../../shared/blake3-proof/prover/src/arch.rs"] pub mod arch;
#[path = "../../../../../shared/blake3-proof/prover/src/product_rows.rs"]
pub mod product_rows;
