//! The flat authority proof: a fixed number of signature checks, counted in runs, and no child proof.
pub mod ap;
pub mod attacks;
pub mod keys;
pub mod object;
pub mod relation;
pub mod sample;
pub mod witness;
pub use object::*;
pub use relation::*;
pub use witness::*;
