//! The argument that a Glaze party gives on the released attempt: its score is the inner product that the
//! specification fixes, and it added its committed share of the exponential.
//!
//! The proof system is SmallWood [Feneuil and Rivain, ePrint 2025/1085] over the 44-bit field of the scores:
//! witness rows as polynomials, a batched check of parallel and global constraints at a few random points, and a
//! Merkle-tree commitment with a degree test. A block has one commitment, made before the toss with its degree test,
//! so its mask is bound to one vector. A proof sends its entries less that mask and opens that one commitment.
#![forbid(unsafe_code)]

pub mod field;
pub mod hash;
pub mod lppc;
pub mod pack;
pub mod params;
pub mod pcs;
pub mod poly;
pub mod proof;
pub mod relation;

pub use field::Fp;
pub use params::Params;
pub use proof::{
    Fail, Refusal, block_commit, block_commit_with_cap, leaf, leaf_digest, prove, prove_with_cap, verify,
};
pub use relation::{Pre, Statement, Unfit};
