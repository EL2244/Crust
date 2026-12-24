//! The tuned witness phase of Section J. The base system's verifier is compiled, from the same source, against a builder that keeps only
//! values and writes them into the wide prover's table. The matrix claims and their accumulation have code of their own.
pub use base::{block, field, hash, pcs, product};
pub mod circuit;
pub mod claims;
pub mod phase;
#[path = "../../../../shared/blake3-proof/prover/src/verify.rs"]
pub mod verify;
