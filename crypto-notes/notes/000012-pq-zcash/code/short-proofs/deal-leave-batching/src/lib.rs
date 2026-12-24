//! Deal and leave: k servers prove a batch of statements from shared witnesses.
//! Section and step numbers refer to notes/short-proofs/deal-leave-batching.md.
pub mod class;
pub mod hash;
pub mod large;
pub mod lead;
pub mod link;
pub mod prims;
pub mod server;
pub mod small;
pub mod verify;
pub mod wallet;
pub use prover::field::F;
