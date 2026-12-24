//! Variants F and L of the hiding proof for BLAKE3 circuits, as options on the baseline.
//! With no option set, the prover writes proofs that the baseline's verifier accepts.
pub mod accumulate;
pub mod block;
pub mod channel;
pub mod circuit;
pub mod commit;
pub mod dag;
pub mod full;
pub mod layers;
pub mod merge;
pub mod openings;
pub mod prove;
pub mod shape;
pub mod transcript;
pub mod verify;
pub mod wallet;
