//! A second verifier for the proof system, written from Appendix G of the standard-parts design.
//! It has its own field arithmetic, its own BLAKE3 and its own model of the block, depends on no other crate, and
//! runs on any processor.
pub mod blake;
pub mod block;
pub mod check;
pub mod field;
pub mod matrices;
pub mod region;
pub mod shape;
pub mod verify;
pub mod wide;
