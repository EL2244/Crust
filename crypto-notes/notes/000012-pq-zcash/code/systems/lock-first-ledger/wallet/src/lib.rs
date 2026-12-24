//! The host and device relations of the lock-first ledger (R1 to R6), as circuits for the BLAKE3 wallet proof.
pub mod device;
pub mod hash;
pub mod host;
pub mod sample;
pub mod statement;

/// Input slots and outputs of a transaction.
pub const SLOTS: usize = 2;
pub const OUTPUTS: usize = 2;
/// Depth of the ternary commitment tree: 3^24 = 2.8e11 leaves.
pub const DEPTH: usize = 24;
/// Lookups of R3 in each slot.
pub const LOOKUPS: usize = 14;
/// Shapes of the two proofs, in the notation of the prover.
pub const HOST_SHAPE: &str = "10,49,1,1,8,2,224,6,13,35,18,4,12,25,18";
pub const DEVICE_SHAPE: &str = "6,25,1,1,8,2,392,5,12,28,16";
