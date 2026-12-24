//! The ring Z[Z]/(Z^N + 1) of the preprocessing engine, its subrings, and their arithmetic. An element is the
//! list of its coefficients by rising power of Z.
mod evals;
mod int192;
mod ntt;
mod prime;
mod residues;
mod slot;

pub use evals::{AUX, Evals, Sums, wide};
pub use int192::I192;
pub use prime::{FIELD, Modulus, PRIMES, Prime, TRIES, product};
pub use residues::{Factor, Residues};
pub use slot::{from_slots, slots};

/// The degrees of the ring, of the subring that holds the escrow, and of the subring that holds the
/// challenge.
pub const N: usize = 16_384;
pub const ESCROW: usize = 1_024;
pub const BASE: usize = 128;

#[cfg(test)]
mod tests;
