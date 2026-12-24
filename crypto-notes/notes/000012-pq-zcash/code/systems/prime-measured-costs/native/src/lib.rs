//! The work that the prime design does outside proofs: epoch trees, the validator's hashing and
//! window, and the prover's random bytes.

#[cfg(not(any(doctest, all(target_feature = "avx512bw", target_feature = "avx512vl", target_feature = "rdseed"))))]
compile_error!("this crate needs AVX-512 and RDSEED");

pub mod arena;
pub mod epoch;
pub mod hedge;
pub mod keccak;
pub mod lanes;
pub mod names;
pub mod prime_tree;
pub mod recursive_tree;
pub mod sort;
pub mod stream;
pub mod sync_step;
pub mod test_words;
pub mod traffic;
pub mod validator;
pub mod window;

/// A word of 32 bytes, as four little-endian limbs.
pub type Word = [u64; 4];
