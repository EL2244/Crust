//! The homomorphic engine of Graupel: BGV encryption, and one fixed circuit that expands an encrypted seed
//! into the secret inputs of ML-DSA signing attempts.
//!
//! Every party runs this engine by itself on public values and gets the same words. So a ciphertext needs no
//! proof of its form, and no party decrypts a ciphertext that another one made.
//!
//! # Rings and keys
//!
//! The main ring is Z[X, ζ5, ζ7, ζ11] with X^256 = -1, of degree 61,440. Its key sk is never opened, and
//! no party keeps sk or a share of it once key generation ends. Plaintexts live modulo π or π^4, for a
//! prime π of norm p = 769 in the real subring of Z[ζ5]. This gives 15,360 slots over the field of p^2
//! elements. Outputs are switched to the *opening key* ok, which lies in the small ring Z[X, ζ7, ζ11] of
//! degree 15,360, modulo a product Q of six primes. The parties hold shares of ok.
//!
//! # One block
//!
//! A [table] holds the evaluation keys and encryptions of the seed, of the conjugate s* = s(X^-1) of the
//! ML-DSA key s = (s1, s2), and of the rounded autocorrelation Γ of s. [Evaluator::evaluate] takes public
//! vectors and gives a [Block] of seven attempts:
//!
//! 1. *Inner products.* Each slot takes eight inner products modulo p of a secret vector with public vectors.
//! 2. *Step maps.* Polynomials modulo p send six of these residues to the numbers of their cells in two step
//!    maps, and two to a pair of signs each.
//! 3. *Lift.* Other polynomials take each cell number to the value of its map modulo p^4, and lift each sign
//!    to p^4.
//! 4. *Mixer.* A matrix with entries 1 and -1 and orthogonal rows mixes 20,480 sums of such values. The signs
//!    follow, which gives the near-Gaussian nonces x.
//! 5. *Coefficients.* A linear map moves x from slots to coefficients of X. Products with s* give u = x s*.
//! 6. *Noise and mask.* Two squares of near-normal sums and a smoothing sum give the exponential noise E.
//!    Spare signs give the twelve bits of a mask r, and the one-hot form of its top five bits.
//! 7. *Extraction.* All outputs are switched to ok. Traces cut u and the one-hot vectors into 16 strands
//!    each, so that an inner product with a public vector needs no further key. [Evaluator::load] cuts Γ.
//!
//! Given the challenge, [Evaluator::statistic] encrypts θ + E + r less E's offset and [MASK_OFFSET], which
//! callers add. θ is the rejection test's scaled log-ratio. [Evaluator::reject_bit] encrypts the reject bit.
//! The [lock] multiplies such ciphertexts by secret lock keys under GSW encryption. Shares of ok go to
//! [nonce] (which [Evaluator::nonce_shares] calls) and [opening::Ring].
//!
//! # Noise certificate
//!
//! Each ciphertext of steps 1 to 6 carries a bound on its noise at each complex embedding. The bound is
//! computed from public values alone, and holds for all keys and errors within fixed norms. It is a
//! deterministic function of the table and the vectors, bit for bit, so all parties reach the same verdict on
//! a block. [Block::bounds] gives the bounds before the traces of step 7, which add noise of a fixed worst
//! case.
//!
//! The module [sample] gives read-outs as public linear maps of ok. The [model] computes the same plaintexts
//! in the clear, and the [dealer] encrypts the rows of the main ring and of the lock under given secrets. The module
//! [adjoint] reads the rows' errors as public linear functions of the secrets, for key generation.
#![allow(clippy::new_without_default, rustdoc::broken_intra_doc_links)]

pub mod adjoint;
mod bgv;
mod cache;
mod circuit;
pub mod dealer;
mod evaluator;
mod extract;
mod generator;
mod kernel;
mod keys;
pub mod lock;
mod memory;
pub mod model;
mod noise;
pub mod nonce;
pub mod opening;
mod parallel;
mod plaintext;
mod readout;
pub mod sample;
pub mod table;
#[cfg(test)]
mod testing;
mod weights;

pub use circuit::{DERIVED_ROWS, OUTPUTS, SEED_ROWS, STEPS, STREAM_LEN, STREAMS};
pub use evaluator::{Attempt, Block, Bounds, Evaluator, MASK_CELLS};
pub use generator::{ATTEMPTS, MASK_OFFSET, NONCE_SCALE, POLYS, PRODUCT_WEIGHT, RATIO};
#[doc(hidden)]
pub use noise::probe as certificate_probe;
pub use plaintext::{DEGREE, P, P4};

/// The kernel of public work for this build and processor: avx512, avx2 or portable. The [dealer] takes avx2 in
/// place of avx512, and the calls that signing makes on shares of ok run on the portable kernel whatever this says.
pub fn kernel_name() -> &'static str {
    match kernel::Instructions::best() {
        kernel::Instructions::Avx512 => "avx512",
        kernel::Instructions::Avx2 => "avx2",
        kernel::Instructions::Portable => "portable",
    }
}
