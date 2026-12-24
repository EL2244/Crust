//! The prover of the level of the cells (round R3 of aggregate-inner-proof.md section 6); its constants and
//! shared data are in the circuits crate, whose items are re-exported here.
pub use circuits::outer::exponent::cell::*;

use crate::outer::field::*;
use crate::outer::simd::*;
use rayon::prelude::*;

/// The prover of the level, on the kernels of exponent_sums.
pub mod fast;
/// The sumcheck rounds that the level sends.
pub mod sumcheck;

/// The 64 bit values of words at a word point: `bits[l]` = sum_w eq(pt, w) bit l of word w, with words past the
/// end zero.
pub fn word_bits(words: &[u64], pt: &[E]) -> Vec<E> {
    // The weights of a run of 512 words are those of the first 512 times one factor, and zero words add
    // nothing.
    let (low, high) = (crate::outer::bit_linear::BitSum::new(&pack(&eq_table(&pt[..9]))), eq_table(&pt[9..]));
    let s = words
        .par_chunks(512)
        .zip(high.par_iter())
        .filter(|(x, _)| x.iter().any(|w| *w != 0))
        .map(|(x, e)| {
            let mut w = [0u64; 512];
            w[..x.len()].copy_from_slice(x);
            let mut o = [E8::zero(); 8];
            low.apply(&w, &mut o);
            o.map(|o| o * E8::splat(*e))
        })
        .reduce(
            || [E8::zero(); 8],
            |mut a, b| {
                for i in 0..8 {
                    a[i] += b[i]
                }
                a
            },
        );
    unpack(&s)
}
