//! Draws the query positions of an opening on the prover side, as in specs/aggregate-inner-proof.md,
//! section 9. It re-exports the shared items of `circuits::boolean::queries`, so one path reaches both sides.
pub use circuits::boolean::queries::*;

use crate::boolean::transcript::*;

/// Checks the grinding word, then draws the index words and returns the query positions of each set.
///
/// A `pow` of 0 skips the grinding check and draws no grinding word.
/// Panics if the grinding word has fewer than `pow` trailing zero bits.
pub fn draw_queries(tr: &mut impl Challenger, pow: u32, specs: &[QuerySpec]) -> Vec<Vec<usize>> {
    assert!(pow == 0 || tr.sponge().squeeze().trailing_zeros() >= pow, "the nonce meets the grinding");
    let w: Vec<u64> = (0..index_words(specs)).map(|_| tr.sponge().squeeze()).collect();
    query_positions(specs, &w)
}
