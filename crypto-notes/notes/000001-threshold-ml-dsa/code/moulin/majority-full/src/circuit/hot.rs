//! Turns the monomials in the seven top bits of a mask candidate into the one-hot cell bits of section 5.2 of
//! the signing layer.
//!
//! The input holds 128 values indexed by sets of bits: the value at index 0 is 1, and the value at a nonempty
//! set is the product of its bits. The output at index j is the bit that is 1 exactly when the seven bits
//! read j. It is the sum, over the sets S that contain j, of (-1)^(|S| - |j|) times the product of S. The map
//! is linear, so it applies to shares without any product.
use crate::dist::TOP_BITS;
use crate::field::Fp;

pub const SETS: usize = 1 << TOP_BITS;

/// Subtracts from each set that lacks `bit` the value of the same set with `bit`, which does the inversion
/// for one bit.
fn take_bit(values: &mut [Fp], bit: usize) {
    for set in 0..SETS {
        if set & bit == 0 {
            values[set] = values[set] - values[set | bit];
        }
    }
}

fn on_sets(values: &mut [Fp]) {
    for i in 0..TOP_BITS {
        take_bit(values, 1 << i);
    }
}

/// Applies the one-hot map in place to each full run of 128 values in `x`, and leaves a shorter tail
/// unchanged.
pub fn one_hot(x: &mut [Fp]) {
    for run in 0..x.len() / SETS {
        on_sets(&mut x[SETS * run..SETS * (run + 1)]);
    }
}
