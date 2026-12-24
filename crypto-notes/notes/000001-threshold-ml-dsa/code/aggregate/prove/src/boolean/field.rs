//! Field arithmetic for the prover of the Boolean half of the inner proof (specs/aggregate-inner-proof.md,
//! section 8). It re-exports the field types of the circuits crate, so that one path reaches both. It adds
//! batch inversion, which only the prover needs.
pub use circuits::boolean::field::*;

/// Inverts each entry of `v` in place, with one field inversion for the whole slice.
/// Every entry must be non-zero.
pub fn batch_inv(v: &mut [E]) {
    let mut pre = Vec::with_capacity(v.len());
    let mut acc = E::ONE;
    for x in v.iter() {
        pre.push(acc);
        acc *= *x;
    }
    // `acc` is the product of all entries, so one inversion serves the whole slice.
    let mut inv = acc.inv();
    // Walk back: at each step `inv` is the inverse of the product of the entries up to and including `x`.
    for (x, p) in v.iter_mut().zip(pre).rev() {
        let t = inv * *x;
        *x = inv * p;
        inv = t;
    }
}
