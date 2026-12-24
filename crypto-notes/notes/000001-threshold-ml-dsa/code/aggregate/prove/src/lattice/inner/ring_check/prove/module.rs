//! The parts of the ring check's prover that depend on the module form of the digest (extractable-digest.md,
//! section 4).

use super::*;
use crate::lattice::inner::module_digest::*;

/// The factors between the A_i, of which the module form has none.
pub(super) struct Steps;
impl Steps {
    /// The factors in one half.
    pub(super) fn new<const M: u32>(_: &Powers<M>) -> Self {
        Self
    }
    /// A_0 to A_10 from the entries x of eight slots' matrices at r and the weights o. A sum has at most TALL
    /// DF products below 2^46.
    pub(super) fn values<const M: u32>(&self, x: &[F8; ENTRIES], o: &[Mat], out: &mut [F8s]) {
        for (i, out) in out.iter_mut().enumerate() {
            let ((g, c), mut s) = (place(i), F8::zero());
            for (t, e) in (0..TALL).filter_map(|t| Some((t, element(g, t)?))) {
                s.add_mat(x[WIDTH * t + c], &o[e])
            }
            canon::<M>(s).store(out)
        }
    }
}
/// The weight wc of pair row c.
pub(super) fn pair_weight<const M: u32>(p: &Powers<M>, phi: &[G<M>], c: usize) -> G<M> {
    let (t, col) = (c / WIDTH, c % WIDTH);
    (0..GROUPS).filter_map(|g| Some(phi[digit(g, col)?] * p.o()[element(g, t)?])).sum()
}
