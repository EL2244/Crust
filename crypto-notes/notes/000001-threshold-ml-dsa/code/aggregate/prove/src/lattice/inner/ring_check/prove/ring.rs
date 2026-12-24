//! The parts of the ring check's prover that depend on the ring form of the digest (two-layer-variants.md,
//! section 1).

use super::slots::spare_weight;
use super::*;

/// The factors of A_(i-1), a<16 - i>, b<16 - i> and b<11 - i> in A_i.
pub(super) struct Steps([Mat; 4]);
impl Steps {
    /// The factors in one half.
    pub(super) fn new<const M: u32>(p: &Powers<M>) -> Self {
        let (o, w, r) = (p.o(), p.w[1], p.r[1]);
        Self(map([w, r * o[0] - o[SPARE], r * o[SPARE], -(w * o[SPARE + DIGITS - 1])], mat))
    }
    /// A_0 to A_10 from the pair rows x of eight slots at r and the weights o. The weights are powers of wr,
    /// so wr A_(i-1) differs from A_i only in the parts that wrap or leave. A sum has at most 27 DF products
    /// below 2^46.
    pub(super) fn values<const M: u32>(&self, x: &[F8; 2 * SPARE], o: &[Mat], out: &mut [F8s]) {
        let mut s = F8::zero();
        for (x, o) in x.iter().zip(o) {
            s.add_mat(*x, o)
        }
        for (i, out) in out.iter_mut().enumerate() {
            if i > 0 {
                let terms = [s, x[SPARE - i], x[2 * SPARE - i], x[SPARE + DIGITS - i]];
                s = F8::zero();
                for (x, m) in terms.iter().zip(&self.0) {
                    s.add_mat(*x, m)
                }
            }
            s = canon::<M>(s);
            s.store(out)
        }
    }
}
/// The weight wc of pair row c. A part that wraps past 16 takes the factor Y, which is r here.
pub(super) fn pair_weight<const M: u32>(p: &Powers<M>, phi: &[G<M>], c: usize) -> G<M> {
    let (o, r) = (p.o(), p.r[1]);
    let wrapped =
        |k: usize, x: usize| if x < SPARE { spare_weight(o, k, x) } else { r * o[SPARE * k + x - SPARE] };
    (0..DIGITS).map(|i| phi[i] * wrapped(c / SPARE, c % SPARE + i)).sum()
}
