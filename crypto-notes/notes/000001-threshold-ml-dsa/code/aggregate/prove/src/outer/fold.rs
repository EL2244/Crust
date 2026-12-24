//! The prover's side of the fold of claims; its trusted side is in the circuits crate, whose items are
//! re-exported here.
pub use circuits::outer::fold::*;

use super::layout::Stack;

use super::system::Claim;

use crate::outer::field::*;

/// The claims' points with the constants at the fixed coordinates, and whether they held them already.
pub(crate) fn points_at(st: &Stack, claims: &[Claim<E>], fixed: Fixed) -> (Vec<Vec<E>>, bool) {
    let set = |x: &Claim<E>| (0..st.vars()).map(|k| fixed.at(st, k).map_or(x.0[k], E::from_k)).collect();
    let pts: Vec<Vec<E>> = claims.iter().map(set).collect();
    let held = pts.iter().zip(claims).all(|(p, x)| *p == x.0);
    (pts, held)
}
