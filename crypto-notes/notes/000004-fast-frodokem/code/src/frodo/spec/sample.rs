//! Sections 6.5 and 6.6: sampling from the error distribution.

use super::bits::*;
use super::*;

verus! {

/// `Sample(r)`.
pub(crate) open spec fn sample(p: Params, r: Bits) -> int {
    let t = sum(15, |k: int| r[k + 1] * pow2(k as nat));
    let e = sum(p.d, |i: int| if t > p.t_x[i] { 1int } else { 0int });
    if r[0] == 0 { e } else { -e }
}

/// `SampleMatrix((r^(0), ..., r^(n1 * n2 - 1)), n1, n2)`.
#[verifier::opaque]
pub(crate) open spec fn sample_matrix(p: Params, r: Seq<Bits>, n1: nat, n2: nat) -> Matrix {
    matrix(n1, n2, |i: int, j: int| sample(p, r[i * n2 + j]))
}

/// Every entry of the `nHat * n` matrix `c` is in `S_X = {-d, ..., d}`.
#[verifier::opaque]
pub(crate) open spec fn in_support(p: Params, c: Matrix) -> bool {
    forall|i: int, j: int| 0 <= i < p.n_hat && 0 <= j < p.n ==> -p.d <= #[trigger] c[i][j] <= p.d
}

} // verus!
