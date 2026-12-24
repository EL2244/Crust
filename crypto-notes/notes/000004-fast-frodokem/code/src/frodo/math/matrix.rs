//! The shape and the entries of the draft's matrices.

use super::super::params::ParamSet;
use super::super::params::Prg;
use super::super::spec::bits::*;
use super::super::spec::generate::*;
use super::super::spec::kernels::dot;
use super::super::spec::sample::*;
use super::super::spec::*;
use super::bits::lemma_sum_ext;
use super::sums::*;
use vstd::prelude::*;

verus! {

/// `c` has `n1` rows of `n2` entries.
pub(crate) open spec fn shaped(c: Matrix, n1: nat, n2: nat) -> bool {
    &&& c.len() == n1
    &&& forall|i: int| 0 <= i < n1 ==> (#[trigger] c[i]).len() == n2
}

/// The products of `n` and `nHat` that the draft writes.
pub(crate) proof fn lemma_dimensions(set: ParamSet)
    ensures
        ({
            let p = params(set);
            &&& p.n_hat == 8
            &&& p.n * p.n_hat == 8 * p.n
            &&& p.n_hat * p.n == 8 * p.n
            &&& p.n * 8 == 8 * p.n
            &&& p.n_hat * p.n_hat == 64
            &&& 2 * p.n_hat * p.n == 16 * p.n
            &&& 2 * p.n * p.n_hat == 16 * p.n
            &&& 16 * p.n_hat * p.n == 128 * p.n
            &&& 32 * p.n * p.n_hat == 256 * p.n
        }),
{
    let (n, h) = (params(set).n, params(set).n_hat);
    assert(n * h == 8 * n && h * n == 8 * n && h * h == 64 && 2 * h * n == 16 * n && 2 * n * h == 16 * n
        && 16 * h * n == 128 * n && 32 * n * h == 256 * n) by (nonlinear_arith)
        requires
            h == 8,
    ;
}

/// Matrices of one shape with the same entries are equal.
pub(crate) proof fn lemma_matrix_eq(a: Matrix, b: Matrix, n1: nat, n2: nat)
    requires
        shaped(a, n1, n2),
        shaped(b, n1, n2),
        forall|i: int, j: int| 0 <= i < n1 && 0 <= j < n2 ==> #[trigger] a[i][j] == b[i][j],
    ensures
        a == b,
{
    assert forall|i: int| 0 <= i < n1 implies #[trigger] a[i] == b[i] by {
        assert(a[i] =~= b[i]);
    }
    assert(a =~= b);
}

/// `C^T`.
pub(crate) proof fn lemma_transpose(c: Matrix, n1: nat, n2: nat)
    requires
        0 < n1,
        shaped(c, n1, n2),
    ensures
        shaped(transpose(c), n2, n1),
        forall|i: int, j: int| 0 <= i < n2 && 0 <= j < n1 ==> #[trigger] transpose(c)[i][j] == c[j][i],
{
    reveal(transpose);
}

/// `X + Y` and `X - Y`.
pub(crate) proof fn lemma_mat_add(p: Params, x: Matrix, y: Matrix, n1: nat, n2: nat)
    requires
        0 < n1,
        shaped(x, n1, n2),
    ensures
        shaped(mat_add(p, x, y), n1, n2),
        shaped(mat_sub(p, x, y), n1, n2),
        forall|i: int, j: int| 0 <= i < n1 && 0 <= j < n2 ==> #[trigger] mat_add(p, x, y)[i][j] == (x[i][j] + y[i][j]) % q(p),
        forall|i: int, j: int| 0 <= i < n1 && 0 <= j < n2 ==> #[trigger] mat_sub(p, x, y)[i][j] == (x[i][j] - y[i][j]) % q(p),
{
    reveal(mat_add);
    reveal(mat_sub);
}

/// Row `i` of `x`.
pub(crate) open spec fn row_of(x: Matrix, i: int) -> spec_fn(int) -> int {
    |k: int| x[i][k]
}

/// Column `j` of `y`.
pub(crate) open spec fn column_of(y: Matrix, j: int) -> spec_fn(int) -> int {
    |k: int| y[k][j]
}

/// `X Y`.
pub(crate) proof fn lemma_mat_mul(p: Params, x: Matrix, y: Matrix, n1: nat, n: nat, n2: nat)
    requires
        0 < n1,
        0 < n,
        shaped(x, n1, n),
        shaped(y, n, n2),
    ensures
        shaped(mat_mul(p, x, y), n1, n2),
        forall|i: int, j: int| 0 <= i < n1 && 0 <= j < n2
            ==> #[trigger] mat_mul(p, x, y)[i][j] == dot(n, row_of(x, i), column_of(y, j)) % q(p),
{
    reveal(mat_mul);
    assert forall|i: int, j: int| 0 <= i < n1 && 0 <= j < n2
        implies #[trigger] mat_mul(p, x, y)[i][j] == dot(n, row_of(x, i), column_of(y, j)) % q(p) by {
        let (r, c) = (row_of(x, i), column_of(y, j));
        lemma_sum_ext(n, |k: int| x[i][k] * y[k][j], |k: int| r(k) * c(k));
    }
}

/// An entry of `X Y` from vectors that agree with the row and the column modulo `q`.
pub(crate) proof fn lemma_mul_entry(
    p: Params,
    x: Matrix,
    y: Matrix,
    n1: nat,
    n: nat,
    n2: nat,
    i: int,
    j: int,
    f: spec_fn(int) -> int,
    g: spec_fn(int) -> int,
)
    requires
        0 < q(p),
        0 < n,
        shaped(x, n1, n),
        shaped(y, n, n2),
        0 <= i < n1,
        0 <= j < n2,
        forall|k: int| 0 <= k < n ==> x[i][k] % q(p) == #[trigger] f(k) % q(p),
        forall|k: int| 0 <= k < n ==> y[k][j] % q(p) == #[trigger] g(k) % q(p),
    ensures
        mat_mul(p, x, y)[i][j] == dot(n, f, g) % q(p),
{
    lemma_mat_mul(p, x, y, n1, n, n2);
    lemma_dot_cong(n, f, row_of(x, i), g, column_of(y, j), q(p));
}

/// A sample is at most `d` from zero.
pub(crate) proof fn lemma_sample_bound(p: Params, r: Bits)
    ensures
        -p.d <= sample(p, r) <= p.d,
{
    let t = sum(15, |k: int| r[k + 1] * vstd::arithmetic::power2::pow2(k as nat));
    lemma_sum_count(p.d, |i: int| if t > p.t_x[i] { 1int } else { 0int });
}

/// `SampleMatrix`.
pub(crate) proof fn lemma_sample_matrix(p: Params, r: Seq<Bits>, n1: nat, n2: nat)
    ensures
        shaped(sample_matrix(p, r, n1, n2), n1, n2),
        forall|i: int, j: int| 0 <= i < n1 && 0 <= j < n2
            ==> #[trigger] sample_matrix(p, r, n1, n2)[i][j] == sample(p, r[i * n2 + j]),
        forall|i: int, j: int| 0 <= i < n1 && 0 <= j < n2
            ==> -p.d <= #[trigger] sample_matrix(p, r, n1, n2)[i][j] <= p.d,
{
    reveal(sample_matrix);
    assert forall|i: int, j: int| 0 <= i < n1 && 0 <= j < n2
        implies -p.d <= #[trigger] sample_matrix(p, r, n1, n2)[i][j] <= p.d by {
        lemma_sample_bound(p, r[i * n2 + j]);
    }
}

/// `Gen` gives `n` rows of `n`.
pub(crate) proof fn lemma_generate_shape(p: Params, seed_a: Seq<u8>)
    ensures
        shaped(generate(p, seed_a), p.n, p.n),
{
    reveal(generate);
    match p.prg {
        Prg::Aes => {},
        Prg::Shake => {},
    }
}

} // verus!
