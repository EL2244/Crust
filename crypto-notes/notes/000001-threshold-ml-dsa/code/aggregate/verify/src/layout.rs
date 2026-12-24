//! The stack of a system's tables, and the test that a layout fits it (outer proof, section 6).

use crate::Check;
use crate::E;
use crate::Error;
use crate::Layout;
use crate::check;
use crate::table::terms::Terms;

/// A bound on the parameter sets that one key lists.
pub const MAX_KINDS: u64 = 256;

/// Whether the witness, the rows, the statement and the banks fit.
pub(crate) fn check_layout(l: &Layout, stack: Stack) -> Result<(), Error> {
    let ok = l.mu <= stack.mu_max
        && l.mu as u64 <= Layout::MAX_MU
        && sum_within(l.mi, 5, stack.m_max)
        && l.sl >= 6
        && l.sl <= l.mu
        && sum_within(l.lu, 6, l.mu)
        && l.nn <= l.nb
        && sum_within(l.nb, l.na, 1 << (l.mu - 6 - l.lu));
    check(ok, Check::Layout)
}
/// Whether a + b is at most "most", with no overflow.
fn sum_within(a: usize, b: usize, most: usize) -> bool {
    a <= most && b <= most - a
}

/// The coordinates of a point of Tab: MU for columns, MR for rows, two for the matrix and lty for the table.
#[derive(Clone, Copy, Debug)]
pub struct Stack {
    pub mu_max: usize,
    pub m_max: usize,
    pub lty: usize,
}

/// Tab at a point, by the plans if they answer and else by the term list.
#[cfg(all(target_arch = "x86_64", feature = "vector"))]
pub(crate) fn value_planned<const D: usize>(
    terms: &Terms<D>,
    plans: Option<&crate::fast::Plans<D>>,
    p: &[E<D>],
) -> Result<E<D>, Error> {
    match plans.and_then(|pl| pl.eval(p)) {
        Some(v) => Ok(v),
        None => terms.eval(p),
    }
}
/// Tab at a point, by the term list.
#[cfg(not(all(target_arch = "x86_64", feature = "vector")))]
pub(crate) fn value_planned<const D: usize>(
    terms: &Terms<D>,
    _plans: Option<&()>,
    p: &[E<D>],
) -> Result<E<D>, Error> {
    terms.eval(p)
}
