//! The sumcheck over the rows (tree, section 2, step 3).

use crate::Check;
use crate::Error;
use crate::check;
use crate::field::E;
use crate::field::eq;
use crate::field::eq_at;
use crate::field::pow_point;
use crate::forms::level3::rounds::Rounds;
use alloc::vec::Vec;

/// The row point, the selector's point and T_rows.
#[derive(Clone, Debug)]
pub struct Rows<const D: usize> {
    pub rx: Vec<E<D>>,
    pub rs: [E<D>; 2],
    pub t_rc: E<D>,
}

/// The weight of a row inside its block of 32.
fn wl<const D: usize>(tau: &[E<D>], r: &[E<D>], t: E<D>) -> E<D> {
    (E::ONE + tau[4]) * (E::ONE + t) * eq(&tau[..4], r) + tau[4] * t
}

pub(crate) fn rows(tr: &mut Rounds, m: usize) -> Result<Rows<4>, Error> {
    if m < 5 {
        return Err(Error::Encoding);
    }
    let tau = pow_point(tr.chale(), m);
    let mut claim = E::ZERO;
    let mut rx = alloc::vec![E::ZERO; m];
    for k in (5..m).rev() {
        let u = tr.read_e()?;
        let h = tr.read_e()?;
        let r = tr.chale();
        claim = claim + r * (r + E::ONE) * h + (r + tau[k]) * u;
        rx[k] = r;
    }
    for k in (0..5).rev() {
        let c0 = tr.read_e()?;
        let c2 = tr.read_e()?;
        let c3 = tr.read_e()?;
        let r = tr.chale();
        let r2 = r.sq();
        claim = c0 + r * (claim + c2 + c3) + r2 * c2 + r2 * r * c3;
        rx[k] = r;
    }
    let va = tr.read_e()?;
    let vb = tr.read_e()?;
    let vc = tr.read_e()?;
    let found = wl(&tau, &rx[..4], rx[4]) * (va * vb + vc);
    check(found == claim, Check::Rows)?;
    let rs0 = tr.chale();
    let rs = [rs0, tr.chale()];
    let t_rc = eq_at(&rs, 0) * va + eq_at(&rs, 1) * vb + eq_at(&rs, 2) * vc;
    Ok(Rows { rx, rs, t_rc })
}
