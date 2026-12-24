//! The weights of the statement, and the point of the claim on Tab (tree, section 2, steps 4 and 5).

use crate::Error;
use crate::field::E;
use crate::field::eq;
use crate::field::eq_at;
use crate::field::eq_table;
use alloc::vec::Vec;

/// The weights of eight words in a row.
fn low<const D: usize>(tau: &[E<D>]) -> [E<D>; 8] {
    let f = [E::ONE, tau[0], tau[1]];
    core::array::from_fn(|i| E::basis(i % D) * f[i / D])
}
/// The point that weighs the statement's words.
#[derive(Clone, Debug)]
pub struct StatementPoint<const D: usize> {
    pub tau: Vec<E<D>>,
    pub sl: usize,
}
impl<const D: usize> StatementPoint<D> {
    pub fn new(tau: Vec<E<D>>, sl: usize) -> Result<Self, Error> {
        if !(6..=30).contains(&sl) || tau.len() != sl - 1 {
            return Err(Error::Encoding);
        }
        Ok(Self { tau, sl })
    }
    /// T_st.
    pub fn t_st(&self, stmt: &[u64]) -> Result<E<D>, Error> {
        if stmt.len() > 1 << self.sl {
            return Err(Error::Encoding);
        }
        let lo = low(&self.tau);
        let hi = eq_table(&self.tau[2..], E::ONE);
        let mut acc = E::ZERO;
        for (j, block) in stmt.chunks(8).enumerate() {
            let mut s = E::ZERO;
            for (i, &w) in block.iter().enumerate() {
                s += lo[i].mul_k(w)
            }
            acc += s * hi[j];
        }
        Ok(acc)
    }
    /// The statement's weight at the logical point q.
    pub fn st(&self, q: &[E<D>], top: u64) -> Result<E<D>, Error> {
        let sl = self.sl;
        if q.len() < sl || top < 1u64 << sl {
            return Err(Error::Encoding);
        }
        let lo = low(&self.tau);
        let first: E<D> = (0..8).map(|i| lo[i] * eq_at(&q[..3], i)).sum();
        let block = (top - (1u64 << sl)) >> sl;
        let rest = &q[sl..];
        if rest.len() < 64 && block >> rest.len() != 0 {
            return Err(Error::Encoding);
        }
        Ok(first * eq(&self.tau[2..], &q[3..sl]) * eq_at(rest, block as usize))
    }
}
/// logical(p).
pub fn logical<const D: usize>(p: &[E<D>], lu: usize) -> Result<Vec<E<D>>, Error> {
    if lu + 6 > p.len() {
        return Err(Error::Encoding);
    }
    let mut q = Vec::with_capacity(p.len());
    q.extend_from_slice(&p[lu..lu + 6]);
    q.extend_from_slice(&p[..lu]);
    q.extend_from_slice(&p[lu + 6..]);
    Ok(q)
}
/// The point P.
pub fn fresh_point<const D: usize>(
    q: &[E<D>],
    mu_max: usize,
    rx: &[E<D>],
    m_max: usize,
    rs: [E<D>; 2],
    ty: &[bool],
) -> Result<Vec<E<D>>, Error> {
    if q.len() > mu_max || rx.len() > m_max {
        return Err(Error::Encoding);
    }
    let mut p = Vec::with_capacity(mu_max + m_max + 2 + ty.len());
    p.extend_from_slice(q);
    p.resize(mu_max, E::ZERO);
    p.extend_from_slice(rx);
    p.resize(mu_max + m_max, E::ZERO);
    p.extend_from_slice(&rs);
    p.extend(ty.iter().map(|&b| if b { E::ONE } else { E::ZERO }));
    Ok(p)
}
