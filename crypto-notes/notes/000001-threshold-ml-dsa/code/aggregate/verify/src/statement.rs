//! The words of a statement (scheme, section 8).

pub(crate) mod build;
use crate::Check;
use crate::Error;
use crate::check;
use crate::field::E;
use alloc::vec::Vec;

/// The accumulator of a statement, and the payload after it.
#[derive(Clone, Debug)]
pub struct Statement<'a, const D: usize> {
    /// The point and the value.
    pub acc: Option<(Vec<E<D>>, E<D>)>,
    pub payload: &'a [u64],
}

/// Reads the accumulator, whose coordinates stand from the highest down, and tests the padding.
pub fn parse_statement<const D: usize>(
    stmt: &[u64],
    hw: usize,
    acc_coords: Option<usize>,
    sl: usize,
) -> Result<Statement<'_, D>, Error> {
    if sl > 30 || stmt.len() > 1 << sl || stmt.len() < 2 + 3 * hw {
        return Err(Error::Encoding);
    }
    check(stmt[0] == 1, Check::Statement)?;
    let mut at = 2 + 3 * hw;
    let acc = match acc_coords {
        None => None,
        Some(n) => {
            if n > stmt.len() {
                return Err(Error::Encoding);
            }
            let per = 16 / D;
            let total = n + 1;
            let start = at.div_ceil(16) * 16;
            let blocks = total.div_ceil(per);
            let in_last = total - per * (blocks - 1);
            let end = start + 16 * (blocks - 1) + D * in_last;
            if end > stmt.len() {
                return Err(Error::Encoding);
            }
            let mut padded = zeros(&stmt[at..start]);
            for b in 0..blocks - 1 {
                padded &= zeros(&stmt[start + 16 * b + D * per..start + 16 * (b + 1)])
            }
            check(padded, Check::AccumulatorPadding)?;
            at = end;
            let mut point = Vec::with_capacity(n);
            for k in 0..n {
                point.push(element(stmt, start, n - 1 - k))
            }
            Some((point, element(stmt, start, n)))
        }
    };
    Ok(Statement { acc, payload: &stmt[at..] })
}
fn zeros(w: &[u64]) -> bool {
    w.iter().all(|&x| x == 0)
}
/// Element i of an accumulator that begins at word "start".
fn element<const D: usize>(stmt: &[u64], start: usize, i: usize) -> E<D> {
    let per = 16 / D;
    let at = start + 16 * (i / per) + D * (i % per);
    E::join(&stmt[at..at + D])
}
