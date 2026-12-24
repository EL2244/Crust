//! The parts of the outer proof's weight w0 that lie over E_2 (aggregate-proof-system.md, section 7, step 7): the ring
//! switch and the statement.
use super::bit_linear::LinMap;
use super::layout::Layout;
use crate::outer::field::E;
use crate::outer::field::eq_table;
use crate::outer::simd::E8;
use crate::outer::simd::pack;
use rayon::prelude::*;

/// The draws of delta: one for each bit of the index of a conjugate.
pub const SWITCH_COINS: usize = 6;
/// Low coordinates of a point whose table one task keeps in cache.
const LOW: usize = 9;

/// Writes sum_(i<64) eq(delta, i) eq(frob^i(rp), .). Frobenius fixes bits, so this is one map, linear over GF(2), of
/// eq(rp, .).
pub fn switch(rp: &[E], delta: &[E], out: &mut [E8]) {
    assert!(rp.len() >= 5 && out.len() << 3 == 1 << rp.len() && delta.len() == SWITCH_COINS);
    let coins = eq_table(delta);
    let map = LinMap::new(|mut x| {
        let mut s = E8::zero();
        for &c in &coins {
            s += x * E8::splat(c);
            x = x.sq()
        }
        s
    });
    let (low, high) = rp.split_at(rp.len().min(LOW));
    let (low, high) = (pack(&eq_table(low)), eq_table(high));
    out.par_chunks_mut(low.len()).zip(&high).for_each(|(o, &h)| {
        for (j, o) in o.as_chunks_mut::<4>().0.iter_mut().enumerate() {
            o.copy_from_slice(&map.apply_n::<4>(core::array::from_fn(|t| low[4 * j + t] * E8::splat(h))))
        }
    });
}
/// Adds m eq(ts, i) at the address of each word i of the statement's region.
pub fn add_statement(lay: &Layout, ts: &[E], m: E, out: &mut [E8]) {
    assert_eq!(ts.len(), lay.sl);
    for (i, e) in eq_table(ts).into_iter().enumerate() {
        let y = lay.phys(lay.stmt(i));
        let sum = out[y / 8].get(y % 8) + m * e;
        out[y / 8].set(y % 8, sum)
    }
}
