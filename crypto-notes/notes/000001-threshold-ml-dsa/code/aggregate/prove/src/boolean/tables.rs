//! Tables of field elements, built and read on all threads. `mle` evaluates the extension of a table at a
//! point, as in the conventions of specs/aggregate-proof-system.md. `par_eq_table` builds the table of `eq`
//! at a point in parallel.
use crate::boolean::field::*;
use crate::boolean::simd::*;
use rayon::prelude::*;

/// Returns the eight elements of `x` in the order of memory.
#[inline(always)]
pub fn aos(x: E8) -> [E; 8] {
    let mut o = [E::ZERO; 8];
    // SAFETY: `o` holds eight elements, and `store_aos` writes exactly eight.
    unsafe { x.store_aos(o.as_mut_ptr()) }
    o
}
/// Returns the blocks `f(0)` to `f(n - 1)`, each of eight elements, as one vector built in parallel.
pub fn blocks(n: usize, f: impl Fn(usize) -> E8 + Sync) -> Vec<E> {
    let v: Vec<[E; 8]> = (0..n).into_par_iter().with_min_len(64).map(|k| aos(f(k))).collect();
    v.into_flattened()
}
/// Returns the extension of the table `v` at the point `p`: the sum over `j` of `eq(p, j) v_j`.
///
/// It panics unless `v` has `2^p.len()` entries.
pub fn mle(v: &[E], p: &[E]) -> E {
    assert_eq!(v.len(), 1 << p.len());
    if p.len() < 6 {
        return v.iter().zip(eq_table(p)).map(|(a, b)| *a * b).sum();
    }
    // The low six coordinates index a run of 64 entries, and the high ones pick the run.
    let lo: Vec<E8> = eq_table(&p[..6]).chunks(8).map(E8::load_aos).collect();
    let hi = par_eq_table(&p[6..]);
    let runs = v.par_chunks(64).zip(&hi).with_min_len(8);
    runs.map(|(x, h)| {
        let mut a = Acc8::new();
        for (x, e) in x.as_chunks::<8>().0.iter().zip(&lo) {
            a.add_prod(E8::load_aos(x), *e)
        }
        a.reduce().hsum() * *h
    })
    .sum()
}
/// Returns the same values as `eq_table(p)`, built in parallel for large points.
///
/// The low three coordinates fill the eight lanes of a block, and the rest give one factor a block.
pub fn par_eq_table(p: &[E]) -> Vec<E> {
    if p.len() < 6 {
        return eq_table(p);
    }
    let (lo, hi) = (E8::from_slice(&eq_table(&p[..3])), par_eq_table(&p[3..]));
    blocks(hi.len(), |k| lo.mul(E8::splat(hi[k])))
}
