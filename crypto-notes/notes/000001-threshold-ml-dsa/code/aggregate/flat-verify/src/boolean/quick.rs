//! The sums of the Boolean half over long tables, eight elements at a time.
use crate::e::E;
#[cfg(not(feature = "gf192"))]
use crate::e::dot;
#[cfg(not(feature = "gf192"))]
use crate::e::eq_table;
use crate::lanes::Best;
use crate::lanes::Lanes;
use alloc::vec;
use alloc::vec::Vec;
use core::array::from_fn;

/// The table `Cr_p`: entry d is the sum over b of eq(p, b) `s[(b + d) mod 64]`.
pub fn correlate(p: &[E], s: &[E]) -> Vec<E> {
    // The table stands twice in a row, so that a shifted run of eight needs no wrap.
    let mut t = [s, s].concat();
    for (k, x) in p.iter().enumerate().rev() {
        let mut next = [E::ZERO; 64];
        for (i, out) in next.as_chunks_mut().0.iter_mut().enumerate() {
            let [a, b] = [8 * i, 8 * i + (1 << k)].map(|at| Best::load(&from_fn(|j| t[at + j])));
            a.add(b).mul(Best::splat(*x)).add(a).store(out)
        }
        t = [next, next].concat()
    }
    t.truncate(64);
    t
}
/// Computes link 1's value, the sum over slots j of eq(cs, j) times the sum over i < 8 of eq(cw, i) mu_j`[i]`.
///
/// The 16 words from `MU_AT` hold mu in words 0 to 7 of each signer's slot, and words 8 to 15 are zero.
#[cfg(not(feature = "gf192"))]
pub fn mu_value(mu: &[[u8; 64]], slot: &[E], word: &[E]) -> E {
    // Lane w accumulates word w of each mu_j times eq(cs, j), and one reduction follows the loop.
    let mut sum = Best::empty_k();
    for (mu, weight) in mu.iter().zip(eq_table(slot)) {
        let words = mu.as_chunks::<8>().0;
        Best::add_prod_k(&mut sum, Best::splat(weight), &from_fn(|w| u64::from_le_bytes(words[w])))
    }
    let mut words = [E::ZERO; 8];
    Best::reduce_k(sum).store(&mut words);
    dot(&words, &eq_table(word))
}
/// Returns the extension at `point` of the 0/1 table that `diagram` holds.
pub fn extension(diagram: &[u8], point: &[E]) -> E {
    let mut words = diagram.as_chunks::<4>().0.iter().map(|b| u32::from_le_bytes(*b) as usize);
    let mut next = || words.next().unwrap_or(0);
    let levels: Vec<(usize, usize)> = (0..next()).map(|_| (next(), next())).collect();
    let root = next();
    let nodes: usize = levels.iter().map(|l| l.1).sum();
    let mut children = diagram[diagram.len() - 8 * nodes..].as_chunks::<8>().0;
    // Values 0 and 1 are the constants. Eight spare values take the writes past a level's end,
    // and the next level overwrites them.
    let (mut values, mut at) = (vec![E::ZERO; nodes + 10], 2);
    values[1] = E::ONE;
    for (coordinate, nodes) in levels {
        let (x, level) = (Best::splat(point[coordinate]), children.split_off(..nodes).unwrap_or_default());
        // Eight nodes at a time: each value is low + x (low + high).
        for eight in level.chunks(8) {
            let (known, out) = values.split_at_mut(at);
            let child = |k: usize, side: usize| {
                let b = eight.get(k).map_or([0; 4], |b| from_fn(|i| b[4 * side + i]));
                known.get(u32::from_le_bytes(b) as usize).unwrap_or(&E::ZERO)
            };
            let (low, high) = (Best::pick(from_fn(|k| child(k, 0))), Best::pick(from_fn(|k| child(k, 1))));
            if let Some(out) = out.first_chunk_mut() {
                low.add(high).mul(x).add(low).store(out)
            }
            at += eight.len()
        }
    }
    values[root]
}

#[cfg(test)]
mod tests;
