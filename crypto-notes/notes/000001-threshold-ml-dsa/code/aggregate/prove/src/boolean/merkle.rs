//! The prover's side of the binary Merkle trees of the inner hash (specs/aggregate-inner-proof.md, section
//! 9). It re-exports `circuits::boolean::merkle`, so that paths into this module reach the trusted items too.
//! It lays out a tree's levels word-sliced, builds them eight nodes at a time, and walks deduplicated
//! openings.
pub use circuits::boolean::merkle::*;

use crate::boolean::simd::*;

use rayon::prelude::*;

/// One level of digests, word-sliced: word `k` of node `i` lies at offset `off + k * len + i` of the storage.
#[derive(Clone, Copy, Debug)]
pub struct Level {
    /// The level's height; leaves have height 0.
    pub height: usize,
    /// The number of nodes in the level.
    pub len: usize,
    /// The offset of word 0 of node 0 in the tree's storage.
    pub off: usize,
}
/// Lays out the levels from height `h0` up to the root, starting at offset `off`.
/// Returns the levels and the offset after the last one; panics if an offset does not fit a `usize`.
pub fn layout(shape: Shape, h0: usize, mut off: usize) -> (Vec<Level>, usize) {
    let v = (h0..=shape.log_leaves)
        .map(|h| {
            // Checked: a `Shape` made from its fields may have `log_leaves` of 64 or more.
            let len = u32::try_from(shape.log_leaves - h)
                .ok()
                .and_then(|e| 1usize.checked_shl(e))
                .expect("merkle::layout: a level's length does not fit a usize");
            let l = Level { height: h, len, off };
            // Each level takes its words rounded up to a multiple of 8; a wrapped offset would misplace the
            // tree.
            off = off
                .checked_add(
                    DIG.checked_mul(len)
                        .and_then(|w| w.checked_next_multiple_of(8))
                        .expect("merkle::layout: the tree's offsets wrap (shape_fits refuses such a shape)"),
                )
                .expect("merkle::layout: the tree's offsets wrap (shape_fits refuses such a shape)");
            l
        })
        .collect();
    (v, off)
}
impl Level {
    /// Reads the digest of node `i`.
    pub fn get(&self, mem: &[u64], i: usize) -> Digest {
        crate::boolean::arr::from_fn(|k| mem[self.off + k * self.len + i])
    }
    /// Writes `d` as the digest of node `i`.
    pub fn set(&self, mem: &mut [u64], i: usize, d: Digest) {
        for k in 0..DIG {
            mem[self.off + k * self.len + i] = d[k];
        }
    }
}

/// Computes nodes `8 g` to `8 g + 7` of level `up` from their children `16 g` to `16 g + 15` of level `lo`.
///
/// # Safety
/// `lo` and `up` must pass `consecutive_in` for a slice of `mem`.
/// `mem` must be valid for reads and writes of every word of both levels.
/// `8 g + 8 <= up.len` must hold.
/// While the call runs, no other access may touch words `8 g` to `8 g + 7` of any digest word of `up`.
/// No other access may write the words of `lo` that the call reads.
#[inline(never)]
pub unsafe fn parents8(mem: *mut u64, lo: &Level, up: &Level, g: usize, level: Tag) {
    // SAFETY: the contract covers this block. Since `16 g + 16 <= 2 up.len = lo.len` and `8 g + 8 <= up.len`,
    // each load reads words inside `lo` and each store writes words inside `up`.
    unsafe {
        let ev = _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14);
        let od = _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15);
        // Splits sixteen children into the left (even) and right (odd) child of eight parents.
        let split = |a: V, b: V| (_mm512_permutex2var_epi64(a, ev, b), _mm512_permutex2var_epi64(a, od, b));
        let mut t = [zero(); 2 * DIG];
        for k in 0..DIG {
            let p = mem.add(lo.off + k * lo.len + 16 * g);
            let (a, b) = split(load(p), load(p.add(8)));
            t[k] = a;
            t[DIG + k] = b;
        }
        // Under SHA-512 the node indices within `up` enter each node's hash; the inner hash ignores them.
        let index = _mm512_add_epi64(splat(8 * g as u64), _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7));
        let d = nodes8(level, up.height, index, |j, k| t[j * DIG + k]);
        for k in 0..DIG {
            store(mem.add(up.off + k * up.len + 8 * g), d[k]);
        }
    }
}
/// True if `up` is one height above `lo`, `up.len` is a power of two and half of `lo.len`,
/// both levels lie inside `mem_len` words, and the two levels do not overlap.
fn consecutive_in(mem_len: usize, lo: &Level, up: &Level) -> bool {
    // Every sum and product is checked, since a build without overflow checks would wrap.
    let end = |l: &Level| l.len.checked_mul(DIG).and_then(|s| s.checked_add(l.off));
    let (Some(lo_end), Some(up_end)) = (end(lo), end(up)) else {
        return false;
    };
    up.height.wrapping_sub(lo.height) == 1
        && up.len.is_power_of_two()
        && up.len.checked_mul(2) == Some(lo.len)
        && lo_end <= mem_len
        && up_end <= mem_len
        && (up_end <= lo.off || up.off >= lo_end)
}
/// Builds `levels[from..]`, each from the level below it, hashing nodes under the tag `level`.
/// Panics unless each pair of consecutive levels from `levels[from - 1]` on passes `consecutive_in`.
pub(crate) fn build_up(mem: &mut [u64], levels: &[Level], from: usize, level: impl Into<Tag>) {
    let level = level.into();
    assert!(from >= 1 && from - 1 <= levels.len(), "from {from} for {} levels", levels.len());
    assert!(
        levels[from - 1..].windows(2).all(|w| consecutive_in(mem.len(), &w[0], &w[1])),
        "a level lies outside the tree's {} words or does not follow the one below",
        mem.len()
    );
    for w in levels[from - 1..].windows(2) {
        let (lo, up) = (&w[0], &w[1]);
        if up.len < 8 {
            for i in 0..up.len {
                let c = [lo.get(mem, 2 * i), lo.get(mem, 2 * i + 1)].concat();
                up.set(mem, i, node_at(level, up.height, i, &c));
            }
        } else {
            let p = SyncPtr(mem.as_mut_ptr());
            if up.len <= 256 {
                for g in 0..up.len / 8 {
                    // SAFETY: `lo` and `up` pass `consecutive_in` (asserted at entry) and `mem` is borrowed
                    // mutably; `g < up.len / 8` gives `8 g + 8 <= up.len`.
                    unsafe { parents8(p.get(), lo, up, g, level) }
                }
            } else {
                (0..up.len / 8)
                    .into_par_iter()
                    .with_min_len(16)
                    // SAFETY: as in the loop above; distinct `g` write disjoint words of `up`, which does not
                    // overlap `lo`.
                    .for_each(|g| unsafe { parents8(p.get(), lo, up, g, level) });
            }
        }
    }
}
/// Calls `f(height, index)` for each node that an opening of the sorted distinct leaves `known` sends.
/// These are the siblings that the leaves do not give, height by height from 0 and by rising index.
pub fn walk_dedup(shape: Shape, mut known: Vec<usize>, mut f: impl FnMut(usize, usize)) {
    for h in 0..shape.log_leaves {
        let mut next = Vec::with_capacity(known.len());
        let mut i = 0;
        while i < known.len() {
            // As `known` is sorted and distinct, both children of a parent lie next to each other.
            let p = known[i] >> 1;
            for idx in [2 * p, 2 * p + 1] {
                if i < known.len() && known[i] == idx { i += 1 } else { f(h, idx) }
            }
            next.push(p);
        }
        known = next;
    }
}
