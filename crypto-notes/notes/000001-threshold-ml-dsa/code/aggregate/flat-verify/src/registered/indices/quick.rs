//! The sums over set indices on eight lanes, which need no table of all indices.
use crate::fields8::F8;
use crate::fields8::Fp8;
use crate::fp::Fp;
use crate::fq::F;
use crate::words::Words;
use alloc::vec::Vec;
use core::array::from_fn;

/// The sum over slots j of eq(slot, j) eq(index, i_j), as products of three factors, eight to an entry.
///
/// `indices` lists i_j for each slot j, and `table` gives the table of eq at a point, eight to an entry.
/// Both points have n coordinates, and n lies from 5 to 15. The indices rise and lie below 2^n.
///
/// Indices and slots are cut into blocks of 2^b. The low bits of an index and of its slot name an entry in a table
/// of 4^b products, so an index costs one addition. A run of indices that share both blocks sums its entries. That
/// sum is the first factor, below 2^b times the prime. The weights of the two blocks are the other factors. There are
/// at most twice 2^(n - b) runs. With b near n / 3, the table and the runs cost about the same.
pub(super) fn products<W: Words, T: Copy, const D: usize>(
    slot: &[T],
    index: &[T],
    indices: &[usize],
    table: impl Fn(&[T]) -> Vec<[W; D]>,
) -> Vec<[[W; D]; 3]> {
    // Unpack the lanes, so that each entry of the table is one value.
    let table = |point: &[T]| -> Vec<[u64; D]> {
        let eight = |x: [W; D]| {
            let x = x.map(W::words);
            from_fn::<_, 8, _>(|k| from_fn(|t| x[t][k]))
        };
        table(point).into_iter().flat_map(eight).collect()
    };
    let b = index.len().div_ceil(3);
    let low = (1 << b) - 1;
    let pairs = table(&[&index[..b], &slot[..b]].concat());
    let (index, slot) = (table(&index[b..]), table(&slot[b..]));
    let (mut runs, mut j) = (Vec::new(), 0);
    for block in indices.chunk_by(|x, y| x >> b == y >> b) {
        // A block of indices splits where its slots cross into the next block of slots.
        let (first, second) = block.split_at(block.len().min(low + 1 - (j & low)));
        for run in [first, second].into_iter().filter(|run| !run.is_empty()) {
            let mut sum = [0; D];
            for (i, j) in run.iter().zip(j & low..) {
                for (x, y) in sum.iter_mut().zip(pairs[i & low | j << b]) {
                    *x += y
                }
            }
            runs.push([sum, slot[j >> b], index[run[0] >> b]]);
            j += run.len()
        }
    }
    // Zero runs fill the last group of eight lanes.
    runs.resize(runs.len().next_multiple_of(8), [[0; D]; 3]);
    let lanes = |x: &[[[u64; D]; 3]; 8], f: usize| from_fn(|t| W::load(&from_fn(|k| x[k][f][t])));
    let eight = |x| from_fn(|f| lanes(x, f));
    runs.as_chunks().0.iter().map(eight).collect()
}

/// The sum over slots j of eq(slot, j) eq(index, i_j) over F: the weights of the slots, moved to their indices.
pub fn ring<W: Words>(slot: &[F], index: &[F], indices: &[usize]) -> F {
    let table = |p: &[F]| F8::<W>::eq_table(p, 1 << (p.len() - 3));
    let table = |p: &[F]| table(p).into_iter().map(|x| x.0).collect();
    let add = |sum: F8<W>, [a, b, c]: [_; 3]| sum.add_product(&F8(a).loose().mul(&F8(b)), &F8(c));
    let products = products(slot, index, indices, table);
    products.into_iter().fold(F8::zero(), add).total()
}

/// The same sum over F'.
pub fn digest<W: Words>(slot: &[Fp], index: &[Fp], indices: &[usize]) -> Fp {
    let table = |p: &[Fp]| Fp8::<W>::eq_table(p, 1 << (p.len() - 3));
    let table = |p: &[Fp]| table(p).into_iter().map(|x| x.0).collect();
    let add = |sum: Fp8<W>, [a, b, c]: [_; 3]| sum.plus(Fp8(a).sum().loose().mul(&Fp8(b)).mul(&Fp8(c)));
    let products = products(slot, index, indices, table);
    products.into_iter().fold(Fp8::zero(), add).total()
}
