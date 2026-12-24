//! Sums over a slot's words, one value a slot, that the zerocheck's slot rounds use to move carried claims.
//! `row_sums` and `product_sums` serve a link's claim, and `word_sums` serves the sample of the slot oracle
//! O1. See specs/aggregate-inner-proof.md, section 8.
use crate::boolean::circuit::Witness;
use crate::boolean::field::*;
use crate::boolean::simd::*;
use crate::boolean::tail::Tail;
use rayon::prelude::*;

/// For each slot, sums the weight `m[64 j + s]` times bit `s` of word `base + j` of that slot.
///
/// Panics unless `w` fits its shape and the words `base..base + m.len() / 64` lie in its words.
pub(crate) fn row_sums(w: &Witness, t: &Tail, base: usize, m: &[E]) -> Vec<E> {
    crate::boolean::shape::assert_fits(w);
    t.assert_of(w);
    assert!(
        base.checked_add(m.len() / 64).is_some_and(|e| e <= 1 << w.log_words),
        "a link's words {base} .. {base} + {} lie outside the witness's 2^{} words",
        m.len() / 64,
        w.log_words
    );
    const TILE: usize = 16;
    const P: usize = E::BYTES;
    let words: Vec<usize> = (0..m.len() / 64)
        .into_par_iter()
        .with_min_len(256)
        .filter(|j| m[64 * j..64 * j + 64].iter().any(|e| !e.is_zero()))
        .collect();
    let mats: Vec<[[u64; P]; 8]> = words
        .par_iter()
        .map(|j| {
            crate::boolean::arr::from_fn(|b| {
                gfni_matrices_e(m[64 * j + 8 * b..64 * j + 8 * b + 8].try_into().unwrap())
            })
        })
        .collect();
    let mut out = vec![E::ZERO; 1 << w.n];
    let (n, tail, zt) = (1usize << w.n, t.tail(), t.zero_tail());
    let per = if tail < n && !zt {
        1
    } else {
        ((1usize << (w.n - 6)) / (2 * rayon::current_num_threads())).clamp(1, 8)
    };
    out.par_chunks_mut(64 * per)
        .enumerate()
        .filter(|(x, _)| x * 64 * per < tail || (!zt && (x + 1) * 64 * per == n))
        .for_each(|(x, o)| {
            let mut acc = vec![[zero(); P]; o.len() / 64];
            for (js, ms) in words.chunks(TILE).zip(mats.chunks(TILE)) {
                for (b, a) in acc.iter_mut().enumerate() {
                    let i0 = (x * per + b) * 64;
                    let mut r = *a;
                    for (j, mt) in js.iter().zip(ms) {
                        // SAFETY: `i0 + 64` is at most `2^n`, since `o` is a chunk of `out`, which has `2^n`
                        // entries. `base + j` is below `2^log_words` by the assert at entry. The data holds
                        // `2^(n + log_words)` words by `assert_fits`.
                        let p = unsafe { w.data.as_ptr().add(((base + j) << w.n) + i0) };
                        // SAFETY: `p` starts 64 words of one word's slots, and `8 g + 8` is at most 64 for
                        // `g < 8`.
                        let pl =
                            words_to_planes(crate::boolean::arr::from_fn(|g| unsafe { load(p.add(8 * g)) }));
                        for s in (0..8).step_by(2) {
                            for q in 0..P {
                                r[q] = xor3(r[q], affine(pl[s], mt[s][q]), affine(pl[s + 1], mt[s + 1][q]));
                            }
                        }
                    }
                    *a = r;
                }
            }
            for (b, a) in acc.iter().enumerate() {
                for (g, e) in planes_to_e8(a).iter().enumerate() {
                    o[64 * b + 8 * g..][..8].copy_from_slice(&e.to_array());
                }
            }
        });
    // A uniform tail repeats its last value; a zero tail stays zero.
    if tail < n && !zt {
        let v = out[n - 1];
        out[tail..n - 64].fill(v);
    }
    out
}
/// Computes `row_sums` for the weights `words[j] * bits[s]` on bit `s` of word `base + j`.
///
/// Each task takes a run of words and builds their matrices itself. Panics unless `bits` has 64 entries
/// and the words lie in the witness.
pub(crate) fn product_sums(w: &Witness, t: &Tail, base: usize, words: &[E], bits: &[E]) -> Vec<E> {
    const P: usize = E::BYTES;
    crate::boolean::shape::assert_fits(w);
    t.assert_of(w);
    assert!(bits.len() == 64 && base.checked_add(words.len()).is_some_and(|e| e <= 1 << w.log_words));
    let (n, tail) = (1usize << w.n, t.tail());
    let last = t.pad().filter(|_| !t.zero_tail()).map(|x| x.1);
    let batches: Vec<usize> = (0..tail / 64).chain(last).collect();
    let bits: [E8; 8] = crate::boolean::arr::from_fn(|g| {
        let x: [E; 8] = crate::boolean::arr::from_fn(|k| bits[8 * g + 7 - k]);
        E8::from_slice(&x)
    });
    let none = || vec![[zero(); P]; batches.len()];
    let one = |mut acc: Vec<[V; P]>, (j, by): (usize, &E)| {
        let mats = bits.map(|x| matrices_rev(x.mul(E8::splat(*by))));
        // SAFETY: `transmute` checks that the sizes match, the source holds plain words with no padding,
        // and every bit pattern is a valid `u64`.
        let mats: [[u64; P]; 8] = unsafe { core::mem::transmute(mats) };
        for (a, b) in acc.iter_mut().zip(&batches) {
            let col = &w.col(base + j)[64 * b..64 * b + 64];
            // SAFETY: `col` has 64 words, and `8 g + 8` is at most 64 for `g < 8`.
            let pl =
                words_to_planes(crate::boolean::arr::from_fn(|g| unsafe { load(col.as_ptr().add(8 * g)) }));
            for q in 0..P {
                let f = |s: usize| affine(pl[s], mats[s][q]);
                a[q] = xor3(xor3(xor3(xor3(a[q], f(0), f(1)), f(2), f(3)), f(4), f(5)), f(6), f(7))
            }
        }
        acc
    };
    let live: Vec<(usize, &E)> = words.iter().enumerate().filter(|x| !x.1.is_zero()).collect();
    let add = |mut a: Vec<[V; P]>, b: Vec<[V; P]>| {
        a.as_flattened_mut().iter_mut().zip(b.as_flattened()).for_each(|(x, y)| *x = xor(*x, *y));
        a
    };
    let sums = live.into_par_iter().with_min_len(16).fold(none, one).reduce(none, add);
    let mut out = vec![E::ZERO; n];
    for (a, b) in sums.iter().zip(&batches) {
        out[64 * b..].chunks_mut(8).zip(planes_to_e8(a)).for_each(|(o, e)| o.copy_from_slice(&e.to_array()))
    }
    // A uniform tail repeats its last value.
    if last.is_some() {
        let v = out[n - 1];
        out[tail..n - 64].fill(v);
    }
    out
}
/// For each slot, sums `a[j]` times word `j` of that slot, read in K, over the words `j` in `ranges`.
///
/// Panics unless `w` fits its shape and every range lies in its words.
pub(crate) fn word_sums(w: &Witness, t: &Tail, ranges: &[(usize, usize)], a: &[E]) -> Vec<E> {
    crate::boolean::shape::assert_fits(w);
    t.assert_of(w);
    assert!(
        ranges.iter().all(|&(s, e)| s <= e && e <= 1 << w.log_words),
        "a range lies outside the witness's 2^{} words",
        w.log_words
    );
    // The count of words before each range, and of all words.
    let (mut before, mut words) = (vec![], 0);
    for r in ranges {
        before.push(words);
        words += r.1 - r.0;
    }
    let n = 1usize << w.n;
    let (tail, zt) = (t.tail().min(n), t.zero_tail());
    // A task covers `per` slots and one part of the words; the parts are summed afterwards.
    let per = if tail < n && !zt { 64 } else { n.min(512) };
    let blocks: Vec<usize> = if zt {
        (0..tail.div_ceil(per)).collect()
    } else if tail < n {
        (0..tail / per).chain([n / per - 1]).collect()
    } else {
        (0..n / per).collect()
    };
    let parts = (4 * rayon::current_num_threads()).div_ceil(blocks.len()).clamp(1, 64);
    let step = words.div_ceil(parts).max(1);
    let res: Vec<Vec<E8>> = (0..blocks.len() * parts)
        .into_par_iter()
        .map(|x| {
            let (blk, part) = (blocks[x / parts], x % parts);
            // Groups of eight slots from the zero tail on sum to zero, so they get no accumulator.
            let mut acc = vec![Acc3::zero(); t.zero_from().saturating_sub(blk * per).min(per).div_ceil(8)];
            let from = before.partition_point(|x| *x <= part * step).saturating_sub(1);
            let skip = part * step - before.get(from).unwrap_or(&0);
            let my: Vec<usize> = ranges[from..].iter().flat_map(|r| r.0..r.1).skip(skip).take(step).collect();
            // SAFETY: each `j` lies in a range below `2^log_words`, by the assert at entry. Every block in
            // `blocks` ends at or below `2^n`, so `blk * per + per` is at most `2^n`. The data holds
            // `2^(n + log_words)` words by `assert_fits`.
            let at = |j: usize| unsafe { w.data.as_ptr().add((j << w.n) + blk * per) };
            for (c, q) in my.chunks(4).enumerate() {
                let p: [*const u64; 4] = crate::boolean::arr::from_fn(|x| at(q[x.min(q.len() - 1)]));
                let nx: [*const u64; 4] =
                    crate::boolean::arr::from_fn(|x| at(my[(4 * c + 4 + x).min(my.len() - 1)]));
                let k: [E8; 4] =
                    crate::boolean::arr::from_fn(
                        |x| {
                            if x < q.len() { E8::splat(a[q[x]]) } else { E8::zero() }
                        },
                    );
                for (g, ac) in acc.iter_mut().enumerate() {
                    // SAFETY: `acc` has at most `per / 8` entries and `per` is a multiple of 8, so `8 g + 8`
                    // is at most `per`. Each load and prefetch therefore stays in the block that `at` points
                    // to.
                    let d: [V; 4] = crate::boolean::arr::from_fn(|x| unsafe {
                        _mm_prefetch::<_MM_HINT_T1>(nx[x].add(8 * g) as *const i8);
                        load(p[x].add(8 * g))
                    });
                    for l in 0..ED {
                        for x in [0, 2] {
                            ac.0[2 * l] = xor3(
                                ac.0[2 * l],
                                _mm512_clmulepi64_epi128::<0x00>(k[x].0[l], d[x]),
                                _mm512_clmulepi64_epi128::<0x00>(k[x + 1].0[l], d[x + 1]),
                            );
                            ac.0[2 * l + 1] = xor3(
                                ac.0[2 * l + 1],
                                _mm512_clmulepi64_epi128::<0x11>(k[x].0[l], d[x]),
                                _mm512_clmulepi64_epi128::<0x11>(k[x + 1].0[l], d[x + 1]),
                            );
                        }
                    }
                }
            }
            acc.into_iter().map(|x| x.reduce()).collect()
        })
        .collect();
    let mut out = vec![E::ZERO; n];
    out.par_chunks_mut(per)
        .enumerate()
        .filter(|(b, _)| b * per < tail || (!zt && (b + 1) * per == n))
        .for_each(|(b, o)| {
            let p = &res[parts * blocks.iter().position(|x| *x == b).unwrap()..][..parts];
            for g in 0..p[0].len() {
                o[8 * g..8 * g + 8]
                    .copy_from_slice(&p.iter().fold(E8::zero(), |s, v| s.add(v[g])).to_array());
            }
        });
    // A uniform tail repeats its last value; a zero tail stays zero.
    if tail < n && !zt {
        let v = out[n - 1];
        out[tail..n - per].fill(v);
    }
    out
}
#[cfg(test)]
mod tests;
