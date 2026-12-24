//! Partial evaluation of witness words over the slot index. For word `j` and bit `s`, the table holds the sum
//! over slots `i` of `eq(point, i)` times bit `s` of word `j`. A bit-matrix kernel handles the low
//! coordinates of the point, and one product per chunk handles the rest. The provers of the samples, the
//! link, the linear check and the opening start from such tables (specs/aggregate-inner-proof.md, sections 4,
//! 7, 8 and 9).
use crate::boolean::circuit::Witness;
use crate::boolean::field::*;
use crate::boolean::simd::*;
use rayon::prelude::*;

/// The most low point coordinates that the bit-matrix kernel handles; higher coordinates weigh whole chunks.
const LO: usize = 11;
/// The tables that one point needs, split into its low and high coordinates.
struct Prepared {
    /// One set of affine matrices for each eight words of a chunk, from the `eq` table of the low
    /// coordinates.
    mats: Vec<[u64; E::BYTES]>,
    /// The `eq` table of the high coordinates: one weight for each chunk.
    hi: Vec<E>,
    /// The count of low coordinates, so a chunk has `2^lo` words.
    lo: usize,
}
/// Builds the tables of `point`, with at most `lo_max` low coordinates and at least 4.
fn prepare(point: &[E], lo_max: usize) -> Prepared {
    let lo = point.len().min(lo_max);
    assert!(lo >= 4, "at least 16 words a column");
    let eq = eq_table(&point[..lo]);
    let mats =
        eq.par_chunks(8).map(|c| gfni_matrices_e(&crate::boolean::arr::from_fn(|k| c[7 - k]))).collect();
    Prepared { mats, hi: eq_table(&point[lo..]), lo }
}
/// Returns the byte planes of the sum over the words `i` of one chunk of the weight of word `i` times
/// bit `s` of word `i`. The weights come from `mats`. Each pair of entries covers 16 words, and an
/// odd last entry is skipped, so `mats.len()` should be even.
///
/// # Safety
/// The caller must make `8 * mats.len()` words from `data` readable.
#[inline(always)]
unsafe fn chunk_planes(data: *const u64, mats: &[[u64; E::BYTES]]) -> [V; E::BYTES] {
    // SAFETY: the function's contract covers these loads. Each step loads 16 words for two matrices,
    // so the loads stay within `8 * mats.len()` words. The prefetch addresses use `wrapping_add` and
    // may lie past the data, but a prefetch does not fault.
    unsafe {
        let mut acc = [zero(); E::BYTES];
        let mut p = data;
        for m in mats.as_chunks::<2>().0 {
            _mm_prefetch::<_MM_HINT_T0>(p.wrapping_add(128) as *const i8);
            _mm_prefetch::<_MM_HINT_T0>(p.wrapping_add(136) as *const i8);
            let t0 = transpose_bits_rev(transpose_bytes(load(p)));
            let t1 = transpose_bits_rev(transpose_bytes(load(p.add(8))));
            for q in 0..E::BYTES {
                acc[q] = xor3(acc[q], affine(t0, m[0][q]), affine(t1, m[1][q]));
            }
            p = p.add(16);
        }
        acc
    }
}
/// Reduces eight accumulators to their sums.
#[inline(always)]
fn finish(acc: &[Acc8; 8]) -> [E8; 8] {
    crate::boolean::arr::from_fn(|g| acc[g].reduce())
}
/// Adds chunks `h0..h1` of one column, weighted by each of `P` points, and passes each point's sums to
/// `emit`. With one chunk, the whole column is that chunk.
fn contract_range<const P: usize>(
    col: &[u64],
    prep: &[Prepared],
    h0: usize,
    h1: usize,
    mut emit: impl FnMut(usize, [E8; 8]),
) {
    let lo = prep[0].lo;
    if prep[0].hi.len() == 1 {
        for t in 0..P {
            // SAFETY: one chunk means m = lo, and contract_into checked that col has 2^m words.
            // Each mats has 2^lo / 8 entries, so the reads stay in col.
            emit(t, planes_to_e8(&unsafe { chunk_planes(col.as_ptr(), &prep[t].mats) }));
        }
        return;
    }
    let mut acc = [[Acc8::new(); 8]; P];
    for h in h0..h1 {
        let chunk = &col[h << lo..(h + 1) << lo];
        for t in 0..P {
            // SAFETY: chunk is a slice of 2^lo words, and mats has 2^lo / 8 entries.
            let e = planes_to_e8(&unsafe { chunk_planes(chunk.as_ptr(), &prep[t].mats) });
            let w = E8::splat(prep[t].hi[h]);
            for g in 0..8 {
                acc[t][g].add_prod(e[g], w);
            }
        }
    }
    for t in 0..P {
        emit(t, finish(&acc[t]));
    }
}
/// Stores the eight elements of `v` from `p` in order.
///
/// # Safety
/// The caller must make eight elements from `p` writable, as for `E8::store_aos`.
#[inline(always)]
unsafe fn store_aos(p: *mut E, v: E8) {
    // SAFETY: the function's contract is that of E8::store_aos, so this call meets it.
    unsafe { v.store_aos(p) }
}
/// As `contract` for one or two points, but writes column `c` of point `t` from entry `64 * at(c)` of
/// `dst[t]`.
///
/// # Safety
/// Each `dst[t]` has 64 writable entries from `64 * at(c)` for each column `c`, which nothing else uses while
/// this runs. The tables are disjoint, and `at` is injective.
unsafe fn contract_into(
    cols: &[&[u64]],
    points: &[&[E]],
    dst: &[SyncPtr<E>],
    at: &(dyn Fn(usize) -> usize + Sync),
) {
    let m = points[0].len();
    if cols.is_empty() {
        return;
    }
    // m is bounded first, so that the shift is defined with or without overflow checks.
    assert!(
        m < usize::BITS as usize
            && points.iter().all(|p| p.len() == m)
            && cols.iter().all(|c| c.len() == 1 << m),
        "contract: points of one length m below the word size, columns of 2^m words"
    );
    let prep: Vec<Prepared> =
        points.iter().map(|p| prepare(p, if points.len() > 1 { LO - 1 } else { LO })).collect();
    let nh = prep[0].hi.len();
    let np = points.len();
    // Split each column into parts, so that there are about eight tasks for each thread.
    let parts = (8 * rayon::current_num_threads()).div_ceil(cols.len()).next_power_of_two().min(nh);
    let step = nh / parts;
    let run = |c: usize, h0: usize, h1: usize, emit: &mut dyn FnMut(usize, [E8; 8])| {
        if np == 1 {
            contract_range::<1>(cols[c], &prep, h0, h1, emit)
        } else {
            contract_range::<2>(cols[c], &prep, h0, h1, emit)
        }
    };
    // SAFETY: by the contract the stores stay in the tables, and tasks write apart.
    let put = |t: usize, c: usize, v: [E8; 8]| unsafe {
        for g in 0..8 {
            store_aos(dst[t].get().add(64 * at(c) + 8 * g), v[g]);
        }
    };
    if parts == 1 {
        (0..cols.len()).into_par_iter().for_each(|c| run(c, 0, nh, &mut |t, v| put(t, c, v)));
        return;
    }
    let mut tmp = Buf::<[E8; 8]>::pooled(cols.len() * parts * np);
    tmp.par_chunks_mut(np).enumerate().for_each(|(x, o)| {
        let (c, k) = (x / parts, x % parts);
        run(c, k * step, (k + 1) * step, &mut |t, v| o[t] = v)
    });
    (0..cols.len()).into_par_iter().for_each(|c| {
        for t in 0..np {
            let mut s = tmp[c * parts * np + t];
            for k in 1..parts {
                for g in 0..8 {
                    s[g] = s[g].add(tmp[(c * parts + k) * np + t][g]);
                }
            }
            put(t, c, s);
        }
    });
}
/// Returns a table of `n` zero elements.
fn uninit_table(n: usize) -> Vec<E> {
    vec![E::ZERO; n]
}
/// For point `t` and column `c`, entry `64 c + s` of table `t` is the sum over `k` of `eq(points[t], k)`
/// times bit `s` of word `k` of `cols[c]`.
/// Each column has `2^m` words, and each point has `m` coordinates, with `m` at least 4.
/// One pass over the columns serves two points.
pub fn contract(cols: &[&[u64]], points: &[&[E]]) -> Vec<Vec<E>> {
    let mut out: Vec<Vec<E>> = points.iter().map(|_| uninit_table(cols.len() * 64)).collect();
    for (p, o) in points.chunks(2).zip(out.chunks_mut(2)) {
        let d: Vec<SyncPtr<E>> = o.iter_mut().map(|v| SyncPtr(v.as_mut_ptr())).collect();
        // SAFETY: each table has 64 entries for each column.
        unsafe { contract_into(cols, p, &d, &|c| c) };
    }
    out
}
/// Lists the words of `ranges` in their given order.
/// It refuses overlapping ranges and ranges that end past `words`, so parallel tasks write apart.
/// Empty ranges are allowed.
fn range_words(ranges: &[(usize, usize)], words: usize) -> Vec<usize> {
    assert!(
        ranges.iter().all(|r| r.0 >= r.1 || r.1 <= words),
        "a word range ends past the witness's {words} words"
    );
    let mut r: Vec<(usize, usize)> = ranges.iter().copied().filter(|r| r.0 < r.1).collect();
    r.sort_unstable();
    assert!(r.windows(2).all(|p| p[0].1 <= p[1].0), "the word ranges overlap");
    ranges.iter().flat_map(|r| r.0..r.1).collect()
}
/// For each word `j` of `ranges`, sets entry `64 j + s` of `out` to the sum over slots `i`
/// of `eq(point, i)` times bit `s` of word `j` of slot `i`.
/// `out` has 64 entries for each of the `2^log_words` words, and other entries keep their values.
pub fn partial_eval_ranges_into(w: &Witness, ranges: &[(usize, usize)], point: &[E], out: &mut [E]) {
    crate::boolean::shape::assert_fits(w);
    assert_eq!(out.len(), 64 << w.log_words);
    let js = range_words(ranges, 1 << w.log_words);
    let cols: Vec<&[u64]> = js.iter().map(|j| w.col(*j)).collect();
    // SAFETY: js lists distinct words below 2^log_words, and out has 64 entries for each word.
    unsafe { contract_into(&cols, &[point], &[SyncPtr(out.as_mut_ptr())], &|c| js[c]) };
}
/// As `partial_eval_ranges_into`, for a witness whose slots from `head` on equal the last slot.
/// Those slots count once, with the sum of their weights, and `head` is a multiple of 64.
pub fn partial_eval_ranges_into_head(
    w: &Witness,
    ranges: &[(usize, usize)],
    point: &[E],
    head: usize,
    out: &mut [E],
) {
    crate::boolean::shape::assert_fits(w);
    let n = w.n;
    if head >= 1 << n {
        return partial_eval_ranges_into(w, ranges, point, out);
    }
    assert!(out.len() == 64 << w.log_words && head.is_multiple_of(64) && point.len() == n);
    let js = range_words(ranges, 1 << w.log_words);
    let prep = prepare(point, LO);
    let lo = prep.lo;
    let wt: E = eq_table(point)[head..].iter().copied().sum();
    let op = SyncPtr(out.as_mut_ptr());
    js.par_iter().for_each(|&j| {
        let col = w.col(j);
        let mut acc = [Acc8::new(); 8];
        for h in 0..head.div_ceil(1 << lo) {
            let len = (head - (h << lo)).min(1 << lo);
            // SAFETY: (h << lo) + len <= head < 2^n, the length of col, and mats[..len / 8] covers len words.
            let e = planes_to_e8(&unsafe { chunk_planes(col.as_ptr().add(h << lo), &prep.mats[..len / 8]) });
            let x = E8::splat(prep.hi[h]);
            for g in 0..8 {
                acc[g].add_prod(e[g], x);
            }
        }
        // The slots from head on equal the last slot, so its bits take their summed weight wt.
        let (v, pad) = (finish(&acc), col[(1 << n) - 1]);
        for g in 0..8 {
            let mut a = v[g].to_array();
            for (k, x) in a.iter_mut().enumerate() {
                if pad >> (8 * g + k) & 1 == 1 {
                    *x += wt;
                }
            }
            // SAFETY: range_words keeps j below 2^log_words, and out has 64 entries for each word,
            // so the eight entries lie in out. The words are distinct, so tasks write apart.
            unsafe { core::ptr::copy_nonoverlapping(a.as_ptr(), op.get().add(64 * j + 8 * g), 8) }
        }
    });
}
/// Returns a zero table of 64 entries a word, with the entries of the words of `ranges` evaluated at `point`.
#[cfg(test)]
pub fn partial_eval_ranges(w: &Witness, ranges: &[(usize, usize)], point: &[E]) -> Vec<E> {
    let mut out = uninit_table(64 << w.log_words);
    partial_eval_ranges_into(w, ranges, point, &mut out);
    out
}
