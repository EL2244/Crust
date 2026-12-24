//! The digest's sums in the module form (aggregate-inner-proof.md, section 2, and extractable-digest.md,
//! section 4). Each element of the digest sums, over the signers, products of entries of a key's matrix and
//! digits of a signature in Z_P[Y]/(Y^256 + 1). A product of two polynomials in Y of degree below 256 has
//! degree below 511, so it is fixed by its values at the 512 roots of Y^512 - 1. With Y = X^16 these are the
//! ring's points after its split and its eight layers on the bits of u, before the layers on t. So each
//! signer's entries and digits take those eight layers, the products are summed at the 512 points, and each
//! element is taken back alone.

use super::DIGITS;
use super::Digits;
use super::P;
use super::Poly;
use super::transform::wide;
use super::transform::*;
use crate::boolean::arr::from_fn;
use crate::boolean::simd::Buf;
use crate::lattice::fq::*;
use crate::lattice::inner::key_table::PAIR_VALUES;
use crate::lattice::inner::module_digest::*;
use aggregate_simd::isa::*;
use rayon::prelude::*;

/// A signer's rows at a place: the entries, then the digits.
const ROWS: usize = ENTRIES + DIGITS;
/// The rows of an offset's matrix, modulo m. A matrix is drawn row after row.
pub(crate) fn pair_rows(pair: &[u64], m: u32) -> [u32; PAIR_VALUES] {
    assert_eq!(pair.len(), PAIR_VALUES);
    from_fn(|x| (pair[x] % m as u64) as u32)
}

// A product of two values below (2 UP + 2) P is below 2^102. So it adds less than 2^50 to a high sum, and
// 2^14 of them stay below 2^116, as total needs.
const _: () = {
    let top = ((2 * UP + 2) * P) as u128;
    assert!(top * top < 1 << 102)
};
/// The signers that a pass of products takes. The sums of a part are larger than the processor's nearer
/// caches, and a pass reads and writes each of them once, so a pass over more signers spares that traffic.
const BATCH: usize = 4;
/// The products of a batch at every place, added to sums[2 (ELEMENTS p + e) + k], the low (k = 0) and high (k
/// = 1) sums of element e at place p. rows[ROWS (BATCH p + b) + r] is row r of the batch's signer b at place
/// p. An element takes at most WIDTH products a signer, each of which adds less than 2^52 to a low sum and
/// less than 2^50 to a high sum.
#[inline(never)]
fn products(rows: &[V], sums: &mut [V]) {
    let (n, s, entries) = (ROWS, ELEMENTS, ENTRIES);
    for p in 0..PLACES {
        let (rows, sums) = (&rows[BATCH * n * p..BATCH * n * (p + 1)], &mut sums[2 * s * p..2 * s * (p + 1)]);
        for g in 0..GROUPS {
            let at = |b: usize, c: usize| digit(g, c).map(|i| rows[n * b + entries + i]);
            let d: [[Option<V>; WIDTH]; BATCH] = from_fn(|b| from_fn(|c| at(b, c)));
            for t in 0..TALL {
                let Some(e) = element(g, t) else {
                    continue;
                };
                // Two pairs of sums, so that the adds of one signer need not wait for those of the last.
                let mut x = [[sums[2 * e], sums[2 * e + 1]], [vz(), vz()]];
                for b in 0..BATCH {
                    for c in 0..WIDTH {
                        if let Some(d) = d[b][c] {
                            let (a, x) = (rows[n * b + WIDTH * t + c], &mut x[b % 2]);
                            *x = [mac(x[0], a, d), high(x[1], a, d)]
                        }
                    }
                }
                (sums[2 * e], sums[2 * e + 1]) = (vadd(x[0][0], x[1][0]), vadd(x[0][1], x[1][1]))
            }
        }
    }
}
/// Row at of rows, which holds a place's rows stride apart, from the entry with these residues. Its values at
/// the points are multiplied next.
#[inline(never)]
fn entry_row(mod_q: &Poly, mod_p: &Poly, rows: &mut [V], stride: usize, at: usize) {
    eight_layers(join(mod_q, mod_p), lift(true), |place, x| rows[stride * place + at] = x)
}
/// Row at of rows from a digit.
#[inline(never)]
fn digit_at(d: &[u16; 256], rows: &mut [V], stride: usize, at: usize) {
    eight_layers(|v| wide(d, v), lift(true), |place, x| rows[stride * place + at] = x)
}

/// [residues, quotients] of the digest's elements: coefficient u of element e at 256 e + u, modulo P. The
/// residue is the element's sum modulo Y^256 + 1, and the quotient is that sum's quotient by Y^256 + 1.
/// pair(j, hf, r) gives entry r of signer j's matrix in half hf, below the half's prime, and an entry at or
/// above it panics.
pub fn sums<'a>(pair: impl Fn(usize, usize, usize) -> &'a Poly + Sync, digits: &[Digits]) -> [Vec<u64>; 2] {
    let (entries, n, s) = (ENTRIES, ROWS, ELEMENTS);
    // A sum takes WIDTH products a signer. Each total of 2^14 products stays below 2^116, and each high sum
    // below 2^64.
    assert!(digits.len() * WIDTH <= 1 << 14, "the high sums stay below 2^64");
    let stride = BATCH * n;
    let start = || {
        let mut sums = Buf::<V>::pooled(2 * s * PLACES);
        sums.fill(vz());
        (sums, Buf::<V>::pooled(stride * PLACES))
    };
    // A part takes at most 2^12 products a sum, so that its low sums stay below 2^64.
    let batches = digits.par_chunks(BATCH).enumerate().with_max_len((1 << 12) / WIDTH / BATCH);
    let parts: Vec<_> = batches
        .fold(start, |(mut sums, mut rows), (k, batch)| {
            for (b, d) in batch.iter().enumerate() {
                let j = BATCH * k + b;
                for r in 0..entries {
                    // The entries come from main memory, so the entry after the next is asked for ahead.
                    let ahead = (entries * j + r + 2).min(entries * digits.len() - 1);
                    for pi in 0..2 {
                        let row = pair(ahead / entries, pi, ahead % entries);
                        for line in 0..16 {
                            _mm_prefetch::<_MM_HINT_T0>(&row[16 * line] as *const u32 as *const _)
                        }
                    }
                    let (x, y) = (pair(j, 0, r), pair(j, 1, r));
                    // join keeps 52 bits of a difference, so an entry of half 0 far above its prime would
                    // give a wrong residue.
                    assert!(
                        x.iter().max() < Some(&Q) && y.iter().max() < Some(&P2),
                        "an entry of the digest at or above its half's prime"
                    );
                    entry_row(x, y, &mut rows, stride, n * b + r)
                }
                for (i, d) in d.iter().enumerate() {
                    digit_at(d, &mut rows, stride, n * b + entries + i)
                }
            }
            // A short batch's missing signers add nothing.
            for p in 0..PLACES {
                rows[stride * p + n * batch.len()..stride * (p + 1)].fill(vz())
            }
            products(&rows, &mut sums);
            (sums, rows)
        })
        .collect();
    let at = |p: usize, e: usize| {
        total::<512>(parts.iter().map(|x| [x.0[2 * (s * p + e)], x.0[2 * (s * p + e) + 1]]))
    };
    // The totals of each element at each place, [place][element], so that a place's sums are read together.
    let totals: Vec<[u64; 8]> =
        (0..PLACES).into_par_iter().flat_map_iter(|p| (0..s).map(move |e| at(p, e))).collect();
    // A product lo + Y^256 hi is lo + hi modulo Y^256 - 1 and lo - hi modulo Y^256 + 1, and f holds the
    // halves of these.
    let element = |e: usize| -> [Vec<u64>; 2] {
        let f = [0, 1].map(|split| {
            // Place 32 split + 16 h + c holds, in lane l, the point u = 128 h + 16 l + c of its split.
            let place = |u: usize| 32 * split + 16 * (u >> 7) + (u & 15);
            let mut f: Vec<u64> = (0..256).map(|u| totals[s * place(u) + e][u >> 4 & 7]).collect();
            backward(&mut f, split);
            f
        });
        [
            f[1].iter().map(|x| below(2 * x)).collect(),
            f[0].iter().zip(&f[1]).map(|(x, y)| below(x + P - y)).collect(),
        ]
    };
    let each: Vec<_> = (0..s).into_par_iter().map(element).collect();
    [0, 1].map(|k| each.iter().flat_map(|x| x[k].iter().copied()).collect())
}
