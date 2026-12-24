//! The digest's sums in the ring form (two-layer-variants.md, section 1): over Z_P[X]/(X^4096 + 1), c1 =
//! sum_j a_j d_j and c2 = sum_j b_j d_j over the signers, where (a_j, b_j) is signer j's pair and d_j has the
//! digits as its parts. Each signer's pair and digits take the transform's split and its eight layers on the
//! bits of u, the products are summed at each place, and the sums are taken back at the end.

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
use crate::lattice::inner::ring_digest::ELEMENTS;
use crate::lattice::inner::ring_digest::PARTS;
use aggregate_simd::isa::*;
use rayon::prelude::*;

/// The pair rows of an offset, modulo m: a's parts, then b's. Coefficient u of part t is coefficient 16 u +
/// t.
pub(crate) fn pair_rows(pair: &[u64], m: u32) -> [u32; PAIR_VALUES] {
    assert_eq!(pair.len(), PAIR_VALUES);
    let mut rows = [0u32; PAIR_VALUES];
    for (x, &v) in pair.iter().enumerate() {
        let (poly, c) = (x / RING, x % RING);
        rows[(PARTS * poly + c % PARTS) * 256 + c / PARTS] = (v % m as u64) as u32
    }
    rows
}
/// A signer's rows: a_0..a_15, b_0..b_15 and the digits.
const ROWS: usize = 32 + DIGITS;
/// A signer's rows at each place.
type Rows = [[V; ROWS]; PLACES];
/// Sums of products by place, a or b, t, and low or high 52 bits.
type Sums = [[[[V; 2]; 16]; 2]; PLACES];
/// The eight layers for row at. The first of the layers on t multiplies the rows from 8 on.
#[inline(always)]
fn row(load: impl Fn(usize) -> V, out: &mut Rows, at: usize) {
    eight_layers(load, lift(at & 8 != 0), |place, x| out[place][at] = x)
}
/// Row at from a row of the pair, given by its residues modulo q and modulo q'.
#[inline(never)]
fn pair_row(mod_q: &Poly, mod_p: &Poly, out: &mut Rows, at: usize) {
    row(join(mod_q, mod_p), out, at)
}
/// Row at from a digit.
#[inline(never)]
fn digit_row(d: &[u16; 256], out: &mut Rows, at: usize) {
    row(|v| wide(d, v), out, at)
}
/// The four layers on the bits of t, then the products. Each adds less than 2^52 to a low sum and less than
/// (30 P)^2 / 2^52 < 2^50 to a high sum.
#[inline(never)]
fn products(rows: &Rows, sums: &mut Sums) {
    for ((rows, sums), set) in rows.iter().zip(sums).zip(&SETS[6..]) {
        let mut d = from_fn(|i| if i < DIGITS { rows[32 + i] } else { vz() });
        four_layers(&mut d, set, lift(true));
        for (c, sums) in sums.iter_mut().enumerate() {
            let mut a = from_fn(|t| rows[16 * c + t]);
            four_layers(&mut a, set, lift(true));
            for t in 0..16 {
                sums[t] = [mac(sums[t][0], a[t], d[t]), high(sums[t][1], a[t], d[t])]
            }
        }
    }
}
/// c1 and c2 modulo P: the remainders modulo X^4096 + 1, then the quotients. pair is as in digest_sums, with
/// rows below their half's prime, and a row at or above it panics. The bound on the signers covers inner
/// proofs of up to 2^14 slots.
pub fn sums<'a>(pair: impl Fn(usize, usize, usize) -> &'a Poly + Sync, digits: &[Digits]) -> [Vec<u64>; 2] {
    assert!(digits.len() <= 1 << 14, "the high sums stay below 2^64");
    let start = || {
        let mut sums = Buf::<Sums>::pooled(1);
        sums[0].as_flattened_mut().as_flattened_mut().as_flattened_mut().fill(vz());
        (sums, Buf::<Rows>::pooled(1))
    };
    // A part takes at most 2^12 signers, so that its low sums stay below 2^64.
    let signers = digits.par_iter().enumerate().with_max_len(1 << 12);
    let parts: Vec<_> = signers
        .fold(start, |(mut sums, mut rows), (j, d)| {
            for t in 0..32 {
                // The rows come from main memory, so the row after the next is asked for ahead.
                let ahead = (32 * j + t + 2).min(32 * digits.len() - 1);
                for pi in 0..2 {
                    let row = pair(ahead / 32, pi, ahead % 32);
                    for line in 0..16 {
                        _mm_prefetch::<_MM_HINT_T0>(&row[16 * line] as *const u32 as *const _)
                    }
                }
                let (a, b) = (pair(j, 0, t), pair(j, 1, t));
                // pair_row keeps 52 bits of a difference, so a row of half 0 far above its prime would give a
                // wrong residue. The check reads rows that pair_row is about to load.
                assert!(
                    a.iter().max() < Some(&Q) && b.iter().max() < Some(&P2),
                    "a row of the digest at or above its half's prime"
                );
                pair_row(a, b, &mut rows[0], t)
            }
            for (i, d) in d.iter().enumerate() {
                digit_row(d, &mut rows[0], 32 + i)
            }
            products(&rows[0], &mut sums[0]);
            (sums, rows)
        })
        .collect();
    let whole =
        |p: usize, c: usize, t: usize| total::<{ 2 * RING as u64 }>(parts.iter().map(|x| x.0[0][p][c][t]));
    let place = |p: usize| -> [[[u64; 8]; 16]; 2] { from_fn(|c| from_fn(|t| whole(p, c, t))) };
    let values: Vec<_> = (0..PLACES).into_par_iter().map(place).collect();
    let back = |i: usize| {
        let (c, split) = (i / 2, i % 2);
        let at = |x: usize| values[32 * split + 16 * (x >> 11) + (x >> 4 & 15)][c][x & 15][x >> 8 & 7];
        let mut f: Vec<u64> = (0..RING).map(at).collect();
        backward(&mut f, split);
        f
    };
    // A product lo + X^4096 hi is lo + hi modulo X^4096 - 1 and lo - hi modulo X^4096 + 1, and f holds the
    // halves of these.
    let f: Vec<_> = (0..4).into_par_iter().map(back).collect();
    // Element e is part e mod 16 of sum e / 16, and its coefficient u is coefficient 16 u + e mod 16 of that
    // sum.
    let each = |value: &dyn Fn(usize, usize) -> u64| {
        (0..256 * ELEMENTS).map(|x| value(x / 256 / PARTS, PARTS * (x % 256) + x / 256 % PARTS)).collect()
    };
    [each(&|c, i| below(2 * f[2 * c + 1][i])), each(&|c, i| below(f[2 * c][i] + P - f[2 * c + 1][i]))]
}
