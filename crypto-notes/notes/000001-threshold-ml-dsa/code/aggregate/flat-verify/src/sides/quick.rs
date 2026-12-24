//! The sums over the signers' keys on eight lanes.
//!
//! Each sum runs over signers first, place by place, so that each key is read once and in order.
//! A job takes a range of places for all signers and folds its sums with the places' weights.
//! So jobs share nothing.
use super::MAX_SIGNERS;
use crate::fields8::F8;
use crate::fields8::Fp8;
use crate::fields8::SumFp8;
use crate::fields8::TimesF;
use crate::fields8::TimesFp;
use crate::fields8::times_f;
use crate::fields8::times_fp;
use crate::fp;
use crate::fp::Fp;
use crate::fq;
use crate::fq::F;
use crate::keys::Key;
use crate::keys::MATRIX_BLOCK;
use crate::keys::MATRIX_BLOCKS;
use crate::keys::ROW_BLOCK;
use crate::keys::ROW_BLOCKS;
use crate::mldsa::K;
use crate::mldsa::L;
use crate::run::Runner;
use crate::statement::Statement;
use crate::weights::transform_weights;
use crate::words::Best;
use crate::words::Words;
use alloc::vec;
use alloc::vec::Vec;
use core::array::from_fn;
use core::ops::Range;

#[cfg(not(any(feature = "gf192", feature = "gf128")))]
mod clear;
#[cfg(not(any(feature = "gf192", feature = "gf128")))]
pub use clear::*;

/// The count of signers whose blocks stay in registers before the sums go back to memory.
const GROUP: usize = 8;
/// How many bytes ahead of its reads a kernel asks for a key's bytes.
const AHEAD: usize = 1024;

/// The N bytes of a key from a place on, or zeros past its end.
/// Keys end in spare bytes, so the zeros are never taken.
#[inline(always)]
fn window<const N: usize>(bytes: &[u8], at: usize) -> &[u8; N] {
    bytes.get(at..).and_then(|b| b.first_chunk()).unwrap_or(&const { [0; N] })
}
/// Asks for the bytes that a kernel reads AHEAD bytes after `at`.
/// Past the range's end, these lie in the range of the key at the same position in the next group.
#[inline(always)]
fn fetch<W: Words>(this: &[u8], next: &[u8], at: usize, len: usize, range: &Range<usize>) {
    let (bytes, at) =
        if at + AHEAD < range.end { (this, at + AHEAD) } else { (next, at + AHEAD - range.len()) };
    for line in (0..len).step_by(64) {
        W::fetch(bytes, at + line)
    }
}
/// The count of jobs for a runner: a power of two, at most `most`.
fn jobs(run: &impl Runner, most: usize) -> usize {
    let threads = run.threads().clamp(1, most);
    if threads == 1 { 1 } else { (2 * threads).next_power_of_two().min(most) }
}

// Each signer adds to a coordinate of a row's sum one product below q^2, and K - 1 below NONRESIDUE q^2 where a
// factor wraps. For 1,024 signers this stays below 2^61.2 at X^6 - 7, and below 2^59.5 at X^9 - 2.
const _: () = assert!(
    (1 + (K - 1) as u128 * fq::NONRESIDUE as u128) * MAX_SIGNERS as u128 * (fq::Q as u128 * fq::Q as u128)
        < 1 << 64
);
/// For each block of a range, the sums over signers of w_j sum_k X^k times row k's values, not reduced.
/// The two parts of a sum hold the block's two sets of eight places.
fn row_sums<W: Words>(keys: &[&Key], w: &[TimesF], blocks: Range<usize>) -> Vec<[F8<W>; 2]> {
    let (mut sums, reader) = (vec![[F8::<W>::zero(); 2]; blocks.len()], W::reader());
    let range = ROW_BLOCK * blocks.start..ROW_BLOCK * blocks.end;
    for (g, (group, w)) in keys.chunks(GROUP).zip(w.chunks(GROUP)).enumerate() {
        for (sum, at) in sums.iter_mut().zip(range.clone().step_by(ROW_BLOCK)) {
            let [mut low, mut high] = *sum;
            for (j, (key, w)) in group.iter().zip(w).enumerate() {
                let (rows, next) = (key.packed_rows(), keys.get(GROUP * (g + 1) + j).unwrap_or(key));
                fetch::<W>(rows, next.packed_rows(), at, ROW_BLOCK, &range);
                let block: &[u8; ROW_BLOCK + 16] = window(rows, at);
                for k in 0..K {
                    let [a, b] = W::threes(reader, window(block, 48 * k));
                    for t in 0..fq::DEGREE {
                        let w = W::splat(w[t + fq::DEGREE - 1 - k]);
                        low.0[t] = low.0[t].mac(a, w);
                        high.0[t] = high.0[t].mac(b, w)
                    }
                }
            }
            *sum = [low, high]
        }
    }
    sums
}
/// The key side on the lanes W.
pub fn key_side_on<W: Words>(
    keys: &[&Key],
    w: &[F],
    rho: &[F; 8],
    xu: &[F; 8],
    run: &impl Runner,
) -> ([F; L + 1], F) {
    assert!(keys.len() <= MAX_SIGNERS && keys.len() <= w.len());
    let om = transform_weights::<W>(rho, xu);
    let w: Vec<_> = w.iter().take(keys.len()).map(|x| times_f(*x)).collect();
    let per = ROW_BLOCKS / jobs(run, 16);
    // Sixteen blocks make one column of 256 places, and each block takes two sets of eight weights.
    let job = |i: usize| {
        let mut columns = [F8::<W>::zero(); L + 1];
        for (sums, block) in row_sums::<W>(keys, &w, per * i..per * (i + 1)).iter().zip(per * i..) {
            for (sum, weight) in sums.iter().zip(&om[2 * (block % 16)..]) {
                columns[block / 16] = columns[block / 16].add_product(&sum.loose(), weight)
            }
        }
        columns.map(F8::total)
    };
    let parts = run.map(ROW_BLOCKS / per, job);
    let sides = from_fn(|m| parts.iter().map(|p| p[m]).sum());
    (sides, om.iter().fold(F8::zero(), |a, x| a.plus(*x)).total())
}

/// For each pair of blocks in a range, the sums over signers of w_j (a_j + X b_j), not reduced.
fn matrix_sums<W: Words>(keys: &[&Key], w: &[TimesFp], blocks: Range<usize>) -> Vec<[SumFp8<W>; 2]> {
    let (mut sums, reader) = (vec![[SumFp8::zero(); 2]; blocks.len() / 2], W::reader());
    let range = MATRIX_BLOCK * blocks.start..MATRIX_BLOCK * blocks.end;
    for (g, (group, w)) in keys.chunks(GROUP).zip(w.chunks(GROUP)).enumerate() {
        for (sum, at) in sums.iter_mut().zip(range.clone().step_by(2 * MATRIX_BLOCK)) {
            let mut pair = *sum;
            for (j, (key, w)) in group.iter().zip(w).enumerate() {
                let (bytes, next) = (key.packed_matrix(), keys.get(GROUP * (g + 1) + j).unwrap_or(key));
                fetch::<W>(bytes, next.packed_matrix(), at, 2 * MATRIX_BLOCK, &range);
                let blocks: &[u8; 2 * MATRIX_BLOCK + 24] = window(bytes, at);
                // A block gives eight places of a and of b. Term 0 is a, and term 1 is the coordinate at X, b.
                for (h, sum) in pair.iter_mut().enumerate() {
                    let (a, b) = (window(blocks, MATRIX_BLOCK * h), window(blocks, MATRIX_BLOCK * h + 40));
                    sum.add_term(0, W::fives(reader, a, b[40]), w);
                    sum.add_term(1, W::fives(reader, b, b[41]), w)
                }
            }
            *sum = pair
        }
    }
    sums
}
/// The product over b of 1 - y_b + y_b squares_b.
/// If squares_b is rho^(2^b), this is the sum over x of eq(y, x) rho^x.
fn power_sum(y: &[Fp], squares: &[Fp]) -> Fp {
    y.iter().zip(squares).fold(Fp::ONE, |a, (y, s)| a * (Fp::ONE - *y + *y * *s))
}
/// The matrix side on the lanes W.
///
/// With H_t = T`[t]` + rho H_(t + 1), the sum is Om'(0) H_0 less (rho^4096 + 1) times the sum over t of
/// eq(y, 4095 - t) H_(t + 1). A range of places gives its own part of H at its first place, and its own part of
/// the last sum. What comes from above the range enters both as a factor.
pub fn matrix_side_on<W: Words>(keys: &[&Key], w: &[Fp], y: &[Fp; 12], rho: Fp, run: &impl Runner) -> Fp {
    assert!(keys.len() <= MAX_SIGNERS && keys.len() <= w.len());
    let w: Vec<_> = w.iter().take(keys.len()).map(|x| times_fp(*x)).collect();
    let mut squares = [rho; 13];
    for b in 0..12 {
        squares[b + 1] = squares[b] * squares[b]
    }
    // A job has 2^a blocks, at least 16. Lane l holds places 512 l to 512 l + 511, one a block.
    let count = jobs(run, 32);
    let a = (MATRIX_BLOCKS / count).ilog2() as usize;
    // The tables run backwards, since the last sum weighs place t with eq(y, 4095 - t).
    let table = |y: &[Fp]| -> Vec<_> { fp::eq_table(y).into_iter().rev().map(times_fp).collect() };
    let (inner, outer, step) = (table(&y[..4]), table(&y[4..9]), times_fp(rho));
    let job = |i: usize| {
        let sums = matrix_sums::<W>(keys, &w, i << a..(i + 1) << a);
        let (mut h, mut weighted) = (Fp8::zero(), SumFp8::zero());
        for (run, outer) in sums.as_flattened().chunks(16).zip(&outer[i << (a - 4)..]).rev() {
            let mut part = SumFp8::zero();
            for (sum, inner) in run.iter().zip(&inner).rev() {
                part = part.add_scaled(&h, inner);
                h = sum.add_scaled(&h, &step).loose()
            }
            weighted = weighted.add_scaled(&part.loose(), outer)
        }
        (h, weighted.loose())
    };
    // The jobs join within each lane, from the last, and then the lanes join.
    let (above, span, top) = (power_sum(&y[..a], &squares), times_fp(squares[a]), fp::eq_table(&y[a..9]));
    let (mut h, mut weighted) = (Fp8::<W>::zero(), Fp8::<W>::zero());
    for ((first, part), top) in run.map(count, job).into_iter().rev().zip(top) {
        let both = Fp8(from_fn(|t| weighted.0[t].add(part.0[t])));
        weighted = both.sum().add_scaled(&h, &times_fp(top * above)).loose();
        h = first.sum().add_scaled(&h, &span).loose()
    }
    let (above, lanes) =
        (power_sum(&y[..9], &squares), h.reduced().elements().into_iter().zip(weighted.reduced().elements()));
    let (mut h, mut weighted) = (Fp::ZERO, Fp::ZERO);
    for ((first, part), top) in lanes.rev().zip(fp::eq_table(&y[9..])) {
        weighted = weighted + top * (part + above * h);
        h = first + squares[9] * h
    }
    above * power_sum(&y[9..], &squares[9..]) * h - (squares[12] + Fp::ONE) * weighted
}
/// As plain::key_side.
pub fn key_side(st: Statement, w: &[F], rho: &[F], xu: &[F], run: &impl Runner) -> ([F; L + 1], F) {
    key_side_on::<Best>(&st.signers(), w, &from_fn(|b| rho[b]), &from_fn(|b| xu[b]), run)
}
/// As plain::matrix_side.
pub fn matrix_side(st: Statement, w: &[Fp], y: &[Fp], rho: Fp, run: &impl Runner) -> Fp {
    matrix_side_on::<Best>(&st.signers(), w, &from_fn(|b| y[b]), rho, run)
}
/// As plain::ring_slots.
pub fn ring_slots(point: &[F], slots: usize) -> Vec<F> {
    F8::<Best>::eq_table(point, slots.div_ceil(8)).iter().flat_map(F8::elements).collect()
}
/// As plain::digest_slots.
pub fn digest_slots(point: &[Fp], slots: usize) -> Vec<Fp> {
    Fp8::<Best>::eq_table(point, slots.div_ceil(8)).iter().flat_map(Fp8::elements).collect()
}
