//! The sums at the bits of the exponents, eight places at a time.
use super::BLOCKS;
use super::DIGIT_BITS;
use super::LOG_BLOCK_BITS;
use super::LOG_BLOCK_WORDS;
use crate::e::E;
use crate::e::eq_table;
use crate::fp;
use crate::fp::Fp;
use crate::fq;
use crate::fq::F;
use crate::lanes::BYTES;
use crate::lanes::Best;
use crate::lanes::Lanes;
use crate::link::bases::Ints;
use crate::link::bases::Prime;
use crate::link::bases::Times;
use crate::link::bases::eq_lanes;
use crate::run::Runner;
use crate::words::Words;
use alloc::vec;
use alloc::vec::Vec;
use core::array::from_fn;

/// The plain form's sums, on the best lanes of the build.
pub fn part_sums(run: &impl Runner, place: &[E], ring: &[F], digest: &[Fp], weight: (F, Fp)) -> Vec<Vec<E>> {
    on_lanes::<Best>(run, place, ring, digest, weight).into()
}
/// The bits of a place's number within one job, so that a job's values stay in cache.
const LOG_CHUNK: usize = 8;
/// Returns, for each block and each of its 256 bits, the sum of `eq(place, x)` over the places `x` with that bit set.
pub(super) fn on_lanes<L: Lanes>(
    run: &impl Runner,
    place: &[E],
    ring: &[F],
    digest: &[Fp],
    weight: (F, Fp),
) -> [Vec<E>; BLOCKS] {
    // Coordinates added as zeros give the places past the cube the weight zero and the exponent zero.
    let place = at_least_three(place, E::ZERO);
    let ring = at_least_three(ring, F::ZERO);
    let digest = at_least_three(digest, Fp::ZERO);
    // All jobs share the tables of the low coordinates, and each job scales them by the factor of the high ones.
    let low = place.len().min(LOG_CHUNK);
    let vectors = 1 << (low - 3);
    let ring_low = eq_lanes::<L::Words, F, { fq::DEGREE }>(&ring[..low], vectors);
    let digest_low = eq_lanes::<L::Words, Fp, { fp::DEGREE }>(&digest[..low], vectors);
    let (ring_high, digest_high) = (fq::eq_table(&ring[low..]), fp::eq_table(&digest[low..]));
    let weights = eq_table(&place);
    let weights: Vec<L> = weights.as_chunks().0.iter().map(L::load).collect();
    let job = |k: usize| {
        let (ring, digest) = (weight.0 * ring_high[k], weight.1 * digest_high[k]);
        let weights = &weights[vectors * k..][..vectors];
        from_fn::<_, BLOCKS, _>(|b| {
            let mut out = [L::splat(E::ZERO); 32];
            for part in 0..PARTS {
                let sums = match b.checked_sub(1) {
                    None => L::bit_sums(&packed(&ring_low, ring, part), weights),
                    Some(d) => {
                        // Block 1 + d holds 2^(14 d) fa'.
                        let weight = digest.scale(1 << (DIGIT_BITS * d));
                        L::bit_sums(&packed(&digest_low, weight, part), weights)
                    }
                };
                for (out, sum) in out[BYTES * part..].iter_mut().zip(sums) {
                    *out = sum
                }
            }
            out
        })
    };
    let mut sums = [[L::splat(E::ZERO); 32]; BLOCKS];
    for chunk in run.map(ring_high.len(), job) {
        for (sum, x) in sums.as_flattened_mut().iter_mut().zip(chunk.as_flattened()) {
            *sum = sum.add(*x)
        }
    }
    sums.map(|sums| {
        let mut out = vec![E::ZERO; 1 << LOG_BLOCK_BITS];
        for (out, lanes) in out.as_chunks_mut().0.iter_mut().zip(sums) {
            lanes.store(out)
        }
        out
    })
}
/// The parts of a block's integer, each held in one element of E: one where E has four words, two where it has three.
const PARTS: usize = (1usize << LOG_BLOCK_BITS).div_ceil(E::BITS);
/// Returns the products of `weight` with a table's entries, each packed as a block's integer, restricted to `part`.
fn packed<L: Lanes, T: Prime<D>, const D: usize>(table: &[Ints<D>], weight: T, part: usize) -> Vec<L> {
    let times = Times::new(weight);
    let eight = |x: &Ints<D>| {
        let c = times.apply::<L::Words>(x).map(|w| w.words());
        L::load(&from_fn(|k| pack(&c, k, T::BITS, part)))
    };
    table.iter().map(eight).collect()
}
/// Packs lane `k`'s coordinates, each below `2^bits`, into a block's integer with coordinate `t` at bit `bits t`.
/// Returns the given part of that integer as an element of E.
fn pack<const D: usize>(c: &Ints<D>, k: usize, bits: usize, part: usize) -> E {
    let mut whole = [0u64; 1 << LOG_BLOCK_WORDS];
    for (t, c) in c.iter().enumerate() {
        let (at, v) = (bits * t, c[k]);
        whole[at / 64] |= v << (at % 64);
        // A coordinate that crosses a word's end puts its high bits in the next word.
        if at % 64 + bits > 64 {
            whole[at / 64 + 1] |= v >> (64 - at % 64)
        }
    }
    E(from_fn(|w| whole.get(E::WORDS * part + w).copied().unwrap_or(0)))
}
/// Returns the point with zeros added up to three coordinates, since the kernels take eight places at a time.
fn at_least_three<T: Copy>(point: &[T], zero: T) -> Vec<T> {
    let mut point = point.to_vec();
    point.resize(point.len().max(3), zero);
    point
}
