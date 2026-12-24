//! The sums at the bits of the exponents, one place at a time.
use super::BLOCKS;
use super::DIGEST_BITS;
use super::DIGIT_BITS;
use super::LOG_BLOCK_BITS;
use super::RING_BITS;
use crate::e::E;
use crate::e::eq_table;
use crate::fp;
use crate::fp::Fp;
use crate::fq;
use crate::fq::F;
use crate::run::Runner;
use alloc::vec;
use alloc::vec::Vec;

/// Adds w to `sums[at + a]` for each set bit a of the value below `bits`.
fn add_at_bits(sums: &mut [E], at: usize, value: u64, bits: usize, w: E) {
    for a in 0..bits {
        if value >> a & 1 == 1 {
            sums[at + a] += w
        }
    }
}
/// Adds w at the set bits of a block over F, whose coordinate t starts at bit 23 t.
fn add_ring(sums: &mut [E], f: F, w: E) {
    for t in 0..fq::DEGREE {
        add_at_bits(sums, RING_BITS * t, f.0[t] as u64, RING_BITS, w)
    }
}
/// Adds w at the set bits of a block over F', whose coordinate t starts at bit 41 t.
fn add_digest(sums: &mut [E], f: Fp, w: E) {
    for t in 0..fp::DEGREE {
        add_at_bits(sums, DIGEST_BITS * t, f.0[t], DIGEST_BITS, w)
    }
}
/// The sums of block b. Block 0 holds fa, and block 1 + d holds 2^(14 d) fa'.
fn block_sums(b: usize, weights: &[E], ring: &[F], digest: &[Fp]) -> Vec<E> {
    let mut sums = vec![E::ZERO; 1 << LOG_BLOCK_BITS];
    for x in 0..weights.len() {
        if b == 0 {
            add_ring(&mut sums, ring[x], weights[x])
        } else {
            add_digest(&mut sums, digest[x].scale(1 << (DIGIT_BITS * (b - 1))), weights[x])
        }
    }
    sums
}
/// Returns, for each block and each of its 256 bits, the sum of `eq(place, x)` over the places `x` with that bit set.
/// The three points have one length, and `weight` scales the weights of eq at `ring` and `digest`.
pub fn part_sums(run: &impl Runner, place: &[E], ring: &[F], digest: &[Fp], weight: (F, Fp)) -> Vec<Vec<E>> {
    let weights = eq_table(place);
    let ring = fq::eq_table_scaled(ring, weight.0);
    let digest = fp::eq_table_scaled(digest, weight.1);
    spread!(run, BLOCKS, |b| block_sums(b, &weights, &ring, &digest))
}
