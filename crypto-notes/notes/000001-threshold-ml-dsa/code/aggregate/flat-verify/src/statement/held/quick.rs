//! The hashes of a statement in batches, and the test on addresses by sorting.
use super::Texts;
use crate::hash::shake256_each;
use crate::keys::Held;
use crate::mldsa::CHALLENGE_BYTES;
use crate::mldsa::W1_BYTES;
use crate::run::Runner;
use alloc::vec::Vec;

/// SHAKE256 of `n` inputs of two parts each, in jobs of 64 inputs that the runner spreads.
fn hashes<'a, const M: usize>(
    run: &impl Runner,
    n: usize,
    input: impl Fn(usize) -> [&'a [u8]; 2] + Sync,
) -> Vec<[u8; M]> {
    let job = |i: usize| shake256_each(64.min(n - 64 * i), |j| input(64 * i + j));
    run.map(n.div_ceil(64), job).concat()
}
/// mu_j = H(tr || M', 64) of each set index.
pub(super) fn representatives(
    run: &impl Runner,
    held: &Held,
    indices: &[usize],
    messages: &impl Texts,
) -> Vec<[u8; 64]> {
    hashes(run, indices.len(), |j| [&held.keys()[indices[j]].tr, messages.of(indices[j])])
}
/// c~_j = H(mu_j || w1_j, 48) for each w1_j.
pub(super) fn challenges(
    run: &impl Runner,
    mu: &[[u8; 64]],
    w1: &[[u8; W1_BYTES]],
) -> Vec<[u8; CHALLENGE_BYTES]> {
    hashes(run, w1.len(), |j| [&mu[j], &w1[j]])
}
/// Whether no two addresses are equal.
pub(super) fn apart(mut addresses: Vec<u64>) -> bool {
    addresses.sort_unstable();
    addresses.windows(2).all(|p| p[0] != p[1])
}
