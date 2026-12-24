//! The hashes of a statement and the test on addresses, one signer after another.
use super::Texts;
use crate::keys::Held;
use crate::mldsa::CHALLENGE_BYTES;
use crate::mldsa::W1_BYTES;
use crate::run::Runner;
use alloc::vec::Vec;
use standard::Xof;
use standard::hash::mu_internal;

fn representative(held: &Held, index: usize, messages: &impl Texts) -> [u8; 64] {
    mu_internal(&held.keys()[index].tr, messages.of(index))
}
/// mu_j = H(tr || M', 64) of each set index.
pub(super) fn representatives(
    run: &impl Runner,
    held: &Held,
    indices: &[usize],
    messages: &impl Texts,
) -> Vec<[u8; 64]> {
    spread!(run, indices.len(), |j| representative(held, indices[j], messages))
}
fn challenge(mu: &[u8; 64], w1: &[u8; W1_BYTES]) -> [u8; CHALLENGE_BYTES] {
    let mut out = [0; CHALLENGE_BYTES];
    let mut stream = Xof::shake256().with(mu).with(w1).finish();
    stream.squeeze(&mut out);
    out
}
/// c~_j = H(mu_j || w1_j, 48) for each w1_j.
pub(super) fn challenges(
    run: &impl Runner,
    mu: &[[u8; 64]],
    w1: &[[u8; W1_BYTES]],
) -> Vec<[u8; CHALLENGE_BYTES]> {
    spread!(run, w1.len(), |j| challenge(&mu[j], &w1[j]))
}
/// Whether address j stands among those before it.
fn seen(addresses: &[u64], j: usize) -> bool {
    let mut found = false;
    for i in 0..j {
        found |= addresses[i] == addresses[j]
    }
    found
}
/// Whether no two addresses are equal.
pub(super) fn apart(addresses: Vec<u64>) -> bool {
    for j in 0..addresses.len() {
        if seen(&addresses, j) {
            return false;
        }
    }
    true
}
