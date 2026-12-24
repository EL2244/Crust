//! Commitments, key identifiers and rotations.
//!
//! A commitment to a vector is a digest and the vector plus a pad, both derived from a secret opening. The padded
//! vectors add up, so the coordinator forwards one sum, and T short openings later remove the pads from it.
use crate::hash::{g, g_mod_q};
pub use crate::suite::{DRAW_NONCE, DRAW_SHARE, KEY, LIST, NONCE, RHO, SHARE, SPIN, TURN};
use crate::vector::{K, VecK, add_rotated, add_rotated_bits, get_vector, negated, packed_len};
use crate::{Digest, Opening, Salt};
use zeroize::Zeroize;

/// The 64 bytes from place at.
pub fn digest_from(bytes: &[u8], at: usize) -> Digest {
    let mut out = [0; 64];
    out.copy_from_slice(&bytes[at..at + 64]);
    out
}

/// The 48 bytes from place at.
pub fn opening_from(bytes: &[u8], at: usize) -> Opening {
    let mut out = [0; 48];
    out.copy_from_slice(&bytes[at..at + 48]);
    out
}

/// The 32 bytes from place at.
pub fn salt_from(bytes: &[u8], at: usize) -> Salt {
    let mut out = [0; 32];
    out.copy_from_slice(&bytes[at..at + 32]);
    out
}

/// Whether the 64 bytes from place at are this digest. For public data.
pub fn digest_at(bytes: &[u8], at: usize, digest: &Digest) -> bool {
    digest_from(bytes, at) == *digest
}

/// The input of G for a party's commitment in a scope, which is a list or a key.
fn stem(scope: &Digest, party: u8, opening: &[u8]) -> Vec<u8> {
    let mut input = Vec::with_capacity(65 + opening.len());
    input.extend_from_slice(scope);
    input.push(party);
    input.extend_from_slice(opening);
    input
}

/// Digest and pad mod q.
pub fn pad_mod_q(label: &[u8], scope: &Digest, party: u8, opening: &[u8]) -> (Digest, VecK) {
    let mut input = stem(scope, party, opening);
    let out = g_mod_q(label, &input);
    input.zeroize();
    out
}

/// Digest and pad mod 2^bits.
pub fn pad_bits(label: &[u8], scope: &Digest, party: u8, opening: &[u8], bits: u32) -> (Digest, VecK) {
    let mut input = stem(scope, party, opening);
    let mut bytes = g(label, &input, 64 + packed_len(K, bits));
    input.zeroize();
    let out = (digest_from(&bytes, 0), get_vector(&bytes, 64, bits));
    bytes.zeroize();
    out
}

/// n exponents below 512, from two bytes each.
pub fn exponents(label: &[u8], input: &[u8], n: usize) -> Vec<u16> {
    let bytes = g(label, input, 2 * n);
    let mut out = Vec::new();
    for j in 0..n {
        out.push((bytes[2 * j] as u16 + 256 * bytes[2 * j + 1] as u16) % 512);
    }
    out
}

/// The identifier of a key. digests holds 64 bytes for each signer.
pub fn key_id(
    label: &[u8],
    list: &Digest,
    signers: &[u8],
    digests: &[u8],
    salt: &Salt,
    terms: &[u8],
) -> Digest {
    let mut input = list.to_vec();
    input.push(signers.len() as u8);
    input.extend_from_slice(signers);
    input.extend_from_slice(digests);
    input.extend_from_slice(salt);
    input.extend_from_slice(terms);
    digest_from(&g(label, &input, 64), 0)
}

/// The rotations of the n shares of a key.
pub fn turns(label: &[u8], kid: &Digest, n: usize) -> Vec<u16> {
    exponents(label, kid, n)
}

/// The rotations of the nonces of a session.
pub fn spins(label: &[u8], kid: &Digest, mu: &[u8; 64], salt: &Salt, digests: &[u8]) -> Vec<u16> {
    let mut input = kid.to_vec();
    input.extend_from_slice(mu);
    input.extend_from_slice(salt);
    input.extend_from_slice(digests);
    exponents(label, &input, digests.len() / 64)
}

/// Takes the rotated pads off the sum, mod q, if each opening gives its digest. The slices hold one entry for each
/// signer.
pub fn open_sum(
    label: &[u8],
    scope: &Digest,
    signers: &[u8],
    digests: &[u8],
    openings: &[u8],
    rotations: &[u16],
    sum: &VecK,
) -> Option<VecK> {
    let mut out = *sum;
    let mut good = true;
    for j in 0..signers.len() {
        let (digest, pad) = pad_mod_q(label, scope, signers[j], &openings[48 * j..48 * j + 48]);
        good = good && digest_at(digests, 64 * j, &digest);
        add_rotated(&mut out, &pad, negated(rotations[j]));
    }
    if good { Some(out) } else { None }
}

/// The same, mod 2^bits.
pub fn open_sum_bits(
    label: &[u8],
    scope: &Digest,
    signers: &[u8],
    digests: &[u8],
    openings: &[u8],
    rotations: &[u16],
    sum: &VecK,
    bits: u32,
) -> Option<VecK> {
    let mut out = *sum;
    let mut good = true;
    for j in 0..signers.len() {
        let (digest, pad) = pad_bits(label, scope, signers[j], &openings[48 * j..48 * j + 48], bits);
        good = good && digest_at(digests, 64 * j, &digest);
        add_rotated_bits(&mut out, &pad, negated(rotations[j]), bits);
    }
    if good { Some(out) } else { None }
}
