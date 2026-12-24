//! One function for each use of Keccak.

use mldsa::keccak::Xof;

fn kmac<const N: usize>(key: &[u8], label: &[u8], data: &[u8]) -> [u8; N] {
    let mut out = [0; N];
    Xof::kmac256(key, label).with(data).finish_kmac_xof().squeeze(&mut out);
    out
}

/// The expansion of a key seed: SHAKE256.
pub fn composite_expand(seed: &[u8; 32]) -> [u8; 162] {
    let mut out = [0; 162];
    Xof::shake256().with(seed).finish().squeeze(&mut out);
    out
}

/// The composite's combiner: SHA3-256.
pub fn composite_combine(input: &[u8]) -> [u8; 32] {
    Xof::sha3_256().with(input).digest32()
}

/// Two confirmations and the session key: KMACXOF256 under the shared secret.
pub fn keys(shared: &[u8; 32], data: &[u8]) -> [u8; 96] {
    kmac(shared, b"pq-links/keys", data)
}

/// The seed of the dialer's KEM key: KMACXOF256 under the entropy.
pub fn dialer_seed(entropy: &[u8; 32], data: &[u8]) -> [u8; 32] {
    kmac(entropy, b"pq-links/dialer-seed", data)
}

/// The coins of the listener's encapsulation: KMACXOF256 under the entropy.
pub fn listener_coins(entropy: &[u8; 32], data: &[u8]) -> [u8; 130] {
    kmac(entropy, b"pq-links/listener-coins", data)
}

/// The name of a public key: cSHAKE256, cut at 48 bytes.
pub fn name(key: &[u8]) -> [u8; 48] {
    let mut out = [0; 48];
    Xof::labelled(b"pq-links/name").with(key).finish().squeeze(&mut out);
    out
}

/// The hedge, from a signature that is never shown: cSHAKE256.
pub fn hedge(signature: &[u8]) -> [u8; 32] {
    Xof::labelled(b"pq-links/hedge").with(signature).digest32()
}
