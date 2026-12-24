//! The hedge, the signature behind it, the seed and the secret key of FIPS 204 stay in no freed block.
#![cfg(target_os = "linux")]
#[path = "../../handshake/tests/support/freed.rs"]
mod support;
use chain_links::{
    Hybrid,
    identity::{MlDsa65, NamedKey, PrivateKey},
};
use commonware_cryptography::Signer;
use support::{stays, turned};
use zeroize::Zeroize as _;

/// Bytes of z, since a signature ends with hints that are mostly zero.
fn inner(signature: &[u8]) -> [u8; 12] {
    turned(&signature[..signature.len() - 100])
}

fn hedging(signer: impl Signer) {
    let sought = inner(&signer.sign(b"pq-links/hedge", &[]));
    assert!(!stays(sought, || drop(Hybrid::new(signer))));
}

#[test]
fn the_hedge_leaves_no_copy_of_its_signature() {
    hedging(PrivateKey::<MlDsa65>::new(&[1; 32]));
    hedging(NamedKey::from(PrivateKey::<MlDsa65>::new(&[2; 32])));
}

#[test]
fn making_a_key_leaves_no_encoded_key() {
    let set = mldsa::Set::MlDsa65;
    let (mut public, mut secret) = (vec![0; set.pk_len()], vec![0; set.sk_len()]);
    assert!(mldsa::keygen(set, &[4; 32], &mut public, &mut secret));
    let sought = turned(&secret[..512]);
    secret.zeroize();
    assert!(!stays(sought, || drop(PrivateKey::<MlDsa65>::new(&[4; 32]))));
}

#[test]
fn a_signature_is_wiped_with_its_last_clone() {
    let signature = PrivateKey::<MlDsa65>::new(&[3; 32]).sign(b"space", b"m");
    let (sought, clone) = (inner(&signature), signature.clone());
    assert!(stays(sought, || drop(signature)));
    assert!(!stays(sought, || drop(clone)));
}

#[test]
fn a_dropped_key_leaves_no_seed() {
    static SEED: [u8; 32] = *b"these 32 bytes stand for a seed.";
    let key = PrivateKey::<MlDsa65>::new(&SEED);
    assert!(stays(turned(&SEED), || ()), "the key holds it");
    assert!(!stays(turned(&SEED), || drop(key)));
}

#[test]
fn a_dropped_handshake_leaves_no_hedge() {
    let key = PrivateKey::<MlDsa65>::new(&[5; 32]);
    let sought = turned(&chain_links::handshake::hash::hedge(&key.sign(b"pq-links/hedge", &[])));
    let hybrid = Hybrid::new(key);
    assert!(stays(sought, || ()), "it holds the hedge");
    assert!(!stays(sought, || drop(hybrid)));
}
