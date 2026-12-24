//! The signer in the clear gives stock signatures, one for each message and dealing.
use harness::stock::{assert_refused, assert_verifies};
use mldsa::Set;
use nunatak_stateless::keys::{Keys, import};
use nunatak_stateless::reference::sign_in_clear;

/// A stock key pair from a fixed seed.
fn stock(index: u64) -> (Vec<u8>, Vec<u8>) {
    let mut pk = vec![0; Set::MlDsa65.pk_len()];
    let mut sk = vec![0; Set::MlDsa65.sk_len()];
    assert!(mldsa::keygen(
        Set::MlDsa65,
        &harness::seed::fixed("nunatak-stateless/clear", index),
        &mut pk,
        &mut sk
    ));
    (pk, sk)
}

/// The four parties' keys of one dealing.
fn decoded(encoded: &nunatak_stateless::keys::Dealt) -> [Keys; 4] {
    [
        Keys::decode(&encoded[0]).unwrap(),
        Keys::decode(&encoded[1]).unwrap(),
        Keys::decode(&encoded[2]).unwrap(),
        Keys::decode(&encoded[3]).unwrap(),
    ]
}

/// M' of ML-DSA for a message under a context.
fn formatted(ctx: &[u8], message: &[u8]) -> Vec<u8> {
    [&[0, ctx.len() as u8][..], ctx, message].concat()
}

#[test]
fn signatures_in_the_clear_verify_under_stock_verifiers() {
    let (pk, encoded) =
        nunatak_stateless::keys::generate(&harness::seed::fixed("nunatak-stateless/clear", 0)).unwrap();
    let keys = decoded(&encoded);
    let messages: [(&[u8], &[u8]); 3] =
        [(b"", b"first message"), (b"context", b"second message"), (b"", b"")];
    let mut seen = Vec::new();
    for (ctx, message) in messages {
        let (sig, nu, a) = sign_in_clear(&keys, &formatted(ctx, message)).unwrap();
        assert!(nu < 1024 && a < 1024);
        assert_verifies(&pk, ctx, message, &sig);
        assert_refused(&pk, ctx, b"another message", &sig);
        // The signer is a function of the keys and the message.
        assert_eq!(sign_in_clear(&keys, &formatted(ctx, message)).unwrap(), (sig.clone(), nu, a));
        assert!(!seen.contains(&sig));
        seen.push(sig);
    }
}

#[test]
fn each_dealing_of_one_stock_key_has_its_own_signature_of_a_message() {
    let (pk, sk) = stock(1);
    let one = decoded(&import(&sk, &[1; 32]).unwrap());
    let two = decoded(&import(&sk, &[2; 32]).unwrap());
    let m = formatted(b"", b"m");
    let (first, second) = (sign_in_clear(&one, &m).unwrap().0, sign_in_clear(&two, &m).unwrap().0);
    assert_verifies(&pk, b"", b"m", &first);
    assert_verifies(&pk, b"", b"m", &second);
    assert_ne!(first, second);
}

#[test]
fn keys_out_of_place_sign_nothing() {
    let (_, sk) = stock(2);
    let [k0, k1, k2, k3] = decoded(&import(&sk, &[3; 32]).unwrap());
    assert_eq!(sign_in_clear(&[k1, k0, k2, k3], &formatted(b"", b"m")), None);
}
