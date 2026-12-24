//! Framing, the signer's own check and the digest form.
use chain_handshake::{forms, hash};
use mldsa::{PublicKey, Set::MlDsa65, SigningKey};

fn pair(seed: u8) -> (SigningKey, Vec<u8>) {
    let (mut public, mut secret) = (vec![0; MlDsa65.pk_len()], vec![0; MlDsa65.sk_len()]);
    assert!(mldsa::keygen(MlDsa65, &[seed; 32], &mut public, &mut secret));
    (SigningKey::expand(MlDsa65, &secret).unwrap(), public)
}

#[test]
fn lengths_take_seven_bits_a_byte() {
    assert_eq!(forms::frame(b"", b"m"), b"\0m");
    assert_eq!(forms::frame(&[7; 127], b"")[..2], [127, 7]);
    assert_eq!(forms::frame(&[7; 128], b"")[..3], [128, 1, 7]);
    assert_eq!(forms::frame(&[7; 16384], b"")[..4], [128, 128, 1, 7]);
}

#[test]
fn a_signature_that_fails_its_check_does_not_leave() {
    let ((key, own), (_, other)) = (pair(1), pair(2));
    let sign =
        |public: &[u8]| forms::sign(&key, &PublicKey::expand(MlDsa65, public).unwrap(), b"space", b"m");
    assert!(sign(&own).is_some());
    assert!(sign(&other).is_none());
    assert_eq!(forms::agreed(vec![1, 2], &[1, 2], true), Some(vec![1, 2]));
    assert_eq!(forms::agreed(vec![1, 2], &[1, 3], true), None);
}

#[test]
fn the_digest_form_tests_name_length_and_signature() {
    let ((key, own), (_, other)) = (pair(1), pair(2));
    let signature = forms::sign(&key, &PublicKey::expand(MlDsa65, &own).unwrap(), b"space", b"m").unwrap();
    let carried = [&own[..], &signature].concat();
    let check =
        |name: &[u8], message: &[u8], carried| forms::verify_named(MlDsa65, name, b"space", message, carried);
    assert!(check(&hash::name(&own), b"m", &carried));
    assert!(!check(&hash::name(&other), b"m", &carried));
    assert!(!check(&hash::name(&own), b"n", &carried));
    assert!(!check(&hash::name(&own), b"m", &carried[..100]));
}
