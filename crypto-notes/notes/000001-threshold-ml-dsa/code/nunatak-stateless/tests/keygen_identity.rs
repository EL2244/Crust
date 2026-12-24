//! The identity secret is a seed, so one that changed gives another key: it starts nothing, signs nothing under the
//! key of the true seed, and shares no nonce with a true signature.
mod by_hand;
mod common;

use by_hand::*;
use nunatak_stateless::keygen::coordinator::Coordinator;

/// The seed with each seventh bit changed in turn, two of other lengths, and the encoded key in its place.
fn changed(secret: &[u8]) -> Vec<Vec<u8>> {
    let flip = |at: usize| {
        let mut out = secret.to_vec();
        out[at / 8] ^= 1 << (at % 8);
        out
    };
    let (mut pk, mut sk) = (vec![0; ext::ID_PK_LEN], vec![0; 4032]);
    assert!(mldsa::keygen(mldsa::Set::MlDsa65, secret.try_into().unwrap(), &mut pk, &mut sk));
    (0..256).step_by(7).map(flip).chain([secret[1..].to_vec(), [secret, &[0]].concat(), sk]).collect()
}

#[test]
fn a_changed_secret_starts_no_party() {
    let s = Setup::new();
    let disk = s.fresh(2).disk().encode();
    let starts = |sk: &[u8]| {
        [
            Party::new(2, &s.purpose, sk, &[1; 32]).err(),
            Party::redraw(2, &s.purpose, sk, 1, &[1; 32]).err(),
            Party::restore(2, &s.purpose, sk, &disk).err(),
            Party::after_loss(2, &s.purpose, sk, &disk).err(),
        ]
    };
    assert_eq!(starts(&s.secrets[2]), [None; 4], "the control");
    for (case, other) in changed(&s.secrets[2]).iter().enumerate() {
        assert_eq!(starts(other), [Some(Abort::Key); 4], "case {case}");
    }
}

#[test]
fn a_changed_secret_starts_no_coordinator_signs_nothing_and_shares_no_nonce() {
    let s = Setup::new();
    let (key, secret) = ext::identity(&[9; 32]);
    assert!(Coordinator::new(&s.purpose, &key, &secret, &[1; 32]).is_ok(), "the control");
    let first = ext::sign(&secret, &key, &[3; 64]).unwrap();
    let certified = |secret: &[u8]| Certificate::make(&[1; 64], &[2; 64], Vec::new(), &key, secret).err();
    assert_eq!(certified(&secret), None, "the control");
    let z = |sig: &[u8]| mldsa::encode::unpack(sig, 48, 20);
    for (case, other) in changed(&secret).iter().enumerate() {
        assert_eq!(
            Coordinator::new(&s.purpose, &key, other, &[1; 32]).err(),
            Some(Abort::Key),
            "case {case}"
        );
        assert!(ext::sign(other, &key, &[3; 64]).is_none(), "case {case}");
        assert_eq!(certified(other), Some(Abort::Key), "case {case}");
        if let Ok(seed) = other[..].try_into() {
            let sig = ext::sign(other, &ext::identity(seed).0, &[3; 64]).unwrap();
            let near = z(&first).iter().zip(z(&sig)).filter(|(a, b)| a.abs_diff(*b) <= 392).count();
            assert!(!ext::verify(&key, &[3; 64], &sig) && near < 16, "case {case}");
        }
    }
}

#[test]
fn a_signature_is_the_deterministic_one_under_the_key_of_the_seed() {
    let (key, secret) = ext::identity(&[9; 32]);
    let (mut pk, mut sk, mut sig) = (vec![0; ext::ID_PK_LEN], vec![0; 4032], vec![0; ext::ID_SIG_LEN]);
    assert!(mldsa::keygen(mldsa::Set::MlDsa65, &[9; 32], &mut pk, &mut sk));
    assert!(mldsa::sign(mldsa::Set::MlDsa65, &sk, b"nunatak-stateless/keygen", &[3; 64], &[0; 32], &mut sig));
    assert_eq!((&key, &*secret), (&pk, &vec![9; 32]));
    assert_eq!(ext::sign(&secret, &key, &[3; 64]), Some(sig));
}
