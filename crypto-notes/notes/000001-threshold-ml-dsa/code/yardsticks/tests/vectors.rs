//! FROST against the vector of RFC 9591, and runs from fixed seeds pinned by their digests in
//! vectors/runs.txt (WRITE_VECTORS=1 writes that file anew).

mod common;

use harness::seed::Seeds;
use harness::vectors::{self, Vectors};
use harness::{Meter, unhex};
use yardsticks::bls::{self, MinPk, MinSig, Sums};
use yardsticks::frost;

fn vector(name: &str) -> Vec<u8> {
    let pairs = vectors::read(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/rfc9591-e1.txt"));
    unhex(&pairs.into_iter().find(|pair| pair.0 == name).expect("the vector has this name").1)
}

fn pair(first: &str, second: &str) -> [u8; 64] {
    [vector(first), vector(second)].concat().try_into().unwrap()
}

/// A dealt key of threshold BLS, with one partial signature of each share.
fn dealt_bls<V: Sums>(n: u16) -> Vec<u8> {
    let (group, shares) = bls::deal::<V>(&[7; 32], 3, n).unwrap();
    [group.key(), shares.iter().flat_map(|share| share.sign(b"message")).collect()].concat()
}

#[test]
fn matches_the_vector_of_rfc_9591() {
    let coefficients = [
        vector("group_secret_key").try_into().unwrap(),
        vector("share_polynomial_coefficients_1").try_into().unwrap(),
    ];
    let (group, shares) = frost::deal_polynomial(&coefficients, 3).unwrap();
    assert_eq!(group.key()[..], vector("group_public_key"));
    let (n1, c1) = shares[0].commit(&pair("p1_hiding_nonce_randomness", "p1_binding_nonce_randomness"));
    let (n3, c3) = shares[2].commit(&pair("p3_hiding_nonce_randomness", "p3_binding_nonce_randomness"));
    assert_eq!(c1, pair("p1_hiding_nonce_commitment", "p1_binding_nonce_commitment"));
    assert_eq!(c3, pair("p3_hiding_nonce_commitment", "p3_binding_nonce_commitment"));
    let message = vector("message");
    let list = frost::list(&[(1, c1), (3, c3)]);
    let z1 = shares[0].sign(shares[0].prepare(n1, &list).unwrap(), &message).unwrap();
    let z3 = shares[2].sign(shares[2].prepare(n3, &list).unwrap(), &message).unwrap();
    assert_eq!(z1[..], vector("p1_sig_share"));
    assert_eq!(z3[..], vector("p3_sig_share"));
    let signature = frost::aggregate(&group, &group.prepare(&list).unwrap(), &message, &[z1, z3]).unwrap();
    assert_eq!(signature[..], vector("sig"));
    assert!(common::ed25519_verifies(&group.key(), &message, &signature));
    assert!(!common::ed25519_verifies(&group.key(), b"another message", &signature));
}

#[test]
fn runs_from_fixed_seeds_keep_their_digests() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/runs.txt");
    let mut pinned = Vectors::open(
        path,
        "Digests of every message of runs from fixed seeds, at 3 of 5 unless named, with two signatures.",
    );
    let seeds = Seeds::Fixed("yardsticks");
    let meter = || Meter::new(5).with_transcript();

    // A dealt key: each share shows in its commitment, whose nonces hash the share.
    let (group, shares) = frost::deal(&[7; 32], 3, 5).unwrap();
    let mut dealt = group.key().to_vec();
    for share in &shares {
        dealt.extend_from_slice(&share.commit(&[0; 64]).1);
    }
    pinned.digest("frost-deal", &dealt);
    pinned.digest("bls-deal-min-sig", &dealt_bls::<MinSig>(5));
    pinned.digest("bls-deal-min-pk", &dealt_bls::<MinPk>(5));
    // At 3 of 4 the library takes its other model of faults.
    pinned.digest("bls-deal-3-of-4", &dealt_bls::<MinSig>(4));

    let mut m = meter();
    common::frost(&mut m, 3, 5, 2, seeds).unwrap();
    pinned.bytes("frost", &m.transcript());
    let mut m = meter();
    common::bls_threshold::<MinSig>(&mut m, 3, 5, 2, seeds).unwrap();
    pinned.bytes("bls-threshold-min-sig", &m.transcript());
    let mut m = meter();
    common::bls_threshold::<MinPk>(&mut m, 3, 5, 2, seeds).unwrap();
    pinned.bytes("bls-threshold-min-pk", &m.transcript());
    let mut m = Meter::new(4).with_transcript();
    common::bls_threshold::<MinSig>(&mut m, 3, 4, 2, seeds).unwrap();
    pinned.bytes("bls-threshold-3-of-4", &m.transcript());
    let mut m = meter();
    common::bls_aggregate::<MinSig>(&mut m, 3, 5, 2, seeds).unwrap();
    pinned.bytes("bls-aggregate-min-sig", &m.transcript());
    let mut m = meter();
    common::bls_aggregate::<MinPk>(&mut m, 3, 5, 2, seeds).unwrap();
    pinned.bytes("bls-aggregate-min-pk", &m.transcript());
    let mut m = meter();
    common::bls_each::<MinSig>(&mut m, 3, 5, 2, seeds).unwrap();
    pinned.bytes("bls-each-min-sig", &m.transcript());
    let mut m = meter();
    common::bls_each::<MinPk>(&mut m, 3, 5, 2, seeds).unwrap();
    pinned.bytes("bls-each-min-pk", &m.transcript());
    pinned.finish();

    // Two seeds give two keys.
    assert_ne!(frost::deal(&[8; 32], 3, 5).unwrap().0.key(), group.key());
}
