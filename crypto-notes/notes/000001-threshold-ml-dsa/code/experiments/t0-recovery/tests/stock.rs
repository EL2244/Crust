//! What stock signatures show, against the t0 of the secret key.
use fips204::ml_dsa_65;
use fips204::traits::{KeyGen, SerDes, Signer};
use mldsa::{PublicKey, Set, encode, hash, ring};
use t0_recovery::{B, K, N, open};

fn expand(pk: ml_dsa_65::PublicKey) -> PublicKey {
    PublicKey::expand(Set::MlDsa65, &pk.into_bytes()).unwrap()
}

#[test]
fn t0_meets_each_row_and_a_neighbour_does_not() {
    let (pk, sk) = ml_dsa_65::KG::keygen_from_seed(&[1; 32]);
    let parts = mldsa::encode::sk_decode(Set::MlDsa65, &sk.clone().into_bytes());
    let t0 = parts.t0.map(|p| mldsa::ring::centred(&p));
    let public = expand(pk);
    let mut moved = t0[0];
    moved[7] += 100;
    let (mut largest, mut largest_moved) = (0, 0);
    for n in 0..2000u32 {
        let sig = sk.try_sign_with_seed(&[2; 32], &n.to_le_bytes(), &[]).unwrap();
        let o = open(&public, &n.to_le_bytes(), &sig).unwrap();
        assert!(o.valid);
        for i in 0..K {
            let d = o.c.times(&t0[i]);
            largest = (0..N).fold(largest, |m, j| m.max((o.u[i][j] - d[j]).abs()));
        }
        let d = o.c.times(&moved);
        largest_moved = (0..N).fold(largest_moved, |m, j| m.max((o.u[0][j] - d[j]).abs()));
    }
    assert_eq!(largest, B);
    assert!(largest_moved > B);
}

#[test]
fn a_signature_is_valid_under_its_key_and_message_alone() {
    let (pk, sk) = ml_dsa_65::KG::keygen_from_seed(&[1; 32]);
    let public = expand(pk);
    let other = expand(ml_dsa_65::KG::keygen_from_seed(&[3; 32]).0);
    let sig = sk.try_sign_with_seed(&[2; 32], b"a", &[]).unwrap();
    assert!(open(&public, b"a", &sig).unwrap().valid);
    assert!(!open(&public, b"b", &sig).unwrap().valid);
    assert!(!open(&other, b"a", &sig).unwrap().valid);
    assert!(open(&public, b"a", &sig[1..]).is_none());
}

#[test]
fn the_bound_on_z_is_that_of_stock_verifiers() {
    // Under a key with t1 = 0 the commitment is A z, so each z has a signature with no hint.
    let (set, pk) = (Set::MlDsa65, [0; 1952]);
    let (p, public) = (set.params(), PublicKey::expand(set, &pk).unwrap());
    let mu = hash::mu(&public.tr, &[], b"a").unwrap();
    let bound = (p.gamma1 - p.beta) as i32;
    for (v, valid) in [(bound - 1, true), (1 - bound, true), (bound, false), (-bound, false)] {
        let (mut z, mut w1, h) = ([[0; N]; 5], [[0; N]; K], [[false; N]; K]);
        z[4][255] = ring::from_signed(v);
        public.recompute(&[0; 48], &z, &h, &mut w1);
        let mut sig = [0; 3309];
        assert!(encode::sig_encode(set, &hash::commitment_hash(set, &mu, &w1), &z, &h, &mut sig));
        assert!(harness::stock::verdicts(&pk, &[], b"a", &sig).iter().all(|v| v.1 == valid));
        assert_eq!(open(&public, b"a", &sig).unwrap().valid, valid);
    }
}
