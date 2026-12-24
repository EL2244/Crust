//! The test on listed keys: what it refuses, what it takes, and keys that it takes although anyone signs under them.
use mldsa::encode::{pk_encode, unpack};
use mldsa::listed::filled;
use mldsa::{MAX_K, MAX_L, PublicKey, Set, hash, keygen, verify};

const SETS: [Set; 3] = [Set::MlDsa44, Set::MlDsa65, Set::MlDsa87];

fn key(set: Set, seed: u32) -> Vec<u8> {
    let (mut pk, mut sk, mut xi) = (vec![0; set.pk_len()], vec![0; set.sk_len()], [0; 32]);
    xi[..4].copy_from_slice(&seed.to_le_bytes());
    assert!(keygen(set, &xi, &mut pk, &mut sk));
    pk
}

/// The key whose coefficients of t1 all have one value.
fn flat(set: Set, value: u32) -> Vec<u8> {
    let mut pk = vec![0; set.pk_len()];
    pk_encode(set, &[7; 32], &[[value; 256]; MAX_K], &mut pk);
    pk
}

/// How many of 20 messages get a valid signature with z = 0 and high bits that all have one value.
fn signed_by_anyone(set: Set, pk: &[u8], high: u32) -> usize {
    let (public, w1) = (PublicKey::expand(set, pk).unwrap(), [[high; 256]; MAX_K]);
    let signs = |message: &[u8; 1]| {
        let c = hash::commitment_hash(set, &hash::mu(&public.tr, b"", message).unwrap(), &w1);
        let mut sig = vec![0; set.sig_len()];
        public.assemble(&c, &[[0; 256]; MAX_L], &w1, &mut sig) && verify(set, pk, b"", message, &sig)
    };
    (0..20).filter(|&m| signs(&[m])).count()
}

#[test]
fn blank_keys_verify_for_anyone_and_are_refused() {
    for set in SETS {
        let honest = key(set, 1);
        assert_eq!(signed_by_anyone(set, &honest, 0), 0);
        for byte in [0, 255] {
            let blank = vec![byte; set.pk_len()];
            let seeded = [&honest[..32], &blank[32..]].concat();
            let half = set.pk_len() / 2;
            let mixed = [&blank[..half], &vec![!byte; set.pk_len() - half][..]].concat();
            assert_eq!((signed_by_anyone(set, &blank, 0), signed_by_anyone(set, &seeded, 0)), (20, 20));
            assert!(!filled(set, &blank) && !filled(set, &seeded) && !filled(set, &mixed));
        }
    }
}

#[test]
fn each_hole_of_123_bytes_is_refused() {
    for set in SETS {
        let honest = key(set, 2);
        for byte in [0, 255] {
            for at in 32..=set.pk_len() - 123 {
                let mut holed = honest.clone();
                holed[at..at + 123].fill(byte);
                assert!(!filled(set, &holed));
            }
        }
    }
}

#[test]
fn the_bound_is_96_over_all_rows_and_both_values() {
    for set in SETS {
        let k = set.params().k;
        for (count, taken) in [(96, true), (97, false)] {
            let (mut t1, mut pk) = ([[500; 256]; MAX_K], vec![0; set.pk_len()]);
            for i in 0..count {
                t1[i % k][255 - i] = [0, 1023][i / k % 2];
            }
            pk_encode(set, &[0; 32], &t1, &mut pk);
            assert_eq!(filled(set, &pk), taken);
        }
        for value in [1, 1022] {
            assert!(filled(set, &flat(set, value)));
        }
    }
}

#[test]
fn keys_from_key_generation_pass_and_other_lengths_do_not() {
    for set in SETS {
        let mut most = 0;
        for seed in 0..300 {
            let pk = key(set, seed);
            assert!(filled(set, &pk));
            let ends = |r: usize| unpack(&pk, 32 + 320 * r, 10).into_iter().filter(|v| v % 1023 == 0).count();
            most = most.max((0..set.params().k).map(ends).sum());
        }
        assert!(most <= 12);
        let pk = key(set, 3);
        assert!(!filled(set, &pk[1..]) && !filled(set, &[&pk[..], &[1]].concat()) && !filled(set, &[]));
    }
}

/// A key can be chosen so that it passes and has no secret: the test is for slips.
#[test]
fn chosen_keys_pass_although_anyone_signs() {
    for set in SETS {
        let p = set.params();
        let (ones, halves) = (flat(set, 1), flat(set, 512));
        assert!(filled(set, &ones) && filled(set, &halves));
        assert!(signed_by_anyone(set, &ones, 0) > 0);
        assert!(signed_by_anyone(set, &halves, p.tau as u32 % 2 * p.cells / 2) > 0);
    }
}
