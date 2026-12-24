//! The tools of the attacker and the judge, on stock keys.
#[allow(dead_code)]
#[path = "common/judge.rs"]
mod judge;

use attacks_earned::algebra::quotients;
use attacks_earned::source;
use mldsa::Set;

#[test]
fn the_judge_takes_the_true_key_and_no_other() {
    for set in [Set::MlDsa65, Set::MlDsa87] {
        let (mut pk, mut sk) = (vec![0; set.pk_len()], vec![0; set.sk_len()]);
        assert!(mldsa::sign::keygen(set, &source("stock", 0, 0), &mut pk, &mut sk));
        let mut s1 = mldsa::encode::sk_decode(set, &sk).s1[..set.params().l].to_vec();
        assert!(judge::forges(&pk, &s1));
        s1[0][0] = mldsa::ring::add(s1[0][0], 1);
        assert!(!judge::forges(&pk, &s1));
    }
}

#[test]
fn quotients_undo_a_product() {
    let m = (1 << 20) - 3;
    let bytes: [u8; 512] = source("quotient", 0, 0);
    let d: [i64; 256] = std::array::from_fn(|i| i64::from(bytes[i] % 3) - 1);
    let x: [i64; 256] = std::array::from_fn(|i| i64::from(bytes[256 + i]) * 4000);
    let term = |i: usize, j: usize| if i >= j { d[i - j] * x[j] } else { -d[256 + i - j] * x[j] };
    let a: [i64; 256] = std::array::from_fn(|i| (0..256).map(|j| term(i, j)).sum());
    assert_eq!(quotients(&d, &[a], m), Some(vec![x]));
}
