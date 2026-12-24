//! The owner's stored form of the secret key, and its test.
mod common;

use common::keys::Record;
use harness::seed::Seeds;
use mldsa::Set::MlDsa65;
use mldsa::encode::{sk_decode, sk_encode};
use seed_engine::hash;
use seed_engine::keys::Long;
use yedoma::Abort;
use yedoma::import::{keep, split};
use yedoma::profile::Profile;

fn key(seed: u8) -> (Vec<u8>, [u8; 64]) {
    let (mut pk, mut sk) = (vec![0; MlDsa65.pk_len()], vec![0; MlDsa65.sk_len()]);
    assert!(mldsa::keygen(MlDsa65, &[seed; 32], &mut pk, &mut sk));
    (sk, mldsa::hash::tr(&pk))
}

/// The test on a key with a digest that fits.
fn test_copy(p: &Profile, sk: &[u8], tr: &[u8; 64]) -> Result<(), Abort> {
    yedoma::import::test_copy(p, &keep(sk), tr)
}

/// A changed K, and one bit turned at one place of s_2 and t_0, pass all tests on the key. The digest refuses them.
#[test]
fn the_digest_sees_each_change() {
    let (p, (sk, tr)) = (Profile::least(1), key(1));
    let (kept, mut k, mut s) = (keep(&sk), sk.clone(), sk_decode(MlDsa65, &sk));
    assert!(kept[..sk.len()] == sk && kept[sk.len()..] == hash::digest("yedoma/kept", &[&sk]));
    k[32] ^= 1;
    let at = (0..256).find(|&i| s.s2[0][i] == 1 && s.t0[0][i] % 2 == 1 && s.t0[0][i] < 4000).unwrap();
    (s.s2[0][at], s.t0[0][at]) = (2, s.t0[0][at] + 1);
    let mut turned = sk.clone();
    sk_encode(MlDsa65, &s, &mut turned);
    assert_eq!((0..sk.len()).map(|i| (sk[i] ^ turned[i]).count_ones()).sum::<u32>(), 2);
    let terms = Record::run(3, Seeds::Run(0)).named(&common::terms(&p, Long::Aes));
    let names = (&Record::run(3, Seeds::Run(0)).kems[..], common::OWNER, &[1; 64]);
    let both =
        |b: &[u8]| [yedoma::import::test_copy(&p, b, &tr).err(), split(&p, &terms, names, b, &[2; 64]).err()];
    assert_eq!(both(&kept), [None; 2]);
    for changed in [k, turned] {
        assert_eq!(both(&keep(&changed)), [None; 2]);
        assert_eq!(both(&[&changed, &kept[sk.len()..]].concat()), [Some(Abort::Malformed); 2]);
    }
    let mut end = kept.to_vec();
    *end.last_mut().unwrap() ^= 1;
    for b in [&end, &sk, &kept[..63], &[]] {
        assert_eq!(both(b), [Some(Abort::Malformed); 2]);
    }
}

#[test]
fn a_torn_copy_and_another_key_are_refused_beside_the_true_copy() {
    let (p, (sk, tr), (other, its)) = (Profile::least(1), key(1), key(2));
    assert_eq!([test_copy(&p, &sk, &tr), test_copy(&p, &other, &its)], [Ok(()), Ok(())]);
    assert_eq!(test_copy(&p, &other, &tr), Err(Abort::Order));
    let mut last = tr;
    last[63] ^= 1;
    assert_eq!(test_copy(&p, &sk, &last), Err(Abort::Order));
    assert_eq!(test_copy(&Profile { t: 2, ..p }, &sk, &tr), Err(Abort::Order));
    for torn in [&sk[1..], &sk[..sk.len() - 1], &[&sk[..], &[0]].concat()] {
        assert_eq!(test_copy(&p, torn, &tr), Err(Abort::Malformed));
    }
    // rho, tr, s_1, s_2 and t_0.
    for at in [0, 64, 130, 800, 4000] {
        let mut torn = sk.clone();
        torn[at] ^= 1;
        assert_eq!(test_copy(&p, &torn, &tr), Err(Abort::Malformed), "{at}");
    }
    let mut twice = sk.clone();
    [2000, 3000].into_iter().for_each(|at| twice[at] ^= 1);
    assert_eq!(test_copy(&p, &twice, &tr), Err(Abort::Malformed));
}

/// t_0 and tr fit the changed key, so only the test on the range can refuse it.
#[test]
fn a_coefficient_outside_the_range_is_refused_beside_one_at_its_end() {
    for (value, end) in [(4, Ok(())), (5, Err(Abort::Malformed))] {
        let (mut sk, mut pk) = (key(1).0, vec![0; MlDsa65.pk_len()]);
        let mut s = sk_decode(MlDsa65, &sk);
        s.s2[5][255] = mldsa::Q - value;
        mldsa::sample::expand_a(MlDsa65, &s.rho).times(&s.s1, &mut s.t0);
        (0..6).for_each(|i| mldsa::ring::add_assign(&mut s.t0[i], &s.s2[i]));
        mldsa::sign::split_public(MlDsa65, &s.rho, &mut s.t0, &mut pk);
        s.tr = mldsa::hash::tr(&pk);
        sk_encode(MlDsa65, &s, &mut sk);
        assert_eq!(test_copy(&Profile::least(1), &sk, &s.tr), end);
    }
}
