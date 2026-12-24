//! The stored forms of the owner's keys, and its test of the secret key.
#[path = "common/record.rs"]
mod record;

use mldsa::Set::MlDsa65;
use mldsa::encode::{sk_decode, sk_encode};
use nunatak_cores::Abort;
use nunatak_cores::import::{keep, keep_link, read_link, split, test_copy};
use nunatak_cores::profile::{Form, Profile};
use seed_engine::hash;
use seed_engine::keys::{Long, Terms};

fn key(seed: u8) -> (Vec<u8>, [u8; 64]) {
    let (mut pk, mut sk) = (vec![0; MlDsa65.pk_len()], vec![0; MlDsa65.sk_len()]);
    assert!(mldsa::keygen(MlDsa65, &[seed; 32], &mut pk, &mut sk));
    (sk, mldsa::hash::tr(&pk))
}

fn row() -> Profile {
    Profile::row(Form::Exact, 1, 3, 3).unwrap()
}

/// The changed keys end with their digests, so the tests of step 1 refuse them.
#[test]
fn a_false_key_and_another_key_are_refused_beside_the_true_one() {
    let (p, (sk, tr), (other, its)) = (row(), key(1), key(2));
    let test = |sk: &[u8], tr| test_copy(&p, &keep(sk), tr);
    assert_eq!([test(&sk, &tr), test(&other, &its)], [Ok(()), Ok(())]);
    assert_eq!(test(&other, &tr), Err(Abort::Order));
    let mut last = tr;
    last[63] ^= 1;
    assert_eq!(test(&sk, &last), Err(Abort::Order));
    assert_eq!(test_copy(&Profile { f: 2, ..p }, &keep(&sk), &tr), Err(Abort::Order));
    for torn in [&sk[1..], &sk[..sk.len() - 1], &[&sk[..], &[0]].concat()] {
        assert_eq!(test(torn, &tr), Err(Abort::Malformed));
    }
    // rho, tr, s_1, s_2 and t_0.
    for at in [0, 64, 130, 800, 4000] {
        let mut torn = sk.clone();
        torn[at] ^= 1;
        assert_eq!(test(&torn, &tr), Err(Abort::Malformed), "{at}");
    }
}

/// A fault turns a bit of K, or one bit at the same place of s_2 and t_0. Step 1 passes the first always and the
/// second by the value of these bits, as the twin with a new digest shows. The stored digest refuses all of them.
#[test]
fn faults_in_the_store_get_one_verdict() {
    let ((sk, tr), record) = (key(1), record::Record::dealt(3));
    let terms = record.named(&Terms { n: 3, f: 1, holders: [0; 64], long: Long::Aes, slots: 1 });
    let ends = |kept: &[u8]| {
        let names = (&record.kems[..], &[9; 64], &[5; 64]);
        [test_copy(&row(), kept, &tr).err(), split(&row(), &terms, names, kept, &[1; 64]).err()]
    };
    let turned = |bits: &[usize]| {
        let mut kept = keep(&sk).to_vec();
        bits.iter().for_each(|b| kept[b / 8] ^= 1 << (b % 8));
        (ends(&kept), ends(&keep(&kept[..sk.len()])))
    };
    assert_eq!(turned(&[]), ([None; 2], [None; 2]));
    assert_eq!(turned(&[8 * 40]), ([Some(Abort::Malformed); 2], [None; 2]));
    let (s2, t0, mut passed) = (8 * (128 + 5 * 128), 8 * (128 + 11 * 128), 0);
    for i in 0..64 {
        let (stored, anew) = turned(&[s2 + 4 * i, t0 + 13 * i]);
        assert_eq!(stored, [Some(Abort::Malformed); 2]);
        passed += (anew == [None; 2]) as usize;
    }
    assert!(passed > 10 && passed < 54, "{passed}");
    // The digest itself, a bare key, and a key under the label of the other one.
    assert_eq!(turned(&[8 * sk.len() + 511]).0, [Some(Abort::Malformed); 2]);
    assert_eq!([ends(&sk), ends(&keep_link(&sk)), ends(&[])], [[Some(Abort::Malformed); 2]; 3]);
}

#[test]
fn the_key_of_the_links_is_read_whole() {
    let kept = keep_link(&[7; 40]);
    assert_eq!(read_link(&kept), Ok(&[7; 40][..]));
    for at in [0, 39, 40, 103] {
        let mut torn = kept.to_vec();
        torn[at] ^= 1;
        assert_eq!(read_link(&torn), Err(Abort::Malformed));
    }
    for other in [&kept[1..], &kept[..103], &keep(&[7; 40]), &[]] {
        assert_eq!(read_link(other), Err(Abort::Malformed));
    }
    let end = |label| [&[7; 40][..], &hash::digest(label, &[&[7; 40]])].concat();
    assert!(
        kept[..] == end("nunatak-cores/link-key") && keep(&[7; 40])[..] == end("nunatak-cores/owner-key")
    );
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
        assert_eq!(test_copy(&row(), &keep(&sk), &s.tr), end);
    }
}
