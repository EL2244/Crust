//! The owner's split, its test of a copy and a holder's test of a string leave no part of the key on the stack.
#![cfg(target_os = "linux")]
#[path = "../../common/ct/tests/support/left.rs"]
mod left;
#[path = "common/record.rs"]
mod record;

use mldsa::Set::MlDsa65;
use nunatak_cores::import::{holds, keep, split, take};
use nunatak_cores::profile::{Form, Profile};
use record::Record;
use seed_engine::keys::{Long, Terms};
use std::hint::black_box;

#[test]
fn a_split_wipes_its_frames() {
    let (p, record) = (Profile::packed(Form::Coarse, 2, 1).unwrap(), Record::dealt(7));
    let t = record.named(&Terms { n: p.n, f: p.f, holders: [0; 64], long: Long::Aes, slots: p.slots });
    let (mut pk, mut sk) = (vec![0; MlDsa65.pk_len()], vec![0; MlDsa65.sk_len()]);
    assert!(mldsa::keygen(MlDsa65, &[3; 32], &mut pk, &mut sk));
    let (kept, names) = (keep(&sk), (&record.kems[..], &[9; 64], &[1; 64]));
    let left = left::left(|| drop(split(&p, &t, names, &kept, &[2; 64]).unwrap()));
    assert!(left.wiped(), "{left:?}");
}

#[test]
fn the_test_of_a_copy_wipes_its_frames() {
    let (mut pk, mut sk) = (vec![0; MlDsa65.pk_len()], vec![0; MlDsa65.sk_len()]);
    assert!(mldsa::keygen(MlDsa65, &[3; 32], &mut pk, &mut sk));
    let (p, tr) = (Profile::row(Form::Exact, 1, 3, 3).unwrap(), mldsa::hash::tr(&pk));
    let kept = keep(&sk);
    let left = left::left(|| nunatak_cores::import::test_copy(&p, &kept, &tr).unwrap());
    assert!(left.wiped(), "{left:?}");
}

#[test]
fn the_test_of_a_string_wipes_its_frames() {
    let (p, record) = (Profile::row(Form::Exact, 1, 3, 3).unwrap(), Record::dealt(3));
    let t = Terms { n: p.n, f: p.f, holders: [0; 64], long: Long::Aes, slots: p.slots };
    let k = record.deal(&t, &[1; 64]).remove(0);
    let (mut pk, mut sk) = (vec![0; MlDsa65.pk_len()], vec![0; MlDsa65.sk_len()]);
    assert!(mldsa::keygen(MlDsa65, &[3; 32], &mut pk, &mut sk));
    let b = split(&p, &k.terms, (&record.kems, &[9; 64], &k.name), &keep(&sk), &[2; 64]).unwrap().remove(0);
    let share = take(&p, (&[9; 64], &[]), record.with(&k), &pk, &b, &[2; 32]).unwrap();
    let left = left::left(|| assert!(holds(&share, &k, &b)));
    assert!(left.wiped(), "{left:?}");
    // A torn string does not reach the wipe of Share::fits. The call runs below some room, where the search reads.
    let left = left::left(|| {
        let room = black_box([0u8; 4096]);
        assert!(!holds(&share, &k, &b[1..]));
        black_box(&room);
    });
    assert!(left.bytes < 256, "{left:?}");
}
