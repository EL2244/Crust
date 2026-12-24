//! The owner's split, its stored key with its test, a holder's test of a string and the digest beside a report leave no part of
//! the key on the stack.
#![cfg(target_os = "linux")]
mod common;
#[path = "../../common/ct/tests/support/left.rs"]
mod left;

use common::keys::Record;
use harness::seed::Seeds;
use mldsa::Set::MlDsa65;
use seed_engine::keys::Long;
use yedoma::import::{keep, split};
use yedoma::profile::Profile;

#[test]
fn a_split_wipes_its_frames() {
    let (p, record) = (Profile::packed(2), Record::dealt(7, Seeds::Run(0)));
    let t = record.named(&common::terms(&p, Long::Aes));
    let (mut pk, mut sk) = (vec![0; MlDsa65.pk_len()], vec![0; MlDsa65.sk_len()]);
    assert!(mldsa::keygen(MlDsa65, &[3; 32], &mut pk, &mut sk));
    let kept = keep(&sk);
    let left =
        left::left(|| drop(split(&p, &t, (&record.kems, &[9; 64], &[1; 64]), &kept, &[2; 64]).unwrap()));
    assert!(left.wiped(), "{left:?}");
}

#[test]
fn the_test_of_a_copy_wipes_its_frames() {
    let (mut pk, mut sk) = (vec![0; MlDsa65.pk_len()], vec![0; MlDsa65.sk_len()]);
    assert!(mldsa::keygen(MlDsa65, &[3; 32], &mut pk, &mut sk));
    let left = left::left(|| drop(keep(&sk)));
    assert!(left.wiped() && left.depth > 1 << 16, "{left:?}");
    let (p, tr, kept) = (Profile::least(1), mldsa::hash::tr(&pk), keep(&sk));
    let left = left::left(|| yedoma::import::test_copy(&p, &kept, &tr).unwrap());
    assert!(left.wiped(), "{left:?}");
}

#[test]
fn the_test_of_a_string_wipes_its_frames() {
    use yedoma::import::{handed, holds, matched, take};
    let (p, record) = (Profile::packed(1), Record::dealt(4, Seeds::Run(0)));
    let (mut pk, mut sk) = (vec![0; MlDsa65.pk_len()], vec![0; MlDsa65.sk_len()]);
    assert!(mldsa::keygen(MlDsa65, &[3; 32], &mut pk, &mut sk));
    let keys = record.deal(&common::terms(&p, Long::Aes), &[1; 64]).remove(0);
    let dealt =
        split(&p, &keys.terms, (&record.kems, &[9; 64], &keys.name), &keep(&sk), &[2; 64]).unwrap().remove(0);
    let share = take(&p, (&[9; 64], &[]), record.with(&keys), &pk, &dealt).unwrap();
    // On a torn string Share::fits is not reached, so only the wipe of holds goes 64 KiB deep.
    for (string, good) in [(&dealt[..], true), (&dealt[..dealt.len() - 1], false)] {
        let left = left::left(|| assert_eq!(holds(&share, &keys, string), good));
        assert!(left.wiped() && left.depth > 1 << 16, "{left:?}");
    }
    let digest = Box::new(handed(&share));
    let left = left::left(|| assert!(matched(&dealt, 0, &digest[..])));
    assert!(left.wiped() && left.depth > 1 << 16, "{left:?}");
    let left = left::left(|| drop(handed(&share)));
    assert!(left.wiped() && left.depth > 1 << 16, "{left:?}");
}
