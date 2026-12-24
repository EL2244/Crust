//! The objects that the other verifier publishes: each is accepted, and each change or forgery meets the check that
//! its row names.
mod common;
use aggregate_flat_reference::{Check, Refusal, derive::derive};
use common::names::{firsts, name};
use common::*;
use std::sync::OnceLock;

/// The failed checks of each row of each set.
fn failures() -> &'static [Vec<Vec<Check>>] {
    static ALL: OnceLock<Vec<Vec<Vec<Check>>>> = OnceLock::new();
    let set =
        |v: &Vector| spread(v.refused.len(), |i| v.verifier.failed(&v.message, &v.refused[i].1).unwrap());
    ALL.get_or_init(|| vectors().iter().map(set).collect())
}

#[test]
fn objects_are_accepted() {
    for v in vectors() {
        assert_eq!(v.verifier.verify(&v.message, &v.object), Ok(v.signers.clone()), "{}", v.name);
        assert_eq!(v.verifier.failed(&v.message, &v.object), Ok(vec![]), "{}", v.name);
    }
}

#[test]
fn each_row_meets_the_check_that_it_names() {
    let mut count = 0;
    for (v, failed) in vectors().iter().zip(failures()) {
        let verdicts = spread(failed.len(), |i| v.verifier.verify(&v.message, &v.refused[i].1));
        for (((row, _, named), failed), verdict) in v.refused.iter().zip(failed).zip(verdicts) {
            assert_eq!(verdict, Err(Refusal::Proof(failed[0])), "{} {row}", v.name);
            assert_eq!(firsts(failed).map(|c| name(c, v.kind)), *named, "{} {row}: {failed:?}", v.name);
            count += 1
        }
    }
    assert_eq!(count, 718)
}

/// A forged object fails at the checks that its row names and at no other, so both verifiers agree on all the rest.
#[test]
fn each_forged_object_fails_at_its_checks_alone() {
    let mut count = 0;
    for (v, failed) in vectors().iter().zip(failures()) {
        for ((row, _, named), failed) in v.refused.iter().zip(failed).filter(|x| x.0.0.starts_with("forged"))
        {
            let mut named = named.to_vec();
            named.dedup();
            assert_eq!(
                failed.iter().map(|&c| name(c, v.kind)).collect::<Vec<_>>(),
                named,
                "{} {row}",
                v.name
            );
            count += 1
        }
    }
    assert_eq!(count, 10)
}

/// Derive gives the published identifiers and headers. The list of 12 keys has a repeated key and absent indices.
#[test]
fn derive_gives_the_published_headers() {
    let mut count = 0;
    for v in vectors() {
        let Verifier::Registered(category, id, header) = &v.verifier else { continue };
        assert_eq!(derive(*category, &slices(&v.keys)), Ok((id.clone(), header.clone())), "{}", v.name);
        count += 1
    }
    assert_eq!(count, 3);
    let Verifier::Registered(_, id, _) = &vectors()[11].verifier else { unreachable!() };
    assert_eq!(harness::hex(&id[..8]), "efa8af9cd934e46a", "the answer of flat 11");
}
