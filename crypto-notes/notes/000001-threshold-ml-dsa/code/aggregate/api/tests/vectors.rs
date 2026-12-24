//! The provers make the stored objects again, and the reference verifier accepts what they make.
mod common;
use aggregate::two_layer::{Aggregator, check_signature, load_for, open, rebuild, register, verify};
use aggregate::*;
use aggregate_reference as reference;
use aggregate_vectors::{FORMS, cases, changed, file, pairs};
use aggregate_verify::prover;
use common::objects::{forged_list, made_again};
use common::*;

fn plain(system: u8) -> Vec<u8> {
    prover::plain_terms(&prover::pins_module().iter().find(|p| p.class == system).unwrap().pin).unwrap()
}

#[test]
fn an_aggregate_is_made_again() {
    assert_eq!(made_again("two-layer", &|name| name == "aggregate-16-each.dat").len(), 1)
}

#[test]
fn the_forged_list_is_made_again() {
    assert!(forged_list() == include_bytes!("../../verify/vectors/forged-28.trc"))
}

#[test]
#[cfg_attr(not(target_feature = "avx512vbmi2"), ignore = "takes minutes without vector instructions")]
fn headers_and_aggregates_are_made_again() {
    let wanted = |name: &str| {
        name.ends_with("-each.dat") || ["header", "id", "list"].iter().any(|k| name.starts_with(k))
    };
    assert_eq!(FORMS.map(|form| made_again(form, &wanted).len()), [29, 9, 8, 6, 3])
}

/// A run on own messages: the reference verifier accepts the inner proof and both aggregates, and the digest words are
/// those of the plain definition. Each twin moves one bit.
fn both_verifiers(t: usize, n: usize, nu: u32, system: u8) {
    let (keys, body) = (signers(5, n), |i: usize| text(&vec![i as u8; 1 + i % 190]));
    let at: Vec<usize> = indices(t, n.min(4032));
    let run = run_two_layer(&keys, core::slice::from_ref(&at), &body);
    let header = reference::register::open(&run.header, run.id[..].try_into().unwrap()).unwrap();
    let formatted: Vec<_> = at.iter().map(|&i| body(i).formatted()).collect();
    let listed: Vec<_> = at.iter().zip(&formatted).map(|(&i, m)| (i, &m[..])).collect();
    let part = |kind: &str| file("two-layer", kind, &nu.to_string());
    let tables =
        reference::inner::Tables::load(&part("kw0"), &part("kw1"), &part("clear-at"), &plain(system))
            .unwrap();
    let (inner, terms) = (&run.inner[0], [reference::tables::load(&plain(system)).unwrap()]);
    assert_eq!(reference::inner::check_inner(&header, &listed, inner, &tables), Ok(at.clone()));
    for bytes in &run.aggregates {
        assert_eq!(reference::aggregate::verify_each(&header, &terms, &[&listed], bytes), Ok(listed.clone()));
        let mut moved = bytes.clone();
        moved[bytes.len() / 2] ^= 1;
        assert!(reference::aggregate::verify_each(&header, &terms, &[&listed], &moved).is_err())
    }

    let mut sum = aggregate_digest::Sum::zero();
    for &i in &at {
        let address = aggregate_digest::address(&keys[i].public_key());
        let matrix = aggregate_digest::matrix_of(&aggregate_digest::stream(&address)).unwrap();
        sum.add(&matrix, &aggregate_digest::pack(&keys[i].sign(&body(i).ctx, &body(i).body)).unwrap())
    }
    let digest = sum.round().to_bytes();
    let start = inner.windows(64).position(|w| w == &digest[..64]).expect("the proof holds the digest");
    assert!(inner[start..][..digest.len()] == digest);
    let h = open(&run.header, &Id::trusted(&run.id).unwrap()).unwrap();
    let (aggregator, list) = (Aggregator::new(&h, threads()).unwrap(), pair_list(&at, &body));
    let mut moved = inner.clone();
    moved[start + digest.len() / 2] ^= 1;
    assert!(aggregator.check_inner(&list, inner).is_ok());
    assert_eq!(
        aggregator.check_inner(&list, &moved).unwrap_err(),
        Refusal::Proof(Failure::Check(Check::InnerProof))
    );
    assert!(reference::inner::check_inner(&header, &listed, &moved, &tables).is_err())
}

/// The reference verifier accepts both aggregates over four inner proofs, and refuses them for another order of messages.
fn both_verifiers_on_four(n: usize, system: u8) {
    let (keys, body) = (signers(6, n), |i: usize| text(&vec![i as u8; 1 + i % 190]));
    let at = indices(24, n);
    let cut = if n > 4032 { groups(&at, 4032, 6) } else { groups(&at, n, 6) };
    let run = run_two_layer(&keys, &cut[..4], &body);
    let header = reference::register::open(&run.header, run.id[..].try_into().unwrap()).unwrap();
    let formatted: Vec<_> = cut[..4].concat().iter().map(|&i| (i, body(i).formatted())).collect();
    let mut listed: Vec<_> = formatted.iter().map(|(i, m)| (*i, &m[..])).collect();
    let terms = [reference::tables::load(&plain(system)).unwrap()];
    for (bytes, byte) in run.aggregates.iter().zip([system, system + 2]) {
        assert_eq!(bytes[0], byte);
        assert_eq!(reference::aggregate::verify_each(&header, &terms, &[&listed], bytes), Ok(listed.clone()));
        let last = listed.len() - 1;
        (listed[last].1, listed[last - 1].1) = (listed[last - 1].1, listed[last].1);
        assert!(reference::aggregate::verify_each(&header, &terms, &[&listed], bytes).is_err());
        (listed[last].1, listed[last - 1].1) = (listed[last - 1].1, listed[last].1)
    }
}
#[test]
#[cfg_attr(not(target_feature = "avx512vbmi2"), ignore = "takes minutes without vector instructions")]
fn both_verifiers_on_four_proofs() {
    both_verifiers_on_four(40, 20);
    both_verifiers_on_four(300, 28);
    both_verifiers_on_four(4400, 52)
}

#[test]
fn both_verifiers_at_256_slots() {
    both_verifiers(30, 40, 8, 16)
}
#[test]
#[cfg_attr(not(target_feature = "avx512vbmi2"), ignore = "takes minutes without vector instructions")]
fn both_verifiers_at_1024_and_4096_slots() {
    both_verifiers(200, 300, 10, 24);
    both_verifiers(700, 1100, 12, 48)
}

#[test]
fn inner_cases() {
    let id = Id::trusted(&file("two-layer", "id", "253")).unwrap();
    let aggregator =
        Aggregator::new(&open(&file("two-layer", "header", "253"), &id).unwrap(), threads()).unwrap();
    for c in cases("two-layer").counted("inner_cases", 16) {
        let bytes = changed("two-layer", "inner", c);
        let got = match c.get("lists").list() {
            [] => aggregator.check_inner(&message(&Text::of_case(c)), &bytes),
            lists => {
                let own = pairs("two-layer", &lists[0]);
                aggregator
                    .check_inner(&PairList::new(own.iter().map(|p| (p.0, message(&p.1)))).unwrap(), &bytes)
            }
        };
        let name = |e| if let Refusal::Proof(_) = e { "Proof".to_string() } else { format!("{e:?}") };
        let verdict = got.map_or_else(name, |p| format!("accept {}", p.indices().count()));
        let signers = c.get("signers").number().map_or(String::new(), |n| format!(" {n}"));
        assert_eq!(verdict, c.get("verdict").text().to_string() + &signers, "{}", c.get("case").text())
    }
}
/// Registration takes distinct keys and refuses a copy. A forged signature or another message is refused
/// before a proof. The last check changes list and bitmap together, so it shows no binding of the list alone.
#[test]
fn registration_and_signatures() {
    let signers = signers(9, 4);
    let mut listed = list(&signers);
    let keys = register(&listed, Salt::Hashed, &Threads).unwrap();
    assert!(rebuild(&listed, keys.header(), &Threads).is_ok());
    listed.swap(0, 1);
    assert_eq!(rebuild(&listed, keys.header(), &Threads).unwrap_err(), ListError::OtherHeader);
    listed[3] = listed[1].clone();
    assert_eq!(register(&listed, Salt::Hashed, &Threads).unwrap_err(), ListError::Duplicate(1, 3));

    let (t, m) = (text(b"m"), message(&text(b"m")));
    let sig = signers[2].sign(&t.ctx, &t.body);
    assert!(check_signature(&keys, &m, 2, &sig).is_ok());
    assert_eq!(check_signature(&keys, &m, 1, &sig).unwrap_err(), BadSignature::Signature);
    assert_eq!(check_signature(&keys, &m, 4, &sig).unwrap_err(), BadSignature::Index);
    assert_eq!(check_signature(&keys, &message(&text(b"n")), 2, &sig).unwrap_err(), BadSignature::Signature);
    for at in [0, 48, 3000, 3308] {
        let mut forged = sig.clone();
        forged[at] ^= 1;
        assert_eq!(check_signature(&keys, &m, 2, &forged).unwrap_err(), BadSignature::Signature)
    }
    let (h, stored) = (keys.header(), file("two-layer", "aggregate", "16"));
    let cut = [&stored[..2], &[1], &stored[34..]].concat();
    assert!(
        verify(&load_for(h), h, &message(&text(&[0x5e; 32])), &cut, ANY).is_err(),
        "a proof under another list"
    )
}
