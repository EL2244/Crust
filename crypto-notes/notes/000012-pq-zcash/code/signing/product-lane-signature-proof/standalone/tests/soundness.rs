//! Honest proofs verify and have the computed sizes. Planted faults are refused.
mod common;
use common::*;
use standalone::{oracle::*, prover::Faults, setup::*, *};
use std::collections::BTreeMap;

#[test]
fn all_shapes_match_the_computed_parameters() {
    let computed = include_str!("../../parameters.out");
    for n in 0..6 {
        let st = setup(n);
        let (mu, b) = signed(&st, 1, 2, 3);
        let proof = prove(&st, &mu, &b, &mut Coins::system()).unwrap();
        let (s, nonces) = (st.shape, verify(&st, &mu, &proof).unwrap().nonces);
        let line = computed.lines().filter(|l| l.starts_with(&format!("  t, d {} {} ", s.t, s.d))).nth(n % 2).unwrap();
        assert!(line.contains(&format!("kappa {} rho {} A* {} g_q {} ", st.kappa, s.rho, st.kappa + 3 * (s.rho - 1), s.grind)));
        assert!(line.contains(&format!("bytes {} + 292 for {} nonces", 64 + proof.len() - nonces.1, nonces.0)));
    }
}
fn refused(st: &Setup, mu: &[u64; 8], b: &[u64], f: Faults) -> Reject { verify(st, mu, &prove_with(st, mu, b, &mut coins(1), Faults { unchecked: true, ..f }).unwrap()).err().expect("accepted") }

#[test]
fn invalid_witnesses() {
    for n in [2, 3] {
        let st = setup(n);
        let (i, (mu, b)) = (&st.instance, signed(&st, 1, 2, 3));
        let (at, e) = (&i.layout, 20);
        for k in 0..4 { assert!(prove_with(&st, &mu, &b, &mut coins(1), Faults { lie: Some(k), ..Faults::default() }).is_ok()); } // no lie is needed
        let parts = [("t1", at.t1 + 5), ("w1", at.w1 + 5), ("z", at.z + 5), ("u", at.u + 5), ("u of the last row", at.c - 5), ("N at the end", at.c), ("S at the end", at.c + 4), ("slack", at.slack), ("M", at.message), ("first state", at.states),
            ("a later state", at.states + 1000), ("last state", at.steps - 1), ("J", at.j(e)), ("O", at.o(e)), ("P", at.p(e)), ("Z", at.zz(e)), ("N", at.n(e)), ("S", at.n(e) + 4), ("carries", at.carries + 6)];
        for (name, w) in parts {
            let mut bad = b.clone(); bad[w] ^= 2;
            let clauses = i.relation.clauses(&bad, &mu);
            assert_eq!(prove(&st, &mu, &bad, &mut coins(1)), Err(Reject::Witness));
            let (plain, repaired) = (refused(&st, &mu, &bad, Faults::default()), refused(&st, &mu, &bad, Faults { fold: true, ..Faults::default() }));
            println!("k = {}, a bit of {name}: layers, rows, ring {clauses:?}; {plain:?}; with f made to pass, {repaired:?}", i.set.k);
            assert_eq!((plain, repaired), (Reject::InnerProduct, Reject::Fold));
            assert_eq!(refused(&st, &mu, &bad, Faults { cancel: true, ..Faults::default() }), Reject::InnerProduct);
            for k in 0..4 { assert_eq!(refused(&st, &mu, &bad, Faults { lie: Some(k), ..Faults::default() }), Reject::InnerProduct); }
        }
        // A valid signature on another message, under this statement.
        let (_, other) = signed(&st, 1, 9, 3);
        assert_eq!(refused(&st, &mu, &other, Faults::default()), Reject::InnerProduct);
        // All hashes and the sampler are right, but nothing is signed.
        let mut unsigned = b.clone(); unsigned[at.w1] ^= 1; i.derive(&mut unsigned, &mu);
        assert_eq!(i.relation.clauses(&unsigned, &mu), [true, true, false]);
        assert_eq!(refused(&st, &mu, &unsigned, Faults::default()), Reject::InnerProduct);
    }
}
#[test]
fn false_messages_and_triples() {
    let st = setup(2);
    let ((mu, b), none) = (signed(&st, 1, 2, 3), Faults::default);
    for n in 0..21 { assert_eq!(refused(&st, &mu, &b, Faults { triple: Some(n), ..none() }), Reject::InnerProduct); }
    for k in (0..PADS).step_by(7).filter(|k| !st.triples.contains(&k.wrapping_sub(2))) { assert_eq!(refused(&st, &mu, &b, Faults { message: Some(k), ..none() }), Reject::InnerProduct); }
    for k in 0..18 { assert_eq!(refused(&st, &mu, &b, Faults { message_e: Some(k), ..none() }), Reject::InnerProduct); }
    for f in [Faults { triple_e: true, ..none() }, Faults { late: [1, 0], ..none() }, Faults { late: [0, 1 << 50], ..none() }, Faults { e0: true, ..none() }] { assert_eq!(refused(&st, &mu, &b, f), Reject::InnerProduct); }
    assert_eq!(refused(&st, &mu, &b, Faults { nonce: Some((40, Nonce::LeastPlusOne)), ..none() }), Reject::CheckBits);
    assert_eq!(refused(&st, &mu, &b, Faults { pin: true, ..none() }), Reject::Pin);
    assert_eq!(refused(&st, &mu, &b, Faults { e0: true, fold: true, ..none() }), Reject::Fold);
}
#[test]
fn altered_proofs() {
    let st = setup(0);
    let (mu, b) = signed(&st, 1, 2, 3);
    let proof = prove(&st, &mu, &b, &mut coins(1)).unwrap();
    let mut count = BTreeMap::new();
    let flip = |at: usize| { let mut p = proof.clone(); p[at] ^= 1 << (at % 8); verify(&st, &mu, &p).err().expect("accepted") };
    for at in (0..proof.len()).step_by(23) { *count.entry(flip(at)).or_insert(0) += 1; }
    println!("one bit changed in every 23rd byte: {count:?}");
    // Every message moves the later challenges: those before step 8, and an entry of f that the inner product does not read.
    assert!((0..13000).step_by(97).all(|at| matches!(flip(at), Reject::CheckBits | Reject::Encoding)));
    let openings = st.shape.t * (8 * (st.rows + 3) + 32 * st.shape.d);
    assert_eq!(flip(proof.len() - openings - 16 * (st.kappa - 130)), Reject::CheckBits);
    // A message in E has one encoding.
    let packed = ring::pack(&[ring::E::ONE; 2]);
    assert!(ring::unpack(&packed).is_some() && ring::unpack(&[packed[0], packed[1], packed[2], packed[3], packed[4] | 1 << 20]).is_none());
    assert!(ring::unpack(&ring::pack(&[ring::E([ring::Q; 6]); 2])).is_none());
    assert_eq!(verify(&st, &mu, &proof[..proof.len() - 1]).err(), Some(Reject::Encoding));
    assert_eq!(verify(&st, &mu, &[&proof[..], &[0]].concat()).err(), Some(Reject::Encoding));
    // The nonce after the first round of step 2, written in two bytes.
    let first = 32 + 8 * (st.kappa + st.shape.rho - 1);
    let at = first + if proof[first] < 128 { 1 } else { 2 } + 48;
    assert!(proof[at] < 128);
    assert_eq!(verify(&st, &mu, &[&proof[..at], &[proof[at] | 128, 0], &proof[at + 1..]].concat()).err(), Some(Reject::Encoding));
    // Another statement, context, matrix seed or shape number.
    let mut other = mu; other[7] ^= 1;
    assert_eq!(verify(&st, &other, &proof).err(), Some(Reject::CheckBits));
    for s in [Setup::new(st.shape, *b"spend2", [7; 32]), Setup::new(st.shape, *b"spend1", [8; 32]), Setup::new(Shape { number: 9, ..st.shape }, *b"spend1", [7; 32])] { assert_eq!(verify(&s, &mu, &proof).err(), Some(Reject::CheckBits)); }
}
