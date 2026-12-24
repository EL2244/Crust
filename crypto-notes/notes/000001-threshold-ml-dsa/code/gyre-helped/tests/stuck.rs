//! A stuck random source at a signer: two nonces drawn from one seed differ, since each hashes a count, so one
//! hand-off is taken once. Without the count the same bytes are taken twice and two challenges meet one nonce, which
//! gives s1.
mod common;
use common::*;
use gyre_helped::hash::digest;
use gyre_helped::sign::Signer;
use gyre_helped::wire::Abort;

#[test]
fn a_stuck_source_repeats_no_nonce_and_no_take() {
    let (s, h) = ([0u32, 1, 2], [0u32, 1, 2, 3, 4]);
    let dealt = deal(Shape::a(3, 5, 1), "stuck");
    let mut batch = prepare(&dealt, "stuck", 1);
    let mut senders = senders(&dealt, &mut batch);
    let mut signers = dealt.signers();
    // The source is stuck: two calls of nonce with one seed give two nonces.
    let first = request(&dealt, &mut signers, &[0], &s, &h, "stuck", 1);
    let again = request(&dealt, &mut signers, &[0], &s, &h, "stuck", 1);
    for q in 0..s.len() {
        assert_ne!(first.nonces[q], again.nonces[q], "signer {q}");
    }
    let (handed, _) = hand_off(&dealt, &batch, &mut senders, &mut signers, &first).unwrap();
    let public = &dealt.public;
    // The take inside hand_off used each signer's nonce; the same bytes again find it struck.
    for (q, &j) in s.iter().enumerate() {
        assert_eq!(signers[j as usize].take(public, &handed.takes[q]), Err(Abort::Nonce), "signer {j}");
    }
}

/// The last count gives no nonce, and the refusal leaves the count, the attempts and the live nonces as they were. The
/// twins are the two counts before it, which give nonces.
#[test]
fn the_last_count_gives_no_nonce() {
    let (s, h) = ([0u32, 1, 2], [0u32, 1, 2, 3, 4]);
    let dealt = deal(Shape::a(3, 5, 1), "last");
    let mut batch = prepare(&dealt, "last", 2);
    let mut senders = senders(&dealt, &mut batch);
    let mut signers = dealt.signers();
    signers[0] = Signer::resume(dealt.holder(0), u64::MAX - 2);
    let first = request(&dealt, &mut signers, &[0], &s, &h, "last", 1);
    let second = request(&dealt, &mut signers, &[1], &s, &h, "last", 2);
    hand_off(&dealt, &batch, &mut senders, &mut signers, &first).unwrap();
    let names = signers[0].names();
    assert_eq!((signers[0].issued(), names.len()), (u64::MAX, 1));
    // The nonce that a count gives on the seed below.
    let (seed, private) = ([7; 32], dealt.holder(0).holders()[0]);
    let at =
        |count: u64| digest(b"gyre-helped/signer-nonce", &[&private, &[0; 4], &seed, &count.to_le_bytes()]);
    assert_eq!(Signer::resume(dealt.holder(0), 5).nonce(&seed), Ok(at(5)));
    for _ in 0..2 {
        assert_eq!(signers[0].nonce(&seed), Err(Abort::Rule));
        assert_eq!((signers[0].issued(), signers[0].names()), (u64::MAX, names.clone()));
    }
    assert!(!signers[0].forget_nonce(&at(u64::MAX)));
    hand_off(&dealt, &batch, &mut senders, &mut signers, &second).unwrap();
    assert_eq!(signers[0].held(), 2);
}
