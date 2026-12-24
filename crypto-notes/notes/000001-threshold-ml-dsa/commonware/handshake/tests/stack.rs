//! Making an identity leaves no piece of its key on the stack, and signing none of the signature. A move of the
//! identity, of a draw or of a session key copies no secret. The steps wipe the frames of the KEM.
#![cfg(target_os = "linux")]
#[path = "../../../code/common/ct/tests/support/left.rs"]
mod left;
use chain_handshake::{
    Draw, Identity,
    composite::{self, EK},
    dial_end, dial_start,
    forms::{self, Stock},
    hash, listen_end, listen_start,
};
use mldsa::{PublicKey, Set, SigningKey};
use std::{fs::File, hint::black_box, os::unix::fs::FileExt};

#[test]
fn making_an_identity_wipes_its_frames() {
    for set in [Set::MlDsa44, Set::MlDsa65, Set::MlDsa87] {
        let mut kept = None;
        let left = left::left(|| kept = Some(Box::new(Stock::new(set, &[7; 32], true).unwrap())));
        assert!(left.wiped() && left.bytes < 256, "{left:?}");
    }
}

#[test]
fn signing_wipes_its_frames() {
    for set in [Set::MlDsa44, Set::MlDsa65, Set::MlDsa87] {
        let pair = |i| {
            let (mut public, mut secret) = (vec![0; set.pk_len()], vec![0; set.sk_len()]);
            assert!(mldsa::keygen(set, &[i; 32], &mut public, &mut secret));
            (SigningKey::expand(set, &secret).unwrap(), PublicKey::expand(set, &public).unwrap())
        };
        let ((key, own), (_, other)) = (pair(1), pair(2));
        for (public, passes) in [(&own, true), (&other, false)] {
            let left = left::left(|| assert_eq!(forms::sign(&key, public, b"space", b"m").is_some(), passes));
            assert!(left.wiped() && left.bytes < 256, "{left:?}");
        }
    }
}

static ENTROPY: [u8; 32] = *b"these bytes stand for the source";
static HEDGE: [u8; 32] = *b"AND THESE ONES STAND FOR A HEDGE";

/// A draw that is filled in place.
#[inline(never)]
fn draw() -> Draw {
    let mut draw = Draw { entropy: Default::default(), hedge: Default::default(), time: 0 };
    draw.entropy.copy_from_slice(black_box(&ENTROPY));
    draw.hedge.copy_from_slice(black_box(&HEDGE));
    draw
}

/// Calls f below some room, so that its first frames are read and the read does not overwrite them.
#[inline(never)]
fn below(f: &mut dyn FnMut()) {
    let room = [0u8; 4096];
    black_box(&room);
    black_box(f)();
    black_box(&room);
}

/// Whether eight bytes of one of these secrets stay below the caller of f.
fn stays(secrets: &[&[u8; 32]], mut f: impl FnMut() + Send) -> bool {
    let mut found = false;
    left::left(|| {
        let (memory, mut stack) = (File::open("/proc/self/mem").unwrap(), vec![0; 1 << 20]);
        below(&mut f);
        memory.read_exact_at(&mut stack, &raw const memory as u64 - (1 << 20)).unwrap();
        let sought = |bytes: &[u8]| secrets.iter().any(|secret| secret.chunks(8).any(|part| part == bytes));
        found = stack.windows(8).any(sought);
    });
    found
}

#[test]
fn the_steps_leave_no_secret_with_their_caller() {
    let party = |i| Stock::new(Set::MlDsa65, &[i; 32], true).unwrap();
    let (dialer, listener) = (party(1), party(2));
    let start = || dial_start(b"test", &listener.name(), draw());
    let (dialing, syn) = start();
    let answer = || listen_start(&listener, b"test", &dialer.name(), &syn, draw()).unwrap();
    let (waiting, syn_ack) = answer();
    let (ack, key) = dial_end(&dialer, dialing, &syn_ack).unwrap();
    let input = [&HEDGE[..], &[0; 8], &listener.name(), b"test"].concat();
    let dk = hash::composite_expand(&hash::dialer_seed(&ENTROPY, &input));
    let (dk, confirm) = (dk.as_chunks::<32>().0, ack.last_chunk::<32>().unwrap());
    let secrets = [&ENTROPY, &HEDGE, key.bytes(), &dk[0], &dk[1], &dk[2], &dk[3], &dk[4], confirm];

    let (mut dialing, mut waiting) = (vec![start().0], vec![waiting]);
    assert!(!stays(&secrets, || dialing.push(start().0)), "dial_start");
    assert!(!stays(&secrets, || waiting.push(answer().0)), "listen_start");
    let mut keys = Vec::with_capacity(2);
    let end = || keys.push(dial_end(&dialer, dialing.pop().unwrap(), &syn_ack).unwrap().1);
    assert!(!stays(&secrets, end), "dial_end");
    let accept = || keys.push(listen_end(&listener, waiting.pop().unwrap(), &ack).unwrap());
    assert!(!stays(&secrets, accept), "listen_end");
    // The control: a copy in a dead frame is seen.
    assert!(stays(&secrets, || _ = black_box(&{ HEDGE })));
}

/// An identity that uses no stack, so that no wipe of a signer hides the frames of the KEM.
struct Bare;

impl Identity for Bare {
    fn name(&self) -> Vec<u8> {
        Vec::new()
    }
    fn signature_len(&self) -> usize {
        0
    }
    fn sign(&self, _: &[u8], _: &[u8]) -> Vec<u8> {
        Vec::new()
    }
    fn verify(&self, _: &[u8], _: &[u8], _: &[u8], _: &[u8]) -> bool {
        true
    }
}

/// The libraries hold the scalar and the shared point in other forms, so the steps must wipe all that the KEM wrote.
#[test]
fn the_steps_wipe_the_frames_of_the_kem() {
    let (mut dialing, mut answer, mut ended) = (Vec::with_capacity(1), Vec::with_capacity(1), None);
    // A dialer's state holds its public key in place, and moves of it leave up to three copies with the caller.
    let wiped = |left: left::Left, public| assert!(left.short == 0 && left.bytes < 256 + public, "{left:?}");
    wiped(left::left(|| dialing.push(dial_start(b"test", &[], draw()))), EK);
    wiped(left::left(|| answer.push(listen_start(&Bare, b"test", &[], &dialing[0].1, draw()).unwrap())), 0);
    wiped(left::left(|| ended = dial_end(&Bare, dialing.pop().unwrap().0, &answer[0].1).ok()), 3 * EK);
    assert!(ended.is_some());
    // The control: a call with no wipe around it leaves more.
    let ek = composite::generate(&ENTROPY).1;
    let left = left::left(|| _ = black_box(composite::encapsulate(&ek, &[1; 130])));
    assert!(left.bytes > 256 + 3 * EK, "{left:?}");
}

/// A work area in a frame, of 70 KiB, would push the frames of the curve below the wipes.
#[test]
fn the_work_area_of_the_curve_is_not_on_the_stack() {
    let (dk, mut off) = composite::generate(&ENTROPY);
    off[EK - 1] ^= 1;
    let left = left::left(|| assert!(composite::decapsulate(&dk, &off).is_none()));
    assert!(left.depth < 32 << 10, "{left:?}");
}
