//! The steps and their states leave no entropy, hedge, session key or confirmation of the dialer in the blocks that
//! they free, and the signer leaves no spare signature.
#![cfg(target_os = "linux")]
#[path = "support/freed.rs"]
mod support;
use chain_handshake::{
    Draw, Identity, SYN, composite, dial_end, dial_start,
    forms::{self, Stock},
    hash, listen_end, listen_start,
};
use fastp::{CURVE_WORDS, Cpu, P521, Secret, Seed, Work};
use mldsa::{PublicKey, Set::MlDsa65, SigningKey};
use std::hint::black_box;
use support::{stays, turned};
use zeroize::Zeroize as _;

static ENTROPY: [u8; 32] = *b"these bytes stand for the source";
static HEDGE: [u8; 32] = *b"AND THESE ONES STAND FOR A HEDGE";

fn party(i: u8, digest: bool) -> Stock {
    Stock::new(MlDsa65, &[i; 32], digest).unwrap()
}

#[test]
fn the_steps_and_their_states_leave_no_secret() {
    let (dialer, listener) = (party(1, true), party(2, true));
    let draw = || Draw { entropy: ENTROPY.into(), hedge: HEDGE.into(), time: 0 };
    let start = || dial_start(b"test", &listener.name(), draw());
    let (dialing, syn) = start();
    let answer = || listen_start(&listener, b"test", &dialer.name(), &syn, draw()).unwrap();
    let (waiting, syn_ack) = answer();
    let (ack, session) = dial_end(&dialer, dialing, &syn_ack).unwrap();
    let key = turned(session.bytes());
    assert!(stays(key, || drop(session)), "the listener holds it");
    assert!(!stays(key, || drop(listen_end(&listener, waiting, &ack).unwrap())), "listen_end");
    assert!(!stays(key, || drop(dial_end(&dialer, start().0, &syn_ack).unwrap())), "dial_end");
    for secret in [turned(&ENTROPY), turned(&HEDGE), key] {
        assert!(!stays(secret, || drop(start())) && !stays(secret, || drop(answer())));
    }
}

#[test]
fn a_dropped_listener_leaves_no_confirmation() {
    let (dialer, listener) = (party(3, true), party(4, true));
    let draw = |i| Draw { entropy: [i; 32].into(), hedge: [i + 1; 32].into(), time: 0 };
    let (dialing, syn) = dial_start(b"test", &listener.name(), draw(3));
    let (waiting, syn_ack) = listen_start(&listener, b"test", &dialer.name(), &syn, draw(5)).unwrap();
    let (mut ack, _) = dial_end(&dialer, dialing, &syn_ack).unwrap();
    // The Ack ends with the dialer's confirmation.
    let confirmation = turned(&ack);
    ack.zeroize();
    assert!(stays(confirmation, || ()), "the state holds it");
    assert!(!stays(confirmation, || drop(waiting)));
}

#[test]
fn a_listener_that_refuses_leaves_no_hedge() {
    static OWN: [u8; 32] = *b"a hedge for the refusal, no more";
    let (listener, syn) = (party(11, true), [0; SYN]);
    // A long namespace sends the input of the draw to the end of the heap, where the allocator writes nothing into it.
    let (name, space) = (listener.name(), vec![0; 96 << 10]);
    let draw = Draw { entropy: [16; 32].into(), hedge: OWN.into(), time: 0 };
    assert!(!stays(turned(&OWN), || assert!(listen_start(&listener, &space, &name, &syn, draw).is_err())));
}

#[test]
fn a_dropped_dialer_leaves_no_decapsulation_key() {
    let name = party(9, true).name();
    let input = [&[22; 32][..], &[0; 8], &name, b"test"].concat();
    let mut dk = hash::composite_expand(&hash::dialer_seed(&[21; 32], &input));
    let parts = [turned(&dk[..32]), turned(&dk[..64]), turned(&dk[..96]), turned(&dk[..130]), turned(&dk)];
    dk.zeroize();
    for part in parts {
        let draw = Draw { entropy: [21; 32].into(), hedge: [22; 32].into(), time: 0 };
        let (dialing, _) = dial_start(b"test", &name, draw);
        assert!(stays(part, || ()), "the state holds it");
        assert!(!stays(part, || drop(dialing)));
    }
}

/// The shared coordinate under the point of ek, for a draw that repeats an even byte.
fn exchanged(byte: u8, ek: &[u8]) -> [u8; 66] {
    let (mut key, mut shared) = (Secret([byte; 66]), Secret::zero());
    (key.0[0], key.0[65]) = (0, byte + 1);
    let (mut words, mut work) = (vec![0; CURVE_WORDS], Box::<Work>::default());
    let curve = P521::new(&mut words, &mut work, Cpu::detect()).unwrap();
    let point = ek[ek.len() - 132..].try_into().unwrap();
    curve.ecdh(&mut work, &mut shared, &key, &point, &Seed::zero()).unwrap();
    shared.0
}

#[test]
fn the_kem_leaves_no_half_of_its_secret() {
    let (dk, ek) = composite::generate(&[11; 32]);
    let mut half = exchanged(12, &ek);
    let first = kem::encapsulate(kem::Set::MlKem1024, &ek[..composite::EK - 133], &[12; 32]).unwrap().1;
    let halves = [turned(&*first), turned(&half)];
    let (ct, shared) = composite::encapsulate(&ek, &[12; 130]).unwrap();
    let mut input =
        [&first[..], &half, &ct[ct.len() - 133..], &ek[ek.len() - 133..], b"MLKEM1024-P521"].concat();
    assert_eq!(hash::composite_combine(&input), shared, "these are the halves");
    input.zeroize();
    half.zeroize();
    drop(first);
    for sought in halves {
        let mut sent = None;
        assert!(!stays(sought, || sent = composite::encapsulate(&ek, &[12; 130])));
        assert!(!stays(sought, || _ = composite::decapsulate(&dk, &sent.unwrap().0)));
    }
}

/// The area holds a point that it has tested in words, low end first.
#[test]
fn the_work_area_of_the_curve_is_overwritten() {
    let (dk, mut off) = composite::generate(&[17; 32]);
    off[composite::EK - 1] ^= 1;
    let point = &off[composite::EK - 132..];
    let sought = core::array::from_fn(|i| !point[31 - i]);
    assert!(!stays(sought, || assert!(composite::decapsulate(&dk, &off).is_none())));
    // The control: an area that is only dropped.
    let (mut words, mut work) = (vec![0; CURVE_WORDS], Box::<Work>::default());
    let curve = P521::new(&mut words, &mut work, Cpu::detect()).unwrap();
    assert!(curve.check_point(&mut work, &point.try_into().unwrap()).is_err());
    assert!(stays(sought, || drop(work)));
}

/// Bytes of z, since a signature ends with hints that are mostly zero. The signature is wiped.
fn inner(mut signature: Vec<u8>) -> [u8; 12] {
    let sought = turned(&signature[..signature.len() - 100]);
    signature.zeroize();
    sought
}

#[test]
fn signing_leaves_no_copy_of_the_signature() {
    for digest in [true, false] {
        let signer = party(5, digest);
        let sign = || signer.sign(b"space", &[u8::from(digest)]);
        assert!(!stays(inner(sign()), || sign().zeroize()), "{digest}");
    }
}

#[test]
fn making_an_identity_leaves_no_encoded_key() {
    let (mut public, mut secret) = (vec![0; MlDsa65.pk_len()], vec![0; MlDsa65.sk_len()]);
    assert!(mldsa::keygen(MlDsa65, &[8; 32], &mut public, &mut secret));
    let sought = turned(&secret[..512]);
    secret.zeroize();
    assert!(!stays(sought, || drop(party(8, true))));
}

#[test]
fn a_refused_signature_is_wiped() {
    let pair = |i| {
        let (mut public, mut secret) = (vec![0; MlDsa65.pk_len()], vec![0; MlDsa65.sk_len()]);
        assert!(mldsa::keygen(MlDsa65, &[i; 32], &mut public, &mut secret));
        (SigningKey::expand(MlDsa65, &secret).unwrap(), PublicKey::expand(MlDsa65, &public).unwrap())
    };
    let ((key, own), (_, other)) = (pair(6), pair(7));
    let sought = inner(forms::sign(&key, &own, b"space", b"m").unwrap());
    assert!(!stays(sought, || assert_eq!(forms::sign(&key, &other, b"space", b"m"), None)));
    // A first signature that verifies and differs from the second.
    let first = forms::sign(&key, &own, b"space", b"m").unwrap();
    assert!(!stays(sought, || assert_eq!(forms::agreed(first, &[0; 3309], true), None)));
}

/// Frees small blocks of each size between blocks that stay. A block taken next cannot grow in its place, so a vector
/// that outgrows it moves.
fn crowded() -> Vec<Vec<u8>> {
    let blocks = (1..=64).flat_map(|n| (0..14).map(move |_| vec![0; 16 * n + 8]));
    blocks.collect::<Vec<_>>().into_iter().step_by(2).collect()
}

#[test]
fn no_vector_of_secrets_outgrows_its_block() {
    static OWN: [u8; 32] = *b"the hedge of this test, no other";
    let (_, ek) = composite::generate(&[13; 32]);
    let mut half = exchanged(14, &ek);
    let (sought, name) = (turned(&half), party(10, true).name());
    half.zeroize();
    let mut kept = Vec::with_capacity(3);
    let mut search = |sought, f: &dyn Fn()| {
        stays(sought, || {
            kept.push(crowded());
            f()
        })
    };
    assert!(!search(sought, &|| _ = composite::encapsulate(&ek, &[14; 130])));
    let draw = || Draw { entropy: [15; 32].into(), hedge: OWN.into(), time: 0 };
    assert!(!search(turned(&OWN), &|| drop(dial_start(b"test", &name, draw()))));
    // The control: a vector that grows and is wiped leaves its first block.
    let grown = || {
        let mut grown = OWN.to_vec();
        grown.push(0);
        black_box(&mut grown).zeroize();
    };
    assert!(search(turned(&OWN), &grown));
}
