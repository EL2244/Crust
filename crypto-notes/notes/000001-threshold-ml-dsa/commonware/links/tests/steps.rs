//! The four steps of the handshake against an attacker on the wire and against corrupt peers.
use chain_links::{
    Hybrid,
    handshake::{self, Dialer, Draw, Identity, KEY, Listener, Refusal, SYN, composite::CT},
    identity::{MlDsa44, MlDsa65, MlDsa87, NamedKey, PrivateKey},
};
use commonware_cryptography::{Signer, ed25519};
use harness::seed::fixed;

const SPACE: &[u8] = b"chain-a";

fn party<S: Signer>(index: u64) -> Hybrid<S> {
    Hybrid::new(S::from_seed(index))
}

/// A draw with fresh entropy for each index.
fn draw(index: u64) -> Draw {
    Draw { entropy: fixed("entropy", index).into(), hedge: fixed("hedge", 0).into(), time: 0 }
}

/// A run up to the SynAck, in which each side takes the other for what it is.
fn open<I: Identity>(d: &I, l: &I, index: u64) -> (Dialer, Vec<u8>, Listener, Vec<u8>) {
    let (dialer, syn) = handshake::dial_start(SPACE, &l.name(), draw(2 * index));
    let (listener, syn_ack) =
        handshake::listen_start(l, SPACE, &d.name(), &syn, draw(2 * index + 1)).unwrap();
    (dialer, syn, listener, syn_ack)
}

fn flipped(message: &[u8], place: usize) -> Vec<u8> {
    let mut out = message.to_vec();
    out[place] ^= 1;
    out
}

/// Runs a test under each kind of identity.
macro_rules! for_each_identity {
    ($($test:ident),*) => {$(
        #[test]
        fn $test() {
            checks::$test::<PrivateKey<MlDsa65>>();
            checks::$test::<NamedKey<MlDsa65>>();
            checks::$test::<NamedKey<MlDsa87>>();
            checks::$test::<PrivateKey<MlDsa44>>();
            checks::$test::<ed25519::PrivateKey>();
        }
    )*};
}

for_each_identity!(
    honest_peers_agree_on_a_fresh_key,
    each_changed_field_is_refused,
    each_wrong_length_is_refused,
    a_malformed_encapsulation_key_is_refused,
    a_stranger_cannot_answer_for_the_listener,
    a_stranger_cannot_dial_under_another_name,
    a_false_hello_breaks_the_run,
    a_corrupt_listener_cannot_pass_the_dialer_on,
    another_namespace_is_refused,
    a_reflected_signature_is_refused,
    recorded_messages_do_not_replay,
    a_relayed_key_cannot_be_confirmed
);

/// An attacker that claims a name, and answers each call to sign in its own way.
struct Claims<'a, I, F> {
    name: Vec<u8>,
    checks: &'a I,
    sign: F,
}

impl<I: Identity, F: Fn(&[u8], &[u8]) -> Vec<u8>> Identity for Claims<'_, I, F> {
    fn name(&self) -> Vec<u8> {
        self.name.clone()
    }
    fn signature_len(&self) -> usize {
        self.checks.signature_len()
    }
    fn sign(&self, namespace: &[u8], message: &[u8]) -> Vec<u8> {
        (self.sign)(namespace, message)
    }
    fn verify(&self, name: &[u8], namespace: &[u8], message: &[u8], signature: &[u8]) -> bool {
        self.checks.verify(name, namespace, message, signature)
    }
}

mod checks {
    use super::*;

    pub fn honest_peers_agree_on_a_fresh_key<S: Signer>() {
        let (d, l) = (party::<S>(1), party::<S>(2));
        let mut keys = Vec::new();
        for index in 0..2 {
            let (dialer, syn, listener, syn_ack) = open(&d, &l, index);
            let (ack, key) = handshake::dial_end(&d, dialer, &syn_ack).unwrap();
            assert_eq!(handshake::listen_end(&l, listener, &ack).unwrap().bytes(), key.bytes());
            let len = d.signature_len();
            assert_eq!((syn.len(), syn_ack.len(), ack.len()), (1701, 1701 + len + 32, len + 32));
            assert!(syn_ack[syn_ack.len() - KEY..] != ack[len..], "the confirmations differ");
            assert!(syn_ack[syn_ack.len() - KEY..] != key.bytes()[..] && ack[len..] != key.bytes()[..]);
            keys.push(*key.bytes());
        }
        assert_ne!(keys[0], keys[1]);
    }

    pub fn each_changed_field_is_refused<S: Signer>() {
        let (d, l) = (party::<S>(1), party::<S>(2));
        let len = d.signature_len();
        // The Syn: the seed of ML-KEM's matrix, and another point of the curve.
        let [own, other] = [0, 2].map(|index| handshake::dial_start(SPACE, &l.name(), draw(index)).1);
        for changed in [flipped(&own, SYN - 134), [&own[..SYN - 133], &other[SYN - 133..]].concat()] {
            let (dialer, _) = handshake::dial_start(SPACE, &l.name(), draw(0));
            let (_, syn_ack) = handshake::listen_start(&l, SPACE, &d.name(), &changed, draw(1)).unwrap();
            assert_eq!(handshake::dial_end(&d, dialer, &syn_ack).err(), Some(Refusal::Signature));
        }
        for place in [SYN - 133, SYN - 132, SYN - 1] {
            let result = handshake::listen_start(&l, SPACE, &d.name(), &flipped(&own, place), draw(1));
            assert_eq!(result.err(), Some(Refusal::EncapsulationKey));
        }
        let in_syn_ack = [0, CT - 134, CT - 133, CT - 1, CT, CT + len - 1].map(|p| (p, Refusal::Signature));
        let confirm = [CT + len, CT + len + KEY - 1].map(|p| (p, Refusal::Confirmation));
        for (place, refusal) in in_syn_ack.into_iter().chain(confirm) {
            let (dialer, _, _, syn_ack) = open(&d, &l, 0);
            let result = handshake::dial_end(&d, dialer, &flipped(&syn_ack, place));
            assert_eq!(result.err(), Some(refusal), "place {place}");
        }
        let in_ack = [0, len - 1].map(|p| (p, Refusal::Signature));
        let confirm = [len, len + KEY - 1].map(|p| (p, Refusal::Confirmation));
        for (place, refusal) in in_ack.into_iter().chain(confirm) {
            let (dialer, _, listener, syn_ack) = open(&d, &l, 0);
            let (ack, _) = handshake::dial_end(&d, dialer, &syn_ack).unwrap();
            let result = handshake::listen_end(&l, listener, &flipped(&ack, place));
            assert_eq!(result.err(), Some(refusal), "place {place}");
        }
    }

    pub fn each_wrong_length_is_refused<S: Signer>() {
        let (d, l) = (party::<S>(1), party::<S>(2));
        let forms =
            |message: &[u8]| [Vec::new(), message[..message.len() - 1].to_vec(), [message, &[0]].concat()];
        let (dialer, syn, _, syn_ack) = open(&d, &l, 0);
        let (ack, _) = handshake::dial_end(&d, dialer, &syn_ack).unwrap();
        for wrong in forms(&syn) {
            let result = handshake::listen_start(&l, SPACE, &d.name(), &wrong, draw(1));
            assert_eq!(result.err(), Some(Refusal::Length));
        }
        for wrong in forms(&d.name()) {
            let result = handshake::listen_start(&l, SPACE, &wrong, &syn, draw(1));
            assert_eq!(result.err(), Some(Refusal::Length));
        }
        for wrong in forms(&l.name()) {
            let (dialer, _) = handshake::dial_start(SPACE, &wrong, draw(0));
            assert_eq!(handshake::dial_end(&d, dialer, &syn_ack).err(), Some(Refusal::Length));
        }
        for wrong in forms(&syn_ack) {
            let (dialer, ..) = open(&d, &l, 0);
            assert_eq!(handshake::dial_end(&d, dialer, &wrong).err(), Some(Refusal::Length));
        }
        for wrong in forms(&ack) {
            let (_, _, listener, _) = open(&d, &l, 0);
            assert_eq!(handshake::listen_end(&l, listener, &wrong).err(), Some(Refusal::Length));
        }
        let (_, _, listener, _) = open(&d, &l, 0);
        assert!(handshake::listen_end(&l, listener, &ack).is_ok());
    }

    pub fn a_malformed_encapsulation_key_is_refused<S: Signer>() {
        let (d, l) = (party::<S>(1), party::<S>(2));
        let (_, mut syn) = handshake::dial_start(SPACE, &l.name(), draw(0));
        assert!(handshake::listen_start(&l, SPACE, &d.name(), &syn, draw(1)).is_ok());
        syn[..2].fill(0xff);
        let result = handshake::listen_start(&l, SPACE, &d.name(), &syn, draw(1));
        assert_eq!(result.err(), Some(Refusal::EncapsulationKey));
    }

    pub fn a_stranger_cannot_answer_for_the_listener<S: Signer>() {
        let (d, l, m) = (party::<S>(1), party::<S>(2), party::<S>(3));
        let answer = |signer: &Hybrid<S>, name: Vec<u8>| {
            let sign = |namespace: &[u8], message: &[u8]| signer.sign(namespace, message);
            let (dialer, syn) = handshake::dial_start(SPACE, &l.name(), draw(0));
            let listener = Claims { name, checks: signer, sign };
            let (_, syn_ack) = handshake::listen_start(&listener, SPACE, &d.name(), &syn, draw(1)).unwrap();
            handshake::dial_end(&d, dialer, &syn_ack).err()
        };
        assert_eq!(answer(&l, l.name()), None);
        assert_eq!(answer(&m, l.name()), Some(Refusal::Signature));
        assert_eq!(answer(&m, m.name()), Some(Refusal::Signature));
    }

    pub fn a_stranger_cannot_dial_under_another_name<S: Signer>() {
        let (d, l, m) = (party::<S>(1), party::<S>(2), party::<S>(3));
        let dial = |signer: &Hybrid<S>| {
            let sign = |namespace: &[u8], message: &[u8]| signer.sign(namespace, message);
            let claims = Claims { name: d.name(), checks: signer, sign };
            let (dialer, syn) = handshake::dial_start(SPACE, &l.name(), draw(0));
            let (listener, syn_ack) = handshake::listen_start(&l, SPACE, &d.name(), &syn, draw(1)).unwrap();
            let (ack, _) = handshake::dial_end(&claims, dialer, &syn_ack).unwrap();
            handshake::listen_end(&l, listener, &ack).err()
        };
        assert_eq!(dial(&d), None);
        assert_eq!(dial(&m), Some(Refusal::Signature));
    }

    /// The attacker replaces the dialer's name by its own, to share in a key that it does not know.
    pub fn a_false_hello_breaks_the_run<S: Signer>() {
        let (d, l, m) = (party::<S>(1), party::<S>(2), party::<S>(3));
        for (hello, expected) in [(d.name(), None), (m.name(), Some(Refusal::Signature))] {
            let (dialer, syn) = handshake::dial_start(SPACE, &l.name(), draw(0));
            let (_, syn_ack) = handshake::listen_start(&l, SPACE, &hello, &syn, draw(1)).unwrap();
            assert_eq!(handshake::dial_end(&d, dialer, &syn_ack).err(), expected);
        }
    }

    /// D dials the corrupt M, which hands the Syn to L and signs L's answer as its own.
    pub fn a_corrupt_listener_cannot_pass_the_dialer_on<S: Signer>() {
        let (d, l, m) = (party::<S>(1), party::<S>(2), party::<S>(3));
        for (answers, expected) in [(&m, None), (&l, Some(Refusal::Confirmation))] {
            let (dialer, syn) = handshake::dial_start(SPACE, &m.name(), draw(0));
            let (_, answer) = handshake::listen_start(answers, SPACE, &d.name(), &syn, draw(1)).unwrap();
            let (_, own) = handshake::listen_start(&m, SPACE, &d.name(), &syn, draw(1)).unwrap();
            assert_eq!(answer[..CT], own[..CT], "equal coins give M the body that it has to sign");
            let syn_ack = [&own[..own.len() - KEY], &answer[answer.len() - KEY..]].concat();
            assert_eq!(handshake::dial_end(&d, dialer, &syn_ack).err(), expected);
        }
    }

    pub fn another_namespace_is_refused<S: Signer>() {
        let (d, l) = (party::<S>(1), party::<S>(2));
        for (space, expected) in [(SPACE, None), (&b"chain-b"[..], Some(Refusal::Signature))] {
            let (dialer, syn) = handshake::dial_start(SPACE, &l.name(), draw(0));
            let (_, syn_ack) = handshake::listen_start(&l, space, &d.name(), &syn, draw(1)).unwrap();
            assert_eq!(handshake::dial_end(&d, dialer, &syn_ack).err(), expected);
        }
    }

    /// The attacker dials L under L's own name. It knows the shared secret, and L's signature on the body.
    pub fn a_reflected_signature_is_refused<S: Signer>() {
        let l = party::<S>(2);
        let (dialer, _, listener, syn_ack) = open(&l, &l, 0);
        let (ack, _) = handshake::dial_end(&l, dialer, &syn_ack).unwrap();
        assert!(handshake::listen_end(&l, listener, &ack).is_ok());

        let (dialer, _, listener, syn_ack) = open(&l, &l, 0);
        let sign = |_: &[u8], _: &[u8]| syn_ack[CT..CT + l.signature_len()].to_vec();
        let mirror = Claims { name: l.name(), checks: &l, sign };
        let (ack, _) = handshake::dial_end(&mirror, dialer, &syn_ack).unwrap();
        assert_eq!(handshake::listen_end(&l, listener, &ack).err(), Some(Refusal::Signature));
    }

    pub fn recorded_messages_do_not_replay<S: Signer>() {
        let (d, l) = (party::<S>(1), party::<S>(2));
        let (dialer, syn, listener, syn_ack) = open(&d, &l, 0);
        let (ack, _) = handshake::dial_end(&d, dialer, &syn_ack).unwrap();
        assert!(handshake::listen_end(&l, listener, &ack).is_ok());
        let (listener, _) = handshake::listen_start(&l, SPACE, &d.name(), &syn, draw(7)).unwrap();
        assert_eq!(handshake::listen_end(&l, listener, &ack).err(), Some(Refusal::Signature));
        let (dialer, _) = handshake::dial_start(SPACE, &l.name(), draw(8));
        assert_eq!(handshake::dial_end(&d, dialer, &syn_ack).err(), Some(Refusal::Signature));
    }

    /// A corrupt peer sends D's Syn as its own. It can sign the body, and it lacks the secret.
    pub fn a_relayed_key_cannot_be_confirmed<S: Signer>() {
        let (l, m) = (party::<S>(2), party::<S>(3));
        let (own, syn, listener, syn_ack) = open(&m, &l, 0);
        let (ack, _) = handshake::dial_end(&m, own, &syn_ack).unwrap();
        assert!(handshake::listen_end(&l, listener, &ack).is_ok());

        let (listener, syn_ack) = handshake::listen_start(&l, SPACE, &m.name(), &syn, draw(9)).unwrap();
        let body = [&l.name()[..], &m.name(), &syn, &syn_ack[..CT]].concat();
        let signature = m.sign(&[SPACE, b"pq-links/dialer"].concat(), &body);
        let guess = &syn_ack[syn_ack.len() - KEY..];
        let result = handshake::listen_end(&l, listener, &[&signature, guess].concat());
        assert_eq!(result.err(), Some(Refusal::Confirmation));
    }
}

/// A source that repeats itself, as after a restored snapshot: the clock keeps the draws apart.
#[test]
fn a_repeated_source_needs_a_repeated_clock_to_replay() {
    let (d, l) = (party::<NamedKey>(1), party::<NamedKey>(2));
    let stuck = |time| Draw { entropy: [1; 32].into(), hedge: [2; 32].into(), time };
    let (dialer, syn) = handshake::dial_start(SPACE, &l.name(), stuck(5));
    let (_, syn_ack) = handshake::listen_start(&l, SPACE, &d.name(), &syn, stuck(5)).unwrap();
    let (ack, _) = handshake::dial_end(&d, dialer, &syn_ack).unwrap();
    for (time, expected) in [(5, None), (6, Some(Refusal::Signature))] {
        let (listener, _) = handshake::listen_start(&l, SPACE, &d.name(), &syn, stuck(time)).unwrap();
        assert_eq!(handshake::listen_end(&l, listener, &ack).err(), expected);
        let (dialer, _) = handshake::dial_start(SPACE, &l.name(), stuck(time));
        assert_eq!(handshake::dial_end(&d, dialer, &syn_ack).err(), expected);
    }
}

#[test]
fn each_input_of_a_draw_counts() {
    let (d, l, m) = (party::<NamedKey>(1), party::<NamedKey>(2), party::<NamedKey>(3));
    let with = |entropy, hedge| Draw { entropy: [entropy; 32].into(), hedge: [hedge; 32].into(), time: 0 };
    let syn = |space: &[u8], peer: &[u8], draw| handshake::dial_start(space, peer, draw).1;
    let base = syn(SPACE, &l.name(), with(0, 0));
    assert_eq!(base, syn(SPACE, &l.name(), with(0, 0)));
    assert_ne!(base, syn(SPACE, &l.name(), with(1, 0)));
    assert_ne!(base, syn(SPACE, &l.name(), with(0, 1)));
    assert_ne!(base, syn(SPACE, &m.name(), with(0, 0)));
    assert_ne!(base, syn(b"chain-b", &l.name(), with(0, 0)));

    // The listener's point is a function of its coins alone.
    let point = |space: &[u8], peer: &[u8], syn: &[u8], draw| {
        handshake::listen_start(&l, space, peer, syn, draw).unwrap().1[CT - 133..CT].to_vec()
    };
    let y = point(SPACE, &d.name(), &base, with(0, 0));
    assert_eq!(y, point(SPACE, &d.name(), &base, with(0, 0)));
    assert_ne!(y, point(SPACE, &d.name(), &base, with(1, 0)));
    assert_ne!(y, point(SPACE, &d.name(), &base, with(0, 1)));
    assert_ne!(y, point(SPACE, &m.name(), &base, with(0, 0)));
    assert_ne!(y, point(b"chain-b", &d.name(), &base, with(0, 0)));
    assert_ne!(y, point(SPACE, &d.name(), &flipped(&base, SYN - 134), with(0, 0)));
    let moved = [&base[..SYN - 133], &syn(SPACE, &l.name(), with(1, 0))[SYN - 133..]].concat();
    assert_ne!(y, point(SPACE, &d.name(), &moved, with(0, 0)));
}
