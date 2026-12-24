//! The vectors of the composite, and of the handshake.
use chain_handshake::{
    self as handshake, Draw, Identity, KEY,
    composite::{self, CT},
    forms,
};
use harness::{
    hex,
    stock::{self, Set, Signer},
    unhex,
    vectors::{self, Vectors},
};
use mldsa::keccak::Xof;

const SPACE: &[u8] = b"chain-a";

#[test]
fn composite_vectors() {
    let lines = vectors::read("vectors/composite.txt");
    assert_eq!(lines.len(), 50);
    for vector in lines.chunks(5) {
        let value = |name: &str| vector.iter().find(|line| line.0 == name).unwrap().1.clone();
        let (secret, pk) = composite::generate(&unhex(&value("seed")).try_into().unwrap());
        let coins = |last| [unhex(&value("coins")), vec![last; 32]].concat().try_into().unwrap();
        let (ct, ss) = composite::encapsulate(&pk, &coins(0)).unwrap();
        assert_eq!(composite::encapsulate(&pk, &coins(255)), Some((ct, ss)));
        assert_eq!(hex(&vectors::digest(&pk)), value("pk"));
        assert_eq!(hex(&vectors::digest(&ct)), value("ct"));
        assert_eq!(hex(&ss), value("ss"));
        assert_eq!(composite::decapsulate(&secret, &ct), Some(ss));
    }
}

/// An ML-DSA-65 identity by the specification's formulas, on a stock signer and stock verifiers.
struct Stock {
    signer: Signer,
    named: bool,
}

fn name_of(key: &[u8]) -> Vec<u8> {
    let mut name = vec![0; 48];
    Xof::cshake256(b"", b"pq-links/name").with(key).finish().squeeze(&mut name);
    name
}

/// The namespaces here are short, so their length takes one byte.
fn signed(namespace: &[u8], message: &[u8]) -> Vec<u8> {
    [&[namespace.len() as u8], namespace, message].concat()
}

impl Identity for Stock {
    fn name(&self) -> Vec<u8> {
        let key = self.signer.public_key();
        if self.named { name_of(&key) } else { key }
    }
    fn signature_len(&self) -> usize {
        if self.named { 1952 + 3309 } else { 3309 }
    }
    fn sign(&self, namespace: &[u8], message: &[u8]) -> Vec<u8> {
        let signature = self.signer.sign(&[], &signed(namespace, message));
        if self.named { [self.signer.public_key(), signature].concat() } else { signature }
    }
    fn verify(&self, name: &[u8], namespace: &[u8], message: &[u8], signature: &[u8]) -> bool {
        let (key, signature) = if self.named { signature.split_at(1952) } else { (name, signature) };
        (!self.named || name_of(key) == name)
            && stock::verifies(key, &[], &signed(namespace, message), signature)
    }
}

fn kmac<const N: usize>(key: &[u8], label: &[u8], parts: &[&[u8]]) -> [u8; N] {
    let mut out = [0; N];
    Xof::kmac256(key, label).with(&parts.concat()).finish_kmac_xof().squeeze(&mut out);
    out
}

/// One run for each form of name, formed a second time from the specification's formulas.
#[test]
fn handshake_vectors() {
    let mut vectors = Vectors::open(
        "vectors/handshake.txt",
        "Two runs with ML-DSA-65 identities, named by the whole key and by its digest. Namespace \"chain-a\".\n\
         ML-DSA seeds: 32 bytes 01 (dialer), 02 (listener). Draws (entropy, hedge, time): 03, 04, 5 and 06, 07, 8.\n\
         hello, syn, body, syn_ack and ack are pinned by the first 32 bytes of SHAKE256.",
    );
    for named in [false, true] {
        let party = |seed| Stock { signer: Signer::from_seed(Set::MlDsa65, &[seed; 32]), named };
        let (d, l) = (party(1), party(2));
        let draw =
            |entropy, hedge, time| Draw { entropy: [entropy; 32].into(), hedge: [hedge; 32].into(), time };
        let (dialer, syn) = handshake::dial_start(SPACE, &l.name(), draw(3, 4, 5));
        let (listener, syn_ack) = handshake::listen_start(&l, SPACE, &d.name(), &syn, draw(6, 7, 8)).unwrap();
        let (ack, key) = handshake::dial_end(&d, dialer, &syn_ack).unwrap();
        handshake::listen_end(&l, listener, &ack).unwrap();

        let (time_d, time_l) = (5u64.to_be_bytes(), 8u64.to_be_bytes());
        let seed = kmac(&[3; 32], b"pq-links/dialer-seed", &[&[4; 32], &time_d, &l.name(), SPACE]);
        let coins = kmac(&[6; 32], b"pq-links/listener-coins", &[&[7; 32], &time_l, &d.name(), &syn, SPACE]);
        let (_, ek) = composite::generate(&seed);
        let (ct, shared) = composite::encapsulate(&ek, &coins).unwrap();
        let body = [&l.name()[..], &d.name(), &ek, &ct].concat();
        let keys: [u8; 96] = kmac(&shared, b"pq-links/keys", &[&body, SPACE]);
        let signature = |who: &Stock, role: &[u8]| who.sign(&[SPACE, role].concat(), &body);
        assert_eq!(syn, ek);
        assert_eq!(syn_ack, [&ct[..], &signature(&l, b"pq-links/listener"), &keys[..KEY]].concat());
        assert_eq!(ack, [&signature(&d, b"pq-links/dialer"), &keys[KEY..2 * KEY]].concat());
        assert_eq!(key.bytes()[..], keys[2 * KEY..]);
        assert_eq!(syn_ack.len(), CT + l.signature_len() + KEY);

        let own = forms::Stock::new(mldsa::Set::MlDsa65, &[1; 32], named).unwrap();
        let signed = own.sign(SPACE, &body);
        assert_eq!(
            (own.name(), own.signature_len(), &signed),
            (d.name(), d.signature_len(), &d.sign(SPACE, &body))
        );
        assert!(
            own.verify(&d.name(), SPACE, &body, &signed) && !own.verify(&l.name(), SPACE, &body, &signed)
        );

        vectors.text("form", if named { "name" } else { "key" });
        vectors.digest("hello", &d.name());
        vectors.bytes("seed", &seed);
        vectors.digest("syn", &syn);
        vectors.bytes("coins", &coins);
        vectors.bytes("shared", &shared);
        vectors.digest("body", &body);
        vectors.digest("syn_ack", &syn_ack);
        vectors.digest("ack", &ack);
        vectors.bytes("keys", &keys);
    }
    vectors.finish();
}
