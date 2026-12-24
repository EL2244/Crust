//! Both forms of identity give the vectors of the handshake.
use chain_links::{
    Hybrid,
    handshake::{self, Draw, Identity},
    identity::{NamedKey, PrivateKey},
};
use commonware_cryptography::Signer;
use harness::{hex, vectors};

fn run<S: Signer + From<PrivateKey>>(stored: &[(String, String)]) {
    let party = |seed| Hybrid::new(S::from(PrivateKey::new(&[seed; 32])));
    let (d, l) = (party(1), party(2));
    let draw = |entropy, hedge, time| Draw { entropy: [entropy; 32].into(), hedge: [hedge; 32].into(), time };
    let (dialer, syn) = handshake::dial_start(b"chain-a", &l.name(), draw(3, 4, 5));
    let (_, syn_ack) = handshake::listen_start(&l, b"chain-a", &d.name(), &syn, draw(6, 7, 8)).unwrap();
    let (ack, key) = handshake::dial_end(&d, dialer, &syn_ack).unwrap();
    let value = |name: &str| &stored.iter().find(|line| line.0 == name).unwrap().1;
    for (name, message) in [("hello", d.name()), ("syn", syn), ("syn_ack", syn_ack), ("ack", ack)] {
        assert_eq!(&hex(&vectors::digest(&message)), value(name), "{name}");
    }
    assert!(value("keys").ends_with(&hex(key.bytes())));
}

#[test]
fn handshake_vectors() {
    let lines = vectors::read("../handshake/vectors/handshake.txt");
    assert_eq!(lines.len(), 20);
    run::<PrivateKey>(&lines[..10]);
    run::<NamedKey>(&lines[10..]);
}
