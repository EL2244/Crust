//! The handshake of specs/pq-links.md against a thief of the dialer's identity key, on the steps of chain-handshake
//! with ML-DSA-65 identities. The listener is honest, and the honest dialer runs no session. The steps hold no list
//! of admitted names, so admission lies outside the play.
#![cfg(feature = "links")]

use chain_attacks::played;
use chain_handshake::{Draw, Identity, dial_end, dial_start, listen_end, listen_start};
use chain_links::{Hybrid, identity::NamedKey};
use commonware_cryptography::Signer;
use std::collections::BTreeMap;

const SPACE: &[u8] = b"chain";

fn party(seed: u64) -> Hybrid<NamedKey> {
    Hybrid::new(NamedKey::from_seed(seed))
}

fn draw(byte: u8, time: u64) -> Draw {
    Draw { entropy: Box::new([byte; 32]), hedge: Box::new([byte + 10; 32]), time }
}

/// What the thief can do with the dialer's key.
#[derive(Clone, Copy, PartialEq)]
enum Access {
    None,
    /// It has strings of its choice signed before the listener's session starts.
    Before,
    /// It has strings signed at any time, as after a read of the key.
    Always,
}

/// The thief claims the dialer's name. It answers a call to sign from the signatures that it holds.
struct Thief<'a> {
    victim: &'a Hybrid<NamedKey>,
    access: Access,
    held: BTreeMap<Vec<u8>, Vec<u8>>,
}

impl Identity for Thief<'_> {
    fn name(&self) -> Vec<u8> {
        self.victim.name()
    }
    fn signature_len(&self) -> usize {
        self.victim.signature_len()
    }
    fn sign(&self, namespace: &[u8], message: &[u8]) -> Vec<u8> {
        if self.access == Access::Always {
            return self.victim.sign(namespace, message);
        }
        let any = self.held.values().next().cloned().unwrap_or(vec![0; self.signature_len()]);
        self.held.get(message).cloned().unwrap_or(any)
    }
    fn verify(&self, name: &[u8], namespace: &[u8], message: &[u8], signature: &[u8]) -> bool {
        self.victim.verify(name, namespace, message, signature)
    }
}

fn impersonates(access: Access) -> String {
    let (victim, listener) = (party(1), party(2));
    let (state, syn) = dial_start(SPACE, &listener.name(), draw(1, 0));
    let mut held = BTreeMap::new();
    if access == Access::Before {
        // All that is fixed before the session: both names and the thief's own first message.
        let opening = [listener.name(), victim.name(), syn.clone()].concat();
        held.insert(opening.clone(), victim.sign(&[SPACE, b"pq-links/dialer"].concat(), &opening));
    }
    let thief = Thief { victim: &victim, access, held };
    let answered = listen_start(&listener, SPACE, &thief.name(), &syn, draw(2, 1 << 40));
    let (waiting, syn_ack) = answered.expect("the listener signs for a claimed name");
    let (ack, key) = dial_end(&thief, state, &syn_ack).unwrap();
    match listen_end(&listener, waiting, &ack) {
        Ok(shared) => format!(
            "the listener signs, and accepts on a key that the thief holds: {}",
            shared.bytes() == key.bytes()
        ),
        Err(refusal) => format!("the listener signs, and refuses: {refusal:?}"),
    }
}

#[test]
fn a_thief_dials_under_the_name_of_its_victim() {
    let refused = "the listener signs, and refuses: Signature";
    played("no use of the key", &impersonates(Access::None), refused);
    played("use of the key before the session", &impersonates(Access::Before), refused);
    let accepted = "the listener signs, and accepts on a key that the thief holds: true";
    played("a key that was read", &impersonates(Access::Always), accepted);
}
