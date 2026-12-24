//! The four steps, from bytes to bytes.

use crate::composite::{self, CT, EK, part};
use crate::{ext, hash};
use alloc::{boxed::Box, vec::Vec};
use zeroize::Zeroize as _;

/// Bytes of a confirmation, and of the session key.
pub const KEY: usize = 32;
/// Bytes of a Syn.
pub const SYN: usize = EK;

const LISTENER: &[u8] = b"pq-links/listener";
const DIALER: &[u8] = b"pq-links/dialer";

/// A long-lived signing identity, and the check of its peers' signatures.
pub trait Identity {
    /// The local name. All names of a deployment have one length.
    fn name(&self) -> Vec<u8>;
    /// The length of a signature.
    fn signature_len(&self) -> usize;
    /// Signs message under namespace. The pair is encoded injectively.
    fn sign(&self, namespace: &[u8], message: &[u8]) -> Vec<u8>;
    /// Whether signature is the signature of the peer with this name.
    fn verify(&self, name: &[u8], namespace: &[u8], message: &[u8], signature: &[u8]) -> bool;
}

/// Why a step refuses. The caller closes the connection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// A message or a name has the wrong length.
    Length,
    /// The encapsulation key fails the input check of FIPS 203 or is blank, its point fails the test on points, or
    /// the call on the curve fails.
    EncapsulationKey,
    /// The peer's signature on the body does not verify.
    Signature,
    /// The point of the ciphertext fails the test on points, or the call on the curve fails.
    Ciphertext,
    /// The peer derived another key.
    Confirmation,
}

/// The secret that both sides hold after a handshake. It lies on the heap and is wiped on drop.
pub struct SessionKey(Box<[u8; KEY]>);

impl SessionKey {
    /// The key's bytes.
    pub fn bytes(&self) -> &[u8; KEY] {
        &self.0
    }
}

impl Drop for SessionKey {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

/// Bytes of a SynAck.
pub const fn syn_ack_len(signature_len: usize) -> usize {
    CT + signature_len + KEY
}

/// Bytes of an Ack.
pub const fn ack_len(signature_len: usize) -> usize {
    signature_len + KEY
}

pub(crate) fn join(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    out.extend_from_slice(a);
    out.extend_from_slice(b);
    out
}

/// The string that both sides sign. Its fields have fixed lengths.
fn body(listener: &[u8], dialer: &[u8], ek: &[u8; EK], ct: &[u8; CT]) -> Vec<u8> {
    let mut out = Vec::with_capacity(listener.len() + dialer.len() + EK + CT);
    out.extend_from_slice(listener);
    out.extend_from_slice(dialer);
    out.extend_from_slice(ek);
    out.extend_from_slice(ct);
    out
}

struct Keys {
    confirm_listener: [u8; KEY],
    confirm_dialer: [u8; KEY],
    session: SessionKey,
}

/// The namespace is the one field of open length, hence last.
fn keys(shared: &[u8; 32], namespace: &[u8], body: &[u8]) -> Keys {
    let mut out = hash::keys(shared, &join(body, namespace));
    let keys = Keys {
        confirm_listener: part(&out, 0),
        confirm_dialer: part(&out, KEY),
        session: SessionKey(Box::new(part(&out, 2 * KEY))),
    };
    out.zeroize();
    keys
}

/// What a side mixes into its draw. With fresh entropy the draw is uniform. If the source repeats
/// itself, the time and the peer's bytes keep draws apart, and if it is predictable, the hedge
/// keeps them secret. The two secrets lie in boxes, which the caller fills in place, so that no copy stays.
pub struct Draw {
    /// Bytes from the random source.
    pub entropy: Box<[u8; 32]>,
    /// A long-lived secret of this identity.
    pub hedge: Box<[u8; 32]>,
    /// The local clock.
    pub time: u64,
}

impl Drop for Draw {
    fn drop(&mut self) {
        self.entropy.zeroize();
        self.hedge.zeroize();
    }
}

/// What the entropy keys: hedge || time || peer || syn || namespace.
fn draw_input(draw: &Draw, peer: &[u8], syn: &[u8], namespace: &[u8]) -> Vec<u8> {
    let mut input = Vec::with_capacity(40 + peer.len() + syn.len() + namespace.len());
    input.extend_from_slice(&*draw.hedge);
    input.extend_from_slice(&draw.time.to_be_bytes());
    input.extend_from_slice(peer);
    input.extend_from_slice(syn);
    input.extend_from_slice(namespace);
    input
}

/// The dialer between its Syn and the SynAck. Its secret lies on the heap, so that a move leaves no copy of it.
pub struct Dialer {
    secret: Box<composite::Secret>,
    ek: [u8; EK],
    namespace: Vec<u8>,
    listener: Vec<u8>,
}

/// The listener between its SynAck and the Ack, with its keys on the heap too.
pub struct Listener {
    keys: Box<Keys>,
    body: Vec<u8>,
    namespace: Vec<u8>,
    dialer: Vec<u8>,
}

/// Draws a fresh KEM key for a link to the named listener, and gives the Syn.
pub fn dial_start(namespace: &[u8], listener: &[u8], draw: Draw) -> (Dialer, Vec<u8>) {
    ct::wiped!(64 * 1024, {
        let mut input = draw_input(&draw, listener, &[], namespace);
        let mut seed = hash::dialer_seed(&draw.entropy, &input);
        let (secret, ek) = composite::generate(&seed);
        input.zeroize();
        seed.zeroize();
        let secret = Box::new(secret);
        let state = Dialer { secret, ek, namespace: namespace.to_vec(), listener: listener.to_vec() };
        (state, ek.to_vec())
    })
}

/// Answers the Syn of the peer that claims the name dialer. The claim is proved by the Ack alone.
pub fn listen_start<I: Identity>(
    me: &I,
    namespace: &[u8],
    dialer: &[u8],
    syn: &[u8],
    draw: Draw,
) -> Result<(Listener, Vec<u8>), Refusal> {
    ct::wiped!(64 * 1024, {
        let name = me.name();
        if syn.len() != SYN || dialer.len() != name.len() {
            return Err(Refusal::Length);
        }
        let ek: [u8; EK] = part(syn, 0);
        let mut input = draw_input(&draw, dialer, syn, namespace);
        let mut coins = hash::listener_coins(&draw.entropy, &input);
        let encapsulated = composite::encapsulate(&ek, &coins);
        input.zeroize();
        coins.zeroize();
        let (ct, mut shared) = match encapsulated {
            Some(pair) => pair,
            None => return Err(Refusal::EncapsulationKey),
        };
        let body = body(&name, dialer, &ek, &ct);
        let keys = keys(&shared, namespace, &body);
        shared.zeroize();
        let signature = me.sign(&join(namespace, LISTENER), &body);
        let mut syn_ack = Vec::with_capacity(syn_ack_len(signature.len()));
        syn_ack.extend_from_slice(&ct);
        syn_ack.extend_from_slice(&signature);
        syn_ack.extend_from_slice(&keys.confirm_listener);
        let keys = Box::new(keys);
        let state = Listener { keys, body, namespace: namespace.to_vec(), dialer: dialer.to_vec() };
        Ok((state, syn_ack))
    })
}

/// Checks the SynAck, and gives the Ack and the session key. Nothing is decapsulated before the
/// listener's signature has passed.
pub fn dial_end<I: Identity>(
    me: &I,
    state: Dialer,
    syn_ack: &[u8],
) -> Result<(Vec<u8>, SessionKey), Refusal> {
    ct::wiped!(64 * 1024, {
        let name = me.name();
        let signature_len = me.signature_len();
        if syn_ack.len() != syn_ack_len(signature_len) || state.listener.len() != name.len() {
            return Err(Refusal::Length);
        }
        let ct: [u8; CT] = part(syn_ack, 0);
        let signature = &syn_ack[CT..CT + signature_len];
        let confirm: [u8; KEY] = part(syn_ack, CT + signature_len);
        let body = body(&state.listener, &name, &state.ek, &ct);
        let signed_under = join(&state.namespace, LISTENER);
        if !me.verify(&state.listener, &signed_under, &body, signature) {
            return Err(Refusal::Signature);
        }
        let mut shared = match composite::decapsulate(&state.secret, &ct) {
            Some(shared) => shared,
            None => return Err(Refusal::Ciphertext),
        };
        let keys = keys(&shared, &state.namespace, &body);
        shared.zeroize();
        if !ext::equal(&keys.confirm_listener, &confirm) {
            return Err(Refusal::Confirmation);
        }
        let own = me.sign(&join(&state.namespace, DIALER), &body);
        Ok((join(&own, &keys.confirm_dialer), keys.session))
    })
}

/// Checks the Ack, and gives the session key.
pub fn listen_end<I: Identity>(me: &I, state: Listener, ack: &[u8]) -> Result<SessionKey, Refusal> {
    ct::wiped!(64 * 1024, {
        let signature_len = me.signature_len();
        if ack.len() != ack_len(signature_len) {
            return Err(Refusal::Length);
        }
        let confirm: [u8; KEY] = part(ack, signature_len);
        let signed_under = join(&state.namespace, DIALER);
        if !me.verify(&state.dialer, &signed_under, &state.body, &ack[..signature_len]) {
            return Err(Refusal::Signature);
        }
        if !ext::equal(&state.keys.confirm_dialer, &confirm) {
            return Err(Refusal::Confirmation);
        }
        // A copy, since the state wipes its own key when it is dropped.
        Ok(SessionKey(Box::new(*state.keys.session.0)))
    })
}

/// Wipes the dialer's confirmation, which stays secret unless the dialer accepts.
impl Drop for Listener {
    fn drop(&mut self) {
        self.keys.confirm_dialer.zeroize();
    }
}
