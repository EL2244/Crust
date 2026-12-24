//! What goes round the four steps, with no input or output: the hedge, the first flight and the bounds on frames.

use chain_handshake::{self as handshake, Identity, Refusal, hash};
use zeroize::Zeroize;

const HEDGE: &[u8] = b"pq-links/hedge";

/// The hash of a signature that never leaves, as in RFC 8937.
pub fn hedge<I: Identity>(me: &I) -> [u8; 32] {
    let mut signature = me.sign(HEDGE, &[]);
    let hedge = hash::hedge(&signature);
    signature.zeroize();
    hedge
}

/// The dialer's Hello and Syn, in the order in which they leave.
pub fn opening<I: Identity>(me: &I, syn: Vec<u8>) -> [Vec<u8>; 2] {
    [me.name(), syn]
}

/// The most bytes of each frame. A shorter Hello does not decode, and the steps refuse the other short frames.
pub struct Bounds {
    pub hello: u32,
    pub syn: u32,
    pub syn_ack: u32,
    pub ack: u32,
}

fn bound(len: usize) -> Result<u32, Refusal> {
    match u32::try_from(len) {
        Ok(len) => Ok(len),
        Err(_) => Err(Refusal::Length),
    }
}

/// The bounds among peers whose names and signatures have these lengths.
pub fn bounds(name: usize, signature: usize) -> Result<Bounds, Refusal> {
    Ok(Bounds {
        hello: bound(name)?,
        syn: bound(handshake::SYN)?,
        syn_ack: bound(handshake::syn_ack_len(signature))?,
        ack: bound(handshake::ack_len(signature))?,
    })
}
