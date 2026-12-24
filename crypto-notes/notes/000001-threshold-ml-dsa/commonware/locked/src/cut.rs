//! Short votes on the wire, and the cut of certificates for the relay.

use crate::ext;
use crate::forms::{PLAIN, SALTED, SIGNED, VOTE, zeros};
use chain_core::SIGNATURE;
use chain_relay::layout::{NOBODY, Shape};
use freshet::FINAL_LEN;

/// The message with the number of its last zeros in their place.
pub(crate) fn shorten(message: &[u8]) -> Vec<u8> {
    let count = zeros(message, VOTE);
    let mut short = message[..message.len() - count].to_vec();
    short.extend_from_slice(&(count as u16).to_be_bytes());
    short
}

/// The whole message, if the short one ends in a valid count.
pub(crate) fn restore(short: &[u8]) -> Option<Vec<u8>> {
    if short.len() < 2 {
        return None;
    }
    let kept = short.len() - 2;
    let count = 256 * short[kept] as usize + short[kept + 1] as usize;
    if count > VOTE {
        return None;
    }
    let mut whole = Vec::with_capacity(kept + count);
    whole.extend_from_slice(&short[..kept]);
    whole.resize(kept + count, 0);
    Some(whole)
}

pub(crate) fn frame(n: usize, body: &[u8]) -> Option<Vec<u8>> {
    if body.is_empty() {
        None
    } else if body[0] == SIGNED {
        Some(body[..1].to_vec())
    } else if body[0] == SALTED {
        ext::frame(n, &body[..body.len().checked_sub(SIGNATURE)?])
    } else {
        ext::frame(n, body)
    }
}

pub(crate) fn shape(n: usize, frame: &[u8]) -> Option<Shape> {
    if frame.is_empty() {
        None
    } else if frame[0] == PLAIN {
        ext::shape(n, frame)
    } else if frame[0] == SALTED {
        let mut shape = ext::shape(n, frame)?;
        shape.signers.push(NOBODY);
        Some(shape)
    } else if frame[0] == SIGNED && frame.len() == 1 {
        Some(Shape { signers: [NOBODY].to_vec(), part: FINAL_LEN, head: 1, tail: 0 })
    } else {
        None
    }
}

pub(crate) fn part(vote: &[u8]) -> Option<&[u8]> {
    if vote.len() > SIGNATURE && vote.len() <= VOTE + 2 && vote[0] != SIGNED {
        Some(&vote[1..1 + SIGNATURE])
    } else {
        None
    }
}
