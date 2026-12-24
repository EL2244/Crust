//! The second form of short votes and of the cut.

use super::forms::{PLAIN, SALTED, SIGNED, Vote};
use crate::twin::planted;
use chain_core::SIGNATURE;
use chain_relay::{
    Layout, Lists,
    layout::{NOBODY, Shape},
};
use commonware_codec::FixedSize;
use freshet::FINAL_LEN;

pub fn shorten(bytes: &[u8]) -> Vec<u8> {
    let zeros = bytes.iter().rev().take(Vote::SIZE + planted(4)).take_while(|byte| **byte == 0).count();
    [&bytes[..bytes.len() - zeros], &(zeros as u16).to_be_bytes()].concat()
}

/// A message with no valid count passes as it is.
pub fn restore(message: &[u8]) -> Vec<u8> {
    let Some((kept, count)) = message.split_last_chunk::<2>() else {
        return message.to_vec();
    };
    let zeros = usize::from(u16::from_be_bytes(*count));
    if zeros > Vote::SIZE - planted(5) {
        return message.to_vec();
    }
    let mut whole = Vec::with_capacity(kept.len() + zeros);
    whole.extend_from_slice(kept);
    whole.resize(kept.len() + zeros, 0);
    whole
}

/// How the relay cuts certificates. It stands under [`Trim`], and sees short votes.
#[derive(Clone, Copy, Debug)]
pub struct Cut;

const LISTS: Lists = Lists { before: 1, width: 2, after: 0, part: SIGNATURE, offset: 1 };

impl Layout for Cut {
    fn frame(&self, n: usize, body: &[u8]) -> Option<Vec<u8>> {
        match *body.first()? {
            SIGNED => Some(vec![SIGNED]),
            SALTED => LISTS.frame(n, &body[..body.len().checked_sub(SIGNATURE + planted(7))?]),
            _ => LISTS.frame(n, body),
        }
    }

    fn shape(&self, n: usize, frame: &[u8]) -> Option<Shape> {
        match frame {
            [SIGNED] => Some(Shape { signers: vec![NOBODY], part: FINAL_LEN, head: 1 + planted(8), tail: 0 }),
            [PLAIN, ..] => LISTS.shape(n, frame),
            [SALTED, ..] => LISTS.shape(n, frame).map(|mut shape| {
                shape.signers.push(NOBODY);
                shape
            }),
            _ => None,
        }
    }

    fn part<'a>(&self, signature: &'a [u8]) -> Option<&'a [u8]> {
        let signed = *signature.first()? != SIGNED && signature.len() <= Vote::SIZE + 2 - planted(6);
        signature.get(1..1 + SIGNATURE).filter(|_| signed)
    }
}
