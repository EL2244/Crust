//! A list of signatures by members on one body.
//!
//! The encoding is N in two bytes, a bitmap of N bits padded with zeros to whole bytes (member i is
//! bit i mod 8 of byte i / 8, the least significant bit first), and one signature for each set bit,
//! in the order of the members. Member i's signature is on `vote::message(domain, i, body)`.

use crate::bytes::{get_u16, put_u16};
use crate::committee::{Committee, MAX_MEMBERS};
use crate::vote::message;
use crate::{Digest, SIGNATURE, ext};
use alloc::vec::Vec;

/// Bytes before the first signature, in a list over `n` members.
pub fn head(n: usize) -> usize {
    2 + (n + 7) / 8
}

/// Bytes of a list of `count` signatures over `n` members.
pub fn size(n: usize, count: usize) -> usize {
    head(n) + count * SIGNATURE
}

/// Whether bit `i` of the bitmap is set. The caller has checked the length.
fn bit(list: &[u8], i: usize) -> bool {
    (list[2 + i / 8] >> (i % 8)) & 1 == 1
}

/// Whether `list` has the length and the N of a list of `count` signatures over `n` members.
fn shaped(n: usize, count: usize, list: &[u8]) -> bool {
    n <= MAX_MEMBERS && count <= n && list.len() == size(n, count) && get_u16(list) == n
}

/// The signers of `list` in ascending order, if it is a list of exactly `count` signatures over `n`
/// members.
pub fn signers(n: usize, count: usize, list: &[u8]) -> Option<Vec<usize>> {
    if !shaped(n, count, list) {
        return None;
    }
    let mut out = Vec::new();
    let mut padded = false;
    let bits = 8 * (head(n) - 2);
    let mut i = 0;
    while i < bits {
        if bit(list, i) {
            if i < n {
                out.push(i);
            } else {
                padded = true;
            }
        }
        i += 1;
    }
    if padded || out.len() != count { None } else { Some(out) }
}

/// The signature at place `j` of a list over `n` members. The caller has checked the length.
pub fn signature(n: usize, list: &[u8], j: usize) -> &[u8] {
    let at = head(n) + j * SIGNATURE;
    &list[at..at + SIGNATURE]
}

/// Whether the signature at place `j` of `list` is member `i`'s on `body` under `domain`.
fn signed_by(committee: &Committee, domain: &Digest, body: &[u8], list: &[u8], j: usize, i: usize) -> bool {
    let signed = message(domain, i, body);
    ext::verify(&committee.members()[i].key, &signed, signature(committee.size(), list, j))
}

/// Whether `list` holds valid signatures on `body` under `domain` by exactly `count` distinct
/// members.
pub fn check(committee: &Committee, domain: &Digest, body: &[u8], count: usize, list: &[u8]) -> bool {
    let who = match signers(committee.size(), count, list) {
        Some(who) => who,
        None => return false,
    };
    let mut valid = true;
    let mut j = 0;
    while valid && j < who.len() {
        valid = signed_by(committee, domain, body, list, j, who[j]);
        j += 1;
    }
    valid
}

/// N and the bitmap for `who`, if it is strictly ascending and below `n`.
pub fn encode_head(n: usize, who: &[usize]) -> Option<Vec<u8>> {
    if n > MAX_MEMBERS {
        return None;
    }
    let mut out = Vec::new();
    put_u16(&mut out, n);
    while out.len() < head(n) {
        out.push(0);
    }
    let mut ordered = true;
    let mut least = 0;
    let mut j = 0;
    while ordered && j < who.len() {
        let i = who[j];
        ordered = least <= i && i < n;
        if ordered {
            out[2 + i / 8] |= 1 << (i % 8);
            least = i + 1;
        }
        j += 1;
    }
    if ordered { Some(out) } else { None }
}

/// The list of the first `keep` signers of a list of `count`.
pub fn shorten(n: usize, count: usize, keep: usize, list: &[u8]) -> Option<Vec<u8>> {
    let who = signers(n, count, list)?;
    if keep > count {
        return None;
    }
    let mut out = encode_head(n, &who[..keep])?;
    out.extend_from_slice(&list[head(n)..size(n, keep)]);
    Some(out)
}
