//! A certificate in the order of the engine, and in the order of frame and parts.

use crate::codec;
use crate::votes::{Certificate, SET};
use bytes::Bytes;
use chain_core::{
    SIGNATURE,
    committee::{MAX_MEMBERS, faults},
    list,
};
use varve::{setup::set_of, wire::KEY};

fn ones(bytes: &[u8]) -> usize {
    let mut sum = 0;
    for i in 0..bytes.len() {
        sum += bytes[i].count_ones() as usize;
    }
    sum
}

/// The side certificate, the places at which the head of the list begins and ends, and the number of set bits
/// in its bitmap, if a committee can have n members.
fn cut(n: usize, bytes: &[u8]) -> Option<(Certificate, usize, usize, usize)> {
    if n == 0 || n > MAX_MEMBERS {
        return None;
    }
    let (side, from) = codec::first(n, bytes)?;
    let to = from + list::head(n);
    if bytes.len() < to {
        return None;
    }
    Some((side, from, to, ones(&bytes[from + 2..to])))
}

/// The bytes of the field of a party that missed the dealing.
fn long(n: usize) -> usize {
    SET + KEY * (faults(n) + 1)
}

/// Whether these parties are the members with these indices.
fn same(voters: &[u16], signers: &[usize]) -> bool {
    let mut all = voters.len() == signers.len();
    for i in 0..voters.len() {
        all = all && usize::from(voters[i]) == signers[i] + 1;
    }
    all
}

/// The bytes of the next field. A long one begins with a set of f + 1 helpers.
fn next(n: usize, rest: &[u8]) -> usize {
    if rest.len() >= long(n)
        && let Some(set) = set_of(rest, 0, n)
        && set.len() == faults(n) + 1
    {
        return long(n);
    }
    rest.len().min(KEY)
}

/// The places, a set apart, at which a long field could begin.
fn starts(n: usize, fields: &[u8]) -> usize {
    let (mut count, mut at) = (0, 0);
    while at < fields.len() {
        if next(n, &fields[at..]) == long(n) {
            count += 1;
        }
        at += SET;
    }
    count
}

/// Whether the fields of `count` voters hold one long field for each such place, so that none is read wrongly.
fn plain(n: usize, count: usize, fields: &[u8]) -> bool {
    fields.len() == KEY * count + starts(n, fields) * (long(n) - KEY)
}

/// Adds one part for each signature: the next field, zeros and the signature.
fn spread(part: usize, n: usize, fields: &[u8], signatures: &[u8], mut out: Vec<u8>) -> Option<Vec<u8>> {
    let (mut at, mut from) = (0, 0);
    while at < signatures.len() {
        let (len, to) = (next(n, &fields[from..]), signatures.len().min(at + SIGNATURE));
        if part < len + SIGNATURE {
            return None;
        }
        out.extend_from_slice(&fields[from..from + len]);
        out.resize(out.len() + (part - len - SIGNATURE), 0);
        out.extend_from_slice(&signatures[at..to]);
        (at, from) = (to, from + len);
    }
    Some(out)
}

/// The body in the order of frame and parts of `part` bytes, if its voters are the list's signers and
/// their fields can be told apart.
pub(crate) fn arrange(part: usize, n: usize, body: &[u8]) -> Option<Vec<u8>> {
    let (side, from, to, count) = cut(n, body)?;
    let signers = list::signers(n, count, &body[from..])?;
    let voters = set_of(&side.voters, 0, n)?;
    if side.seed.is_some() && !(same(&voters, &signers) && plain(n, count, &side.fields)) {
        return None;
    }
    let bare = Certificate { seed: side.seed, tail: side.tail, voters: side.voters, fields: Bytes::new() };
    let mut out = codec::encoded(&bare);
    out.extend_from_slice(&body[from..to]);
    spread(part, n, &side.fields, &body[to..], out)
}

/// The bytes of the field with which a padded one begins. It has none if it is too short for a long one.
fn kept(n: usize, field: &[u8]) -> usize {
    let mut len = KEY;
    for i in KEY..field.len() {
        if field[i] != 0 {
            len = long(n);
        }
    }
    if len <= field.len() { len } else { 0 }
}

/// The fields and the signatures in these parts. The caller has checked that the last one is whole.
fn gather(part: usize, n: usize, seeded: bool, parts: &[u8], room: usize) -> (Vec<u8>, Vec<u8>) {
    let (mut fields, mut signatures, mut at) = (Vec::new(), Vec::with_capacity(room), 0);
    while at < parts.len() {
        let (mid, to) = (at + (part - SIGNATURE), at + part);
        if seeded {
            fields.extend_from_slice(&parts[at..at + kept(n, &parts[at..mid])]);
        }
        signatures.extend_from_slice(&parts[mid..to]);
        at = to;
    }
    (fields, signatures)
}

/// The body in the order of the engine, if it holds one part for each set bit. This bounds the fields, whose
/// length the codec writes in 32 bits.
pub(crate) fn restore(part: usize, n: usize, arranged: &[u8]) -> Option<Vec<u8>> {
    let (side, from, to, count) = cut(n, arranged)?;
    if arranged.len() - to != count * part {
        return None;
    }
    let (fields, signatures) = gather(part, n, side.seed.is_some(), &arranged[to..], count * SIGNATURE);
    let whole =
        Certificate { seed: side.seed, tail: side.tail, voters: side.voters, fields: Bytes::from(fields) };
    let mut out = codec::encoded(&whole);
    out.extend_from_slice(&arranged[from..to]);
    out.extend_from_slice(&signatures);
    Some(out)
}

/// The bytes ahead of the list in an arranged body or its frame.
pub(crate) fn before(n: usize, bytes: &[u8]) -> Option<usize> {
    let (side, from, _, _) = cut(n, bytes)?;
    if side.fields.is_empty() { Some(from) } else { None }
}
