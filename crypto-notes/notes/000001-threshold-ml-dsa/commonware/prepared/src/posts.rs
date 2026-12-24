//! The layout of posts, and the encoding of the timelock's keys.

use crate::board::{Parties, Post, max_part, only};
use crate::hash;
use bytes::Bytes;
use varve::{
    Head, Setup, Table,
    field::packed_len,
    log,
    setup::{MAX_PARTIES, TAIL},
    tree,
    wire::{CAPSULE, DIGEST, Digest, digest_at, length_at},
};
use varve_keys::{Key, Keys, from_path, key::leaf};

/// The digest of a signed head.
pub fn digest(signed: &[u8]) -> Digest {
    hash::head(signed)
}

/// The end of the field whose length stands at this place.
fn end(bytes: &[u8], at: usize) -> Option<usize> {
    if bytes.len() < 4 || at > bytes.len() - 4 {
        return None;
    }
    let len = length_at(bytes, at);
    if len > bytes.len() - at - 4 { None } else { Some(at + 4 + len) }
}

fn push_sized(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(bytes);
}

/// A member's reply, cut into its signed head and its parts.
pub fn split(reply: &[u8]) -> Option<(Bytes, Vec<Bytes>)> {
    let signed = log::cut(reply, 0)?.0.to;
    let (mut parts, mut at, mut whole) = (Vec::new(), signed, true);
    while whole && at < reply.len() {
        match end(reply, at) {
            Some(to) => {
                parts.push(Bytes::copy_from_slice(&reply[at + 4..to]));
                at = to;
            }
            None => whole = false,
        }
    }
    if whole { Some((Bytes::copy_from_slice(&reply[..signed]), parts)) } else { None }
}

/// Whether a signed head has the step and size of `post`, and names no part or, where the step has
/// parts, one for each party.
pub fn fits(setup: &Setup, post: &Post, signed: &[u8]) -> bool {
    let Some(head) = end(signed, 0) else { return false };
    if head < 6 {
        return false;
    }
    let count = usize::from(signed[5]);
    signed.len() == post.size as usize
        && end(signed, head) == Some(signed.len())
        && signed[4] == post.step
        && (count == 0 || (count == setup.n && max_part(setup, post.step) > 0))
        && head - 6 >= DIGEST * count
}

/// The digest of the part for party j that a head names, if it names parts. The head fits.
pub fn part(signed: &[u8], j: u16) -> Option<Digest> {
    let at = 6 + DIGEST * (usize::from(j) - 1);
    if at + DIGEST <= signed.len() && j <= u16::from(signed[5]) { Some(digest_at(signed, at)) } else { None }
}

/// The digest of a bundle.
pub fn bundle_digest(bundle: &[u8]) -> Digest {
    hash::bundle(bundle)
}

/// The parts, each with its length.
pub fn bundle(parts: &[Bytes]) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..parts.len() {
        push_sized(&mut out, &parts[i]);
    }
    out
}

/// The end and the digest of the part at this place, if it is the one that the head names for the reader.
fn owed(bundle: &[u8], at: usize, signed: &[u8], reader: u16, most: usize) -> Option<(usize, Digest)> {
    let to = end(bundle, at)?;
    let digest = log::part_digest(&bundle[at + 4..to]);
    let named = match part(signed, reader) {
        Some(named) => named,
        None => log::part_digest(&[]),
    };
    if to - at - 4 > most || digest != named { None } else { Some((to, digest)) }
}

/// The parts of a bundle, if they are those that the head names for these readers, within the bound.
pub fn unbundle(
    bundle: &Bytes,
    signed: &[u8],
    readers: Parties,
    most: usize,
) -> Option<Vec<(Digest, Bytes)>> {
    let (mut parts, mut at, mut valid) = (Vec::new(), 0, true);
    for reader in 1..MAX_PARTIES as u16 + 1 {
        if valid && readers & only(reader) != 0 {
            match owed(bundle, at, signed, reader, most) {
                Some((to, digest)) => {
                    parts.push((digest, bundle.slice(at + 4..to)));
                    at = to;
                }
                None => valid = false,
            }
        }
    }
    if valid && at == bundle.len() { Some(parts) } else { None }
}

/// The body of a head with no parts.
pub fn body(signed: &[u8]) -> Option<&[u8]> {
    let head = end(signed, 0)?;
    if head < 6 { None } else { Some(&signed[6..head]) }
}

const LEAF: usize = CAPSULE + TAIL.div_ceil(2) * 3;

/// The most bytes of the keys of an epoch.
pub fn max_keys(setup: &Setup) -> usize {
    setup.plan.count * (2 + LEAF + 16 * DIGEST)
}

fn encode_key(out: &mut Vec<u8>, key: &Option<Key>, path: &[Digest]) {
    out.push(u8::from(key.is_some()));
    out.push(path.len() as u8);
    out.extend_from_slice(&leaf(key));
    for i in 0..path.len() {
        out.extend_from_slice(&path[i]);
    }
}

/// Each key as a flag, its leaf and its path.
pub fn encode_keys(keys: &Keys) -> Vec<u8> {
    let mut out = Vec::new();
    for rank in 0..keys.keys.len() {
        encode_key(&mut out, &keys.keys[rank], &keys.path(rank));
    }
    out
}

/// The key of this rank at this place, and the place after it.
fn decode_key(
    setup: &Setup,
    root: &Digest,
    run: &Digest,
    bytes: &[u8],
    at: usize,
    rank: usize,
) -> Option<(Option<Key>, usize)> {
    if bytes.len() - at < 2 || bytes[at] > 1 {
        return None;
    }
    let leaf = if bytes[at] == 1 { CAPSULE + packed_len(TAIL) } else { 0 };
    let path = DIGEST * usize::from(bytes[at + 1]);
    if bytes.len() - at - 2 < leaf + path {
        return None;
    }
    let (from, view) = (at + 2 + leaf, setup.plan.keyed(rank) as u64);
    let key =
        from_path(setup, root, run, view, &bytes[at + 2..from], bytes[from..from + path].as_chunks().0)?;
    Some((key, from + path))
}

/// The keys of these bytes, if each lies under the root.
pub fn decode_keys(setup: &Setup, root: &Digest, run: &Digest, bytes: &[u8]) -> Option<Vec<Option<Key>>> {
    let (mut keys, mut at, mut valid) = (Vec::new(), 0, true);
    for rank in 0..setup.plan.count {
        if valid {
            match decode_key(setup, root, run, bytes, at, rank) {
                Some((key, to)) => {
                    keys.push(key);
                    at = to;
                }
                None => valid = false,
            }
        }
    }
    if valid && at == bytes.len() { Some(keys) } else { None }
}

/// A table as it is stored and served, behind its join list.
pub fn store(joins: &[u8], table: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(4 + joins.len() + table.len());
    push_sized(&mut out, joins);
    out.extend_from_slice(table);
    out
}

/// The join list and the table.
pub fn unstore(bytes: &[u8]) -> Option<(&[u8], &[u8])> {
    let to = end(bytes, 0)?;
    Some((&bytes[4..to], &bytes[to..]))
}

/// The table's head and the top of its tree, which hash to its root.
pub fn cover(setup: &Setup, table: &Table) -> Vec<u8> {
    let leaf = varve::hash::leaf(&table.head.run, 1, &table.rows[0].to_bytes());
    let top = tree::climb(setup.plan.rows(), 0, leaf, &table.path(1)).expect("a table has rows");
    let mut out = table.head.to_bytes();
    out.extend_from_slice(&top);
    out
}

/// The bytes of the table with this root, if the cover is its own.
pub fn table_size(setup: &Setup, root: &Digest, cover: &[u8]) -> Option<usize> {
    if cover.len() < DIGEST {
        return None;
    }
    let (bytes, top) = (&cover[..cover.len() - DIGEST], digest_at(cover, cover.len() - DIGEST));
    let head = Head::from_bytes(setup, bytes)?;
    if varve::hash::root(bytes, &top) != *root {
        return None;
    }
    let mut size = bytes.len() + CAPSULE * head.missing.len() * head.helpers.len();
    for u in 1..setup.plan.rows() + 1 {
        size += packed_len(head.leaf_len(setup, u));
    }
    Some(size)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::service::{identity, setup};
    use varve::Plan;

    #[test]
    fn a_head_fits_only_its_step_size_and_count() {
        let listings: Vec<_> = (0..4).map(|i| identity(&[i; 32]).1).collect();
        let setup = setup(Plan::plain(1), &[0; 48], 1, &listings).unwrap();
        let fits = |step: u8, said: u8, count: u8, named: usize, tail: &[u8]| {
            let head = [&[step, count][..], &vec![7; DIGEST * named]].concat();
            let signed = [&(head.len() as u32).to_le_bytes()[..], &head, tail].concat();
            fits(&setup, &Post { step: said, size: signed.len() as u32, digest: [0; 48] }, &signed)
        };
        assert!(fits(2, 2, 4, 4, &[0; 4]) && fits(3, 3, 0, 0, &[0; 4]));
        assert!(!fits(2, 3, 0, 0, &[0; 4]) && !fits(3, 3, 4, 4, &[0; 4]));
        assert!(!fits(2, 2, 3, 4, &[0; 4]) && !fits(2, 2, 4, 3, &[0; 4]));
        assert!(!fits(2, 2, 4, 4, &[0; 5]) && !fits(2, 2, 4, 4, &[1, 0, 0, 0]));
        let signed = [2, 0, 0, 0, 3, 0, 0, 0, 0, 0];
        let sized = |size| super::fits(&setup, &Post { step: 3, size, digest: [0; 48] }, &signed);
        assert_eq!([9, 10, 11].map(sized), [false, true, false]);
        assert_eq!(part(&[0, 0, 0, 0, 2, 1, 7], 1), None);
    }

    #[test]
    fn a_bundle_holds_the_parts_that_are_owed() {
        let parts: [&[u8]; 3] = [b"one", b"", b"three"];
        let signed = [&[0, 0, 0, 0, 2, 3][..], &parts.map(log::part_digest).concat()].concat();
        let test = |held: &[&[u8]], tail: &[u8], readers, most| {
            let held: Vec<_> = held.iter().map(|part| Bytes::copy_from_slice(part)).collect();
            let bytes = [&bundle(&held)[..], tail].concat().into();
            unbundle(&bytes, &signed, readers, most).map(|parts| parts.len())
        };
        assert_eq!(test(&parts, &[], 0b111, 5), Some(3));
        assert_eq!(test(&[b"one", b""], &[], 0b1001, 5), Some(2));
        assert_eq!(test(&parts, &[], 0b111, 4), None);
        assert_eq!(test(&parts, &[0], 0b111, 5), None);
        assert_eq!(test(&parts[..2], &[], 0b111, 5), None);
        assert_eq!(test(&[b"three", b"one"], &[], 0b101, 5), None);
    }
}
