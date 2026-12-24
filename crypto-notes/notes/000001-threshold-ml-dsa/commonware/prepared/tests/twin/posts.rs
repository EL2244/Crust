//! The layout of posts, and the encoding of the timelock's keys.

use crate::board::{Parties, Post, each, max_part};
use bytes::Bytes;
use varve::{
    Head, Setup, Table,
    field::packed_len,
    hash, log,
    setup::TAIL,
    tree,
    wire::{CAPSULE, DIGEST, Digest},
};
use varve_keys::{Key, Keys, from_path, key::leaf};

/// The digest of a signed head.
pub fn digest(signed: &[u8]) -> Digest {
    hash::bytes(hash::start(b"simplex-prepared/head", signed))
}

fn sized(bytes: &[u8]) -> Option<(&[u8], &[u8])> {
    let (len, rest) = bytes.split_first_chunk()?;
    rest.split_at_checked(u32::from_le_bytes(*len) as usize)
}

/// A member's reply, cut into its signed head and its parts.
pub fn split(reply: &[u8]) -> Option<(Bytes, Vec<Bytes>)> {
    let (signed, mut rest) = reply.split_at(log::cut(reply, 0)?.0.to);
    let mut parts = Vec::new();
    while !rest.is_empty() {
        let (part, after) = sized(rest)?;
        parts.push(Bytes::copy_from_slice(part));
        rest = after;
    }
    Some((Bytes::copy_from_slice(signed), parts))
}

/// Whether a signed head has the step and size of `post`, and names no part or, where the step has
/// parts, one for each party.
pub fn fits(setup: &Setup, post: &Post, signed: &[u8]) -> bool {
    let Some((head, signature)) = sized(signed) else { return false };
    let [step, count, named @ ..] = head else { return false };
    let count = usize::from(*count);
    signed.len() == post.size as usize
        && sized(signature).is_some_and(|(_, rest)| rest.is_empty())
        && *step == post.step
        && (count == 0 || (count == setup.n && max_part(setup, post.step) > 0))
        && named.len() >= DIGEST * count
}

/// The digest of the part for party j that a head names, if it names parts. The head fits.
pub fn part(signed: &[u8], j: u16) -> Option<Digest> {
    let at = 6 + DIGEST * (usize::from(j) - 1);
    signed.get(at..at + DIGEST).filter(|_| j <= u16::from(signed[5]))?.try_into().ok()
}

/// The digest of a bundle.
pub fn bundle_digest(bundle: &[u8]) -> Digest {
    hash::bytes(hash::start(b"simplex-prepared/bundle", bundle))
}

/// The parts, each with its length.
pub fn bundle<'a>(parts: impl IntoIterator<Item = &'a [u8]>) -> Vec<u8> {
    parts.into_iter().flat_map(|part| [&(part.len() as u32).to_le_bytes()[..], part].concat()).collect()
}

/// The parts of a bundle, if they are those that the head names for these readers, within the bound.
pub fn unbundle(
    bundle: &Bytes,
    signed: &[u8],
    readers: Parties,
    most: usize,
) -> Option<Vec<(Digest, Bytes)>> {
    let (mut parts, mut rest) = (Vec::new(), &bundle[..]);
    for reader in each(readers) {
        let (bytes, after) = sized(rest)?;
        let digest = log::part_digest(bytes);
        if bytes.len() > most || digest != part(signed, reader).unwrap_or(log::part_digest(&[])) {
            return None;
        }
        parts.push((digest, bundle.slice_ref(bytes)));
        rest = after;
    }
    rest.is_empty().then_some(parts)
}

/// The body of a head with no parts.
pub fn body(signed: &[u8]) -> Option<&[u8]> {
    sized(signed)?.0.get(2..)
}

const LEAF: usize = CAPSULE + TAIL.div_ceil(2) * 3;

/// The most bytes of the keys of an epoch.
pub fn max_keys(setup: &Setup) -> usize {
    setup.plan.count * (2 + LEAF + 16 * DIGEST)
}

/// Each key as a flag, its leaf and its path.
pub fn encode_keys(keys: &Keys) -> Vec<u8> {
    let mut out = Vec::new();
    for (rank, key) in keys.keys.iter().enumerate() {
        let path = keys.path(rank);
        out.extend_from_slice(&[u8::from(key.is_some()), path.len() as u8]);
        out.extend_from_slice(&leaf(key));
        out.extend_from_slice(&path.concat());
    }
    out
}

/// The keys of these bytes, if each lies under the root.
pub fn decode_keys(setup: &Setup, root: &Digest, run: &Digest, mut bytes: &[u8]) -> Option<Vec<Option<Key>>> {
    let mut keys = Vec::new();
    for rank in 0..setup.plan.count {
        let ([flag @ (0 | 1), depth], rest) = bytes.split_first_chunk()? else { return None };
        let (leaf, rest) = rest.split_at_checked(if *flag == 1 { CAPSULE + packed_len(TAIL) } else { 0 })?;
        let (path, rest) = rest.split_at_checked(DIGEST * usize::from(*depth))?;
        keys.push(from_path(setup, root, run, setup.plan.keyed(rank) as u64, leaf, path.as_chunks().0)?);
        bytes = rest;
    }
    bytes.is_empty().then_some(keys)
}

/// A table as it is stored and served, behind its join list.
pub fn store(joins: &[u8], table: &[u8]) -> Vec<u8> {
    [&(joins.len() as u32).to_le_bytes(), joins, table].concat()
}

/// The join list and the table.
pub fn unstore(bytes: &[u8]) -> Option<(&[u8], &[u8])> {
    let (size, rest) = bytes.split_first_chunk()?;
    rest.split_at_checked(u32::from_le_bytes(*size) as usize)
}

/// The table's head and the top of its tree, which hash to its root.
pub fn cover(setup: &Setup, table: &Table) -> Vec<u8> {
    let leaf = hash::leaf(&table.head.run, 1, &table.rows[0].to_bytes());
    let top = tree::climb(setup.plan.rows(), 0, leaf, &table.path(1)).expect("a table has rows");
    [&table.head.to_bytes()[..], &top].concat()
}

/// The bytes of the table with this root, if the cover is its own.
pub fn table_size(setup: &Setup, root: &Digest, cover: &[u8]) -> Option<usize> {
    let (bytes, top) = cover.split_last_chunk()?;
    let head = Head::from_bytes(setup, bytes).filter(|_| hash::root(bytes, top) == *root)?;
    let rows = (1..=setup.plan.rows()).map(|u| packed_len(head.leaf_len(setup, u)));
    Some(bytes.len() + CAPSULE * head.missing.len() * head.helpers.len() + rows.sum::<usize>())
}
