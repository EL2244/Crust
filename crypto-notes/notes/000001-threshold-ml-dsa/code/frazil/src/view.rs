//! The public side of a list: names, digests, chains and Pick. Signers and the coordinator compute it alike.
use crate::key::Group;
use crate::profile::Form;
use crate::profile::PLACES;
use crate::profile::Profile;
use mldsa::ring;
use moulin_core::field::Fq;
use moulin_core::fips::Matrix;
use moulin_core::lift::phase;
use moulin_core::pick;
use moulin_core::pick::OffsetTable;
use seed_engine::Set;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::wire;
use zeroize::Zeroizing;

/// Bytes of a commitment.
pub const COMMITMENT: usize = 2688;
/// The margin of Pick.
const MARGIN: i32 = 122;

/// The kinds of entries of a message.
pub const LIST: u8 = 0;
/// The entry with a reply and a number of positions.
pub const STEP: u8 = 1;
/// The entry that shows an accept key.
pub const SHOW: u8 = 2;
/// The entry that closes a list.
pub const CLOSE: u8 = 3;
/// The entry that spends an item or a batch.
pub const SPEND: u8 = 4;
/// The List whose points of responses wait for Respond.
#[cfg(feature = "levers")]
pub const INDEX_LIST: u8 = 5;
/// The entry that shows an accept key and asks for the rest of its body.
#[cfg(feature = "levers")]
pub const RESPOND: u8 = 6;
/// The zero bytes ahead of the point of a response in such a list.
#[cfg(feature = "levers")]
pub const ZEROS: usize = 8;

/// An item, by the last digest of its batch and its index there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Name {
    /// The last digest.
    pub batch: Digest,
    /// The index among the items of its kind.
    pub index: usize,
}

impl Name {
    /// Appends the first bytes of the digest and the index in two bytes.
    pub fn put(&self, bytes: usize, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.batch[..bytes]);
        out.extend_from_slice(&(self.index as u16).to_le_bytes());
    }
}

/// Bytes of an accept or reject key.
pub fn key_bytes(p: &Profile) -> usize {
    if p.form == Form::Three { 32 } else { 64 }
}

/// Bytes of a body.
pub fn body_bytes(p: &Profile) -> usize {
    let terms = if p.form == Form::Three { 32 * p.t } else { crate::garble::term_bytes(p) };
    terms + wire::bytes(p.bundles(), 23)
}

/// Bytes of the part of a body that goes first: the terms and this many zero bytes.
#[cfg(feature = "levers")]
pub fn head_bytes(p: &Profile, zeros: usize) -> usize {
    body_bytes(p) - wire::bytes(p.bundles(), 23) + zeros
}

/// A v for a public v.
pub fn times(group: &Group, v: &[u32]) -> Vec<u32> {
    let (mut x, mut out) = ([[0; 256]; 5], [[0; 256]; 6]);
    x.as_flattened_mut().copy_from_slice(v);
    group.a.times(&x, &mut out);
    out.as_flattened().to_vec()
}

/// rd, place by place.
pub fn phases(w: &[u32]) -> Vec<u16> {
    let mut out = Vec::with_capacity(w.len());
    for i in 0..w.len() {
        out.push(phase(Fq::reduce(w[i] as u64)));
    }
    out
}

/// d_a, from the bytes of the commitment.
pub fn attempt(name: &Name, commitment: &[u8]) -> Digest {
    hash::digest("frazil/attempt", &[&name.batch, &(name.index as u16).to_le_bytes(), commitment])
}

/// d_1. Each position gives d_a and, in three rounds, the name of its kit.
pub fn list(group: &Group, signers: Set, mu: &Digest, coin: &Name, positions: &[(Digest, Name)]) -> Digest {
    let mut all = Vec::with_capacity(67 + 130 * positions.len());
    coin.put(64, &mut all);
    all.push(positions.len() as u8);
    for i in 0..positions.len() {
        all.extend_from_slice(&positions[i].0);
        if group.profile.form == Form::Three {
            positions[i].1.put(64, &mut all);
        }
    }
    hash::digest("frazil/list", &[&group.kid, &signers.to_le_bytes(), mu, &all])
}

/// d_1 with the form of the list, if the key admits two forms.
#[cfg(feature = "levers")]
pub fn formed(p: &Profile, first: &Digest, index: bool) -> Digest {
    if p.pulls(crate::levers::INDEX) { hash::digest("frazil/form", &[first, &[index as u8]]) } else { *first }
}

/// Appends what a digest reads of a challenge: its hash and the number of its offset.
pub fn challenge(pick: &pick::Pick, out: &mut Vec<u8>) {
    out.extend_from_slice(&pick.ctilde);
    out.extend_from_slice(&(pick.offset as u32).to_le_bytes());
}

/// The digest after a number of positions, their challenges and a reply.
pub fn step(d: &Digest, count: usize, challenges: &[u8], reply: &[u8]) -> Digest {
    hash::digest("frazil/step", &[d, &[count as u8], challenges, reply])
}

/// The start of the chain of signer j.
pub fn chain(first: &Digest, j: usize, key: &[u8]) -> Digest {
    hash::digest("frazil/chain", &[first, &[j as u8], key])
}

/// The chain after the key of a keeper.
pub fn kept(chain: &Digest, key: &[u8]) -> Digest {
    hash::digest("frazil/keeper", &[chain, key])
}

/// The chain after a reject key.
pub fn rejected(chain: &Digest, key: &[u8]) -> Digest {
    hash::digest("frazil/reject", &[chain, key])
}

/// Adds a pad, byte by byte.
pub(crate) fn xor(bytes: &mut [u8], pad: &[u8]) {
    for i in 0..bytes.len() {
        bytes[i] ^= pad[i];
    }
}

fn cover(label: &str, parts: &[&[u8]], bytes: &mut [u8]) {
    let mut pad = Zeroizing::new(vec![0; bytes.len()]);
    hash::oracle(label, parts).squeeze(&mut pad);
    xor(bytes, &pad);
}

/// Adds the stream that locks the point of the response.
pub fn lock(d: &Digest, position: usize, j: usize, key: &[u8], bytes: &mut [u8]) {
    cover("frazil/lock", &[d, &[position as u8, j as u8], key], bytes);
}

/// Adds the stream that covers a body.
pub fn wrap(d: &Digest, position: usize, chain: &Digest, bytes: &mut [u8]) {
    cover("frazil/body", &[d, &[position as u8], chain], bytes);
}

/// The table of offsets of a key.
pub fn offsets(group: &Group) -> OffsetTable {
    let mut rho = [0; 32];
    rho.copy_from_slice(&group.pk[..32]);
    OffsetTable::new(&Matrix::expand(&rho))
}

/// What Pick fixes at a position.
pub struct Picked {
    /// The shift plus the offset, modulo q.
    pub shift: Vec<u32>,
    /// The challenge with its hash and the high bits.
    pub pick: pick::Pick,
}

/// The shift H_+: half-bytes under 9, low half first, each taken from 4.
fn shift(coin: &[u8], first: &Digest, position: usize) -> Vec<u32> {
    let mut s = hash::oracle("frazil/shift", &[coin, first, &[position as u8]]);
    let mut out = Vec::with_capacity(PLACES[0] + 1);
    while out.len() < PLACES[0] {
        let b = s.byte();
        if b & 15 < 9 {
            out.push(ring::sub(4, b as u32 & 15));
        }
        if b >> 4 < 9 {
            out.push(ring::sub(4, b as u32 >> 4));
        }
    }
    out.truncate(PLACES[0]);
    out
}

/// Pick on the shifted commitment, or None.
pub fn picked(
    (group, table): (&Group, &OffsetTable),
    (mu, coin, first): (&Digest, &[u8], &Digest),
    position: usize,
    w: &[u16],
) -> Option<Picked> {
    let mut shift = shift(coin, first, position);
    let mut moved = phases(&times(group, &shift));
    for i in 0..moved.len() {
        moved[i] = (moved[i] + w[i]) & 0x3fff;
    }
    let pick = pick::pick(table, MARGIN, mu, &moved)?;
    let offset = pick.offset();
    for i in 0..shift.len() {
        shift[i] = ring::add(shift[i], ring::from_signed(offset[i] as i32));
    }
    Some(Picked { shift, pick })
}

/// l_s(j): the value at the point of holder j of the polynomial of lane s.
pub fn lane_weight(p: &Profile, s: usize, j: usize) -> u32 {
    let (mut above, mut below) = (1, 1);
    for other in 0..p.lanes() {
        if other != s {
            above = ring::mul(above, (j + other + 2) as u32);
            below = ring::mul(below, ring::sub(other as u32, s as u32));
        }
    }
    ring::mul(above, seed_engine::fq::inverse(below))
}
