//! The public side of a list: names, digests, weights and Pick. Signers and the coordinator compute it alike.
use crate::key::Group;
use crate::profile::PLACES;
use crate::profile::Profile;
use large_engine::base::Base;
use large_engine::base::Matrix as Square;
use large_engine::base::Wide;
use large_engine::hash;
use large_engine::hash::Digest;
use large_engine::points;
use large_engine::points::Element;
use mldsa::ring;
use moulin_core::field::Fq;
use moulin_core::fips::Matrix;
use moulin_core::lift::phase;
use moulin_core::pick;
use moulin_core::pick::OffsetTable;
use zeroize::Zeroizing;

/// Bytes of a commitment.
pub const COMMITMENT: usize = 2688;
/// Bytes of a point of the number.
pub const POINT: usize = 64;
/// The margin of Pick.
const MARGIN: i32 = 122;

/// The entry that lists attempts and kits.
pub const LIST: u8 = 0;
/// The entry with the coin.
pub const NUMBER: u8 = 1;
/// The entry with the numbers.
pub const RELEASE: u8 = 2;
/// The entry that asks for further bodies of a chain, and the use of the keys that move it.
pub const NEXT: u8 = 3;
/// The entry that closes a list.
pub const CLOSE: u8 = 4;
/// The entry that spends an item.
pub const SPEND: u8 = 5;
/// The entry that spends all items of a batch.
pub const DROP: u8 = 6;
/// The entry that shows a key for a lock.
pub const SHOW: u8 = 7;

/// An item, by the last digest of its batch and its index there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Name {
    /// The last digest.
    pub batch: Digest,
    /// The index.
    pub index: usize,
}

impl Name {
    /// The first bytes of the digest and the index in two bytes.
    pub fn bytes(&self, first: usize) -> Vec<u8> {
        let mut out = self.batch[..first].to_vec();
        out.extend_from_slice(&(self.index as u16).to_le_bytes());
        out
    }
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
    hash::digest("frazil-large/attempt", &[&name.bytes(64), commitment])
}

/// d_1. Each position gives d_a and the name of its kit.
pub fn list(group: &Group, set: &[u8], mu: &Digest, coin: &Name, positions: &[(Digest, Name)]) -> Digest {
    let mut all = coin.bytes(64);
    all.push(positions.len() as u8);
    for i in 0..positions.len() {
        all.extend_from_slice(&positions[i].0);
        all.extend_from_slice(&positions[i].1.bytes(64));
    }
    hash::digest("frazil-large/list", &[&group.kid, set, mu, &all])
}

/// d_2.
pub fn number(first: &Digest, coin: &[u8], picks: &[Picked]) -> Digest {
    let mut all = Vec::with_capacity(52 * picks.len());
    for i in 0..picks.len() {
        all.extend_from_slice(&picks[i].pick.ctilde);
        all.extend_from_slice(&(picks[i].pick.offset as u32).to_le_bytes());
    }
    hash::digest("frazil-large/number", &[first, coin, &all])
}

/// The digest after a request for count bodies, with the numbers if it is the first.
pub fn release(d: &Digest, count: usize, numbers: &[u8]) -> Digest {
    hash::digest("frazil-large/release", &[d, &[count as u8], numbers])
}

/// The start of the chain of signer j.
pub fn chain(second: &Digest, j: usize, key: &[u8]) -> Digest {
    hash::digest("frazil-large/chain", &[second, &[j as u8], key])
}

/// The chain after a key for next.
pub fn next(chain: &Digest, key: &[u8]) -> Digest {
    hash::digest("frazil-large/next", &[chain, key])
}

/// Bytes of a body.
pub fn body_bytes(p: &Profile) -> usize {
    32 * p.t * (1 + p.chain as usize) + 23 * p.bundles() / 8
}

fn add(bytes: &mut [u8], pad: &[u8]) {
    for i in 0..bytes.len() {
        bytes[i] ^= pad[i];
    }
}

fn cover(label: &str, parts: &[&[u8]], bytes: &mut [u8]) {
    let mut pad = Zeroizing::new(vec![0; bytes.len()]);
    hash::oracle(label, parts).squeeze(&mut pad);
    add(bytes, &pad);
}

/// Adds the stream that wraps the point of the number and the MACs.
pub fn wrap(d: &Digest, j: usize, key: &[u8], bytes: &mut [u8]) {
    cover("frazil-large/wrap", &[d, &[j as u8], key], bytes);
}

/// Adds the stream that locks the points of the response.
pub fn lock(d: &Digest, position: usize, j: usize, key: &[u8], bytes: &mut [u8]) {
    cover("frazil-large/lock", &[d, &[position as u8, j as u8], key], bytes);
}

/// Adds the stream that covers a body of a chain.
pub fn hide(d: &Digest, position: usize, j: usize, chain: &Digest, bytes: &mut [u8]) {
    cover("frazil-large/body", &[d, &[position as u8, j as u8], chain], bytes);
}

/// The table of offsets of a key.
pub fn offsets(group: &Group) -> OffsetTable {
    let mut rho = [0; 32];
    rho.copy_from_slice(&group.pk[..32]);
    OffsetTable::new(&Matrix::expand(&rho))
}

/// What Pick fixes.
pub struct Picked {
    /// The shift plus the offset, modulo q.
    pub shift: Vec<u32>,
    /// The challenge with its hash and the high bits.
    pub pick: pick::Pick,
}

/// The shift H_+: half-bytes under 9, low half first, each taken from 4.
fn shift(coin: &[u8], first: &Digest, position: usize) -> Vec<u32> {
    let mut s = hash::oracle("frazil-large/shift", &[coin, first, &[position as u8]]);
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

/// The points of some holders.
pub fn nodes<B: Base>(p: &Profile, holders: &[usize]) -> Vec<Element> {
    let mut out = Vec::with_capacity(holders.len());
    for i in 0..holders.len() {
        out.push(p.terms.point::<B>(holders[i]));
    }
    out
}

/// The weights of holder j over a panel at the first count slots.
pub fn weights<B: Base>(p: &Profile, panel: &[usize], j: usize, count: usize) -> Vec<Element> {
    let (x, mut below, mut out) = (p.terms.point::<B>(j), points::constant(1), Vec::with_capacity(count));
    for i in 0..panel.len() {
        if panel[i] != j {
            below = points::mul::<B>(&below, &points::sub::<B>(&x, &p.terms.point::<B>(panel[i])));
        }
    }
    below = points::inverse::<B>(&below);
    for s in 0..count {
        let (mut above, at) = (below, p.terms.slot::<B>(s));
        for i in 0..panel.len() {
            if panel[i] != j {
                above = points::mul::<B>(&above, &points::sub::<B>(&at, &p.terms.point::<B>(panel[i])));
            }
        }
        out.push(above);
    }
    out
}

/// The elements theta with Tr(theta y) = out_b(y) for the four lanes, and then Tr(theta y) = y_0.
pub fn readers() -> [Element; 5] {
    let (traces, mut gram, mut out) = (points::traces::<Wide>(), Square::new(8, 8), [[0; 8]; 5]);
    for i in 0..64 {
        gram.at[i] = traces[i / 8 + i % 8];
    }
    let back = gram.inverse::<Wide>().expect("the trace form is perfect");
    for b in 0..5 {
        let row = if b < 4 { points::OUT[b] } else { points::constant(1) };
        for i in 0..64 {
            out[b][i / 8] = Wide::add(out[b][i / 8], Wide::mul(back.at[i], row[i % 8]));
        }
    }
    out
}

/// The trace.
pub fn trace(x: &Element) -> u64 {
    let (traces, mut out) = (points::traces::<Wide>(), 0);
    for c in 0..8 {
        out = Wide::add(out, Wide::mul(traces[c], x[c]));
    }
    out
}

/// The 64 bytes of a point.
pub fn put_point(x: &Element) -> [u8; POINT] {
    let mut out = [0; POINT];
    for c in 0..8 {
        out[8 * c..8 * c + 8].copy_from_slice(&x[c].to_le_bytes());
    }
    out
}

/// From these bytes.
pub fn take_point(b: &[u8]) -> Element {
    let (mut out, mut word, b) = ([0; 8], [0; 8], &b[..POINT]);
    for c in 0..8 {
        word.copy_from_slice(&b[8 * c..8 * c + 8]);
        out[c] = u64::from_le_bytes(word);
    }
    out
}

/// The sum of weights times points.
pub fn combine(weights: &[Element], x: &[Element]) -> Element {
    let mut out = [0; 8];
    for i in 0..x.len() {
        let term = points::mul::<Wide>(&x[i], &weights[i]);
        for c in 0..8 {
            out[c] = Wide::add(out[c], term[c]);
        }
    }
    out
}

/// The ranks of the f signers whose points a keeper is given: the first ones but itself.
pub fn given(p: &Profile, keeper: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(p.terms.f);
    for i in 0..p.terms.f + 1 {
        if i != keeper {
            out.push(i);
        }
    }
    out
}
