//! Lots: a short vector from a seed, with a commitment to its image. Also which lots are spare, and which serve a
//! nonce.
use crate::label;
use crate::shape::{Group, LOT, SEED, SEED_LEN, Shape};
use crate::share::every;
use crate::wire::{seed_at, seed_bytes, seeds_fit};
use crate::{Abort, Digest};
use mldsa::ring::from_signed;
use nilas::commit::digest_at;
use nilas::vector::{K, L, Q_BITS, VecK, add_rotated, add_rotated_bits, enc_vector, image, put_polys};
use zeroize::Zeroize;

/// The exponent of the rotation by -1.
const MINUS: u16 = 256;

/// Forms lot a of a dealer from the seed at place LOT * slot of values. It writes the opening and the first part of
/// the vector after the seed, appends the body, and gives the digest.
pub fn form(
    group: &Group,
    shape: &Shape,
    sid: &Digest,
    dealer: u8,
    a: usize,
    values: &mut [u32],
    slot: usize,
    bodies: &mut Vec<u8>,
) -> Digest {
    let at = LOT * slot;
    let key = a < shape.key_lots();
    let (one, two) = if key { (group.row.s1, group.row.s2) } else { (group.row.y1, group.row.y2) };
    let mut seed = seed_bytes(values, at);
    let (mut opening, mut x1, mut x2) = label::draw(sid, dealer, a as u16, &seed, &one, &two);
    let mut bytes = seed_bytes(&opening, 0);
    let mut w = image(&group.basis.a, &x1, &x2);
    values[at + SEED..at + 2 * SEED].copy_from_slice(&opening);
    for i in 0..L {
        for j in 0..256 {
            values[at + 2 * SEED + 256 * i + j] = from_signed(x1[i][j]);
        }
    }
    let digest = if key {
        close_key(sid, dealer, a, &bytes, &w, bodies)
    } else {
        close_nonce(sid, dealer, a, &bytes, &w, group.row.w_bits, bodies)
    };
    seed.zeroize();
    opening.zeroize();
    bytes.zeroize();
    x1.zeroize();
    x2.zeroize();
    w.zeroize();
    digest
}

fn close_key(sid: &Digest, dealer: u8, a: usize, op: &[u8; SEED_LEN], t: &VecK, out: &mut Vec<u8>) -> Digest {
    let (digest, mut body) = label::commit_key(sid, dealer, a as u16, op);
    add_rotated(&mut body, t, 0);
    put_polys(out, &body, K, Q_BITS);
    digest
}

fn close_nonce(
    sid: &Digest,
    dealer: u8,
    a: usize,
    op: &[u8; SEED_LEN],
    w: &VecK,
    bits: u32,
    out: &mut Vec<u8>,
) -> Digest {
    let (digest, mut body) = label::commit_nonce(sid, dealer, a as u16, op, bits);
    let mut rounded = enc_vector(w, bits);
    add_rotated_bits(&mut body, &rounded, 0, bits);
    rounded.zeroize();
    put_polys(out, &body, K, bits);
    digest
}

/// What the first decision makes of a dealer's lots.
pub struct Sorted {
    /// The key lot that the dealer keeps.
    pub key: usize,
    /// The spare lots: key lots in rising order, then nonce lots in the order of the shuffle.
    pub spare: Vec<usize>,
    /// The kept nonce lots, in the order in which they serve.
    pub kept: Vec<usize>,
}

/// The numbers below all in the order of a shuffle, which reads the draws from place 1 on.
fn shuffle(draws: &[u32], all: usize) -> Vec<usize> {
    let mut order = every(all);
    for j in 0..all {
        let r = j + draws[1 + j] as usize % (all - j);
        order.swap(j, r);
    }
    order
}

/// Sorts the lots of a dealer.
pub fn sort(group: &Group, shape: &Shape, deal: &Digest, dealer: u8) -> Sorted {
    let all = shape.kept(group) + shape.spare_nonces;
    let draws = label::spares(deal, dealer, 1 + all);
    let key = draws[0] as usize % shape.key_lots();
    let order = shuffle(&draws, all);
    let mut spare = Vec::new();
    let mut kept = Vec::new();
    for a in 0..shape.key_lots() {
        if a != key {
            spare.push(a);
        }
    }
    for j in 0..all {
        if j < shape.spare_nonces {
            spare.push(shape.key_lots() + order[j]);
        } else {
            kept.push(shape.key_lots() + order[j]);
        }
    }
    Sorted { key, spare, kept }
}

/// The passing dealers with their kept nonce lots.
pub struct Layout {
    /// The passing dealers.
    pub dealers: Vec<u8>,
    /// The kept lots of each.
    pub kept: Vec<Vec<usize>>,
    /// The number of nonces.
    pub nonces: usize,
    width: usize,
}

impl Layout {
    /// The layout for at least f + 1 distinct dealers.
    pub fn new(group: &Group, shape: &Shape, deal: &Digest, dealers: &[u8]) -> Layout {
        let mut kept = Vec::new();
        for j in 0..dealers.len() {
            kept.push(sort(group, shape, deal, dealers[j]).kept);
        }
        let nonces = shape.usable(group, dealers.len());
        Layout { dealers: dealers.to_vec(), kept, nonces, width: group.f + 1 }
    }

    /// The dealer and lot at place j of nonce v. Consecutive places name distinct dealers, and no lot serves twice.
    pub fn place(&self, v: usize, j: usize) -> (u8, usize) {
        let x = v * self.width + j;
        let p = self.dealers.len();
        (self.dealers[x % p], self.kept[x % p][x / p])
    }

    /// The digests that the openings of nonce v give, and the sum less their pads, mod 2^bits.
    pub fn open(&self, sid: &Digest, v: usize, openings: &[u8], sum: &VecK, bits: u32) -> (Vec<u8>, VecK) {
        let mut digests = Vec::new();
        let mut out = *sum;
        for j in 0..self.width {
            let (dealer, a) = self.place(v, j);
            let opening = seed_at(openings, SEED_LEN * j);
            let (digest, pad) = label::commit_nonce(sid, dealer, a as u16, &opening, bits);
            digests.extend_from_slice(&digest);
            add_rotated_bits(&mut out, &pad, MINUS, bits);
        }
        (digests, out)
    }
}

/// The sum less the pads of the key lots, mod q, if each opening holds values below q and gives its digest.
pub fn open_key(
    sid: &Digest,
    dealers: &[u8],
    lots: &[usize],
    digests: &[u8],
    openings: &[u8],
    sum: &VecK,
) -> Result<VecK, Abort> {
    if openings.len() != SEED_LEN * dealers.len() {
        return Err(Abort::Malformed);
    }
    let mut out = *sum;
    let mut good = seeds_fit(openings);
    for j in 0..dealers.len() {
        let opening = seed_at(openings, SEED_LEN * j);
        let (digest, pad) = label::commit_key(sid, dealers[j], lots[j] as u16, &opening);
        if !digest_at(digests, 64 * j, &digest) {
            good = false;
        }
        add_rotated(&mut out, &pad, MINUS);
    }
    if good { Ok(out) } else { Err(Abort::Opening) }
}
