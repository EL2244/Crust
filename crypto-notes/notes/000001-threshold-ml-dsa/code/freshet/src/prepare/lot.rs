//! Lots: a short vector from a seed, with its image under a pad. Also which lots are spare, and which serve a nonce.
use crate::prepare::label;
use crate::prepare::shape::{Group, SEED_LEN, Shape};
use crate::setting::{KEY_FIRST, KEY_SECOND, NONCE_FIRST};
use crate::{Abort, Digest};
use mldsa::ring::from_signed;
use nilas::commit::digest_at;
use nilas::vector::{K, L, Q_BITS, VecK, add_rotated, add_rotated_bits, enc_vector, image, put_polys};
use range_keys::share::every;
use range_keys::wire::{seed_bytes, seeds_fit};
use zeroize::Zeroize;

/// The exponent of the rotation by -1.
pub const MINUS: u16 = 256;

/// What a lot shows, and its opening.
pub struct Formed {
    /// The body.
    pub body: Vec<u8>,
    /// The digest of a key lot, or zeros.
    pub digest: Digest,
    /// The draw.
    pub drawn: label::Drawn,
}

/// Forms lot a of a dealer from its seed. It writes the first part of the vector into the rows of the slots, from
/// place at on.
pub fn form(
    group: &Group,
    shape: &Shape,
    sid: &Digest,
    dealer: u8,
    a: usize,
    seed: &[u8],
    slots: &mut [Vec<u32>],
    at: usize,
) -> Formed {
    let s = &group.setting;
    let key = a < shape.key_lots();
    let (one, two) = if key { (KEY_FIRST, KEY_SECOND) } else { (NONCE_FIRST, s.nonce_second) };
    let drawn = label::draw(sid, dealer, a, seed, &one, &two);
    for r in 0..L {
        for j in 0..256 {
            slots[r % s.slots][at + 256 * (r / s.slots) + j] = from_signed(drawn.x1[r][j]);
        }
    }
    let mut w = image(&group.basis.a, &drawn.x1, &drawn.x2);
    let mut body = Vec::new();
    let mut digest = [0; 64];
    if key {
        let mut opening = seed_bytes(&drawn.values, 0);
        let (commitment, mut sum) = label::commit(sid, dealer, a, &opening);
        opening.zeroize();
        add_rotated(&mut sum, &w, 0);
        put_polys(&mut body, &sum, K, Q_BITS);
        digest = commitment;
    } else {
        let mut sum = label::cover(sid, dealer, a, &drawn.bytes, s.bits);
        w = enc_vector(&w, s.bits);
        add_rotated_bits(&mut sum, &w, 0, s.bits);
        put_polys(&mut body, &sum, K, s.bits);
    }
    w.zeroize();
    Formed { body, digest, drawn }
}

/// What the first decision makes of a dealer's lots.
pub struct Sorted {
    /// The lot that the dealer keeps for each key.
    pub keys: Vec<usize>,
    /// The spare lots: key lots in rising order, then nonce lots in the order of the shuffle.
    pub spare: Vec<usize>,
    /// The kept nonce lots, in the order in which they serve.
    pub kept: Vec<usize>,
}

fn shuffle(draws: &[u32], all: usize) -> Vec<usize> {
    let mut order = every(all);
    for j in 0..all {
        let r = j + draws[j] as usize % (all - j);
        order.swap(j, r);
    }
    order
}

/// Sorts the lots of a dealer.
pub fn sort(group: &Group, shape: &Shape, deal: &Digest, dealer: u8) -> Sorted {
    let all = shape.kept(group) + shape.spare_nonces;
    let each = 1 + shape.spare_keys;
    let draws = label::spares(deal, dealer, shape.keys() + all);
    let order = shuffle(&draws[shape.keys()..], all);
    let mut out = Sorted { keys: Vec::new(), spare: Vec::new(), kept: Vec::new() };
    for a in 0..shape.key_lots() {
        if a % each == draws[a / each] as usize % each {
            out.keys.push(a);
        } else {
            out.spare.push(a);
        }
    }
    for j in 0..all {
        if j < shape.spare_nonces {
            out.spare.push(shape.key_lots() + order[j]);
        } else {
            out.kept.push(shape.key_lots() + order[j]);
        }
    }
    out
}

/// The sorted lots of the listed dealers, by the number of the dealer less one.
pub fn sort_all(group: &Group, shape: &Shape, deal: &Digest, dealers: &[u8]) -> Vec<Sorted> {
    let mut out = Vec::new();
    for _ in 0..group.setting.n {
        out.push(Sorted { keys: Vec::new(), spare: Vec::new(), kept: Vec::new() });
    }
    for j in 0..dealers.len() {
        out[dealers[j] as usize - 1] = sort(group, shape, deal, dealers[j]);
    }
    out
}

/// The dealer and lot at place j of nonce v. Consecutive places name distinct dealers, and no lot serves twice.
pub fn place(group: &Group, sorted: &[Sorted], passing: &[u8], v: usize, j: usize) -> (u8, usize) {
    let x = v * (group.setting.f + 1) + j;
    let dealer = passing[x % passing.len()];
    (dealer, sorted[dealer as usize - 1].kept[x / passing.len()])
}

/// Takes the pad off the sum, and then fails unless the opening holds values below q and gives the digest.
pub fn open_key(
    sid: &Digest,
    dealer: u8,
    a: usize,
    digests: &[u8],
    opening: &[u8],
    sum: &mut VecK,
) -> Result<(), Abort> {
    let (digest, pad) = label::commit(sid, dealer, a, &opening[..SEED_LEN]);
    add_rotated(sum, &pad, MINUS);
    if seeds_fit(&opening[..SEED_LEN]) && digest_at(digests, 64 * a, &digest) {
        Ok(())
    } else {
        Err(Abort::Opening)
    }
}
