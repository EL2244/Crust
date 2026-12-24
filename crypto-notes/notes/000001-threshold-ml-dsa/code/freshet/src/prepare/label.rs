//! Each use of the hash G in the preparation, with its label and the form of its input.
use crate::Digest;
use crate::prepare::shape::{LEAF_LEN, OPENING_LEN, SEED};
use crate::prepare::{Lasting, Seed};
use nilas::commit::{digest_from, exponents, opening_from, pad_bits, pad_mod_q, salt_from};
use nilas::draw::{self, Weights};
use nilas::hash::g;
use nilas::vector::{K, L, ShortK, ShortL, VecK};
use range_keys::hash::g_values;
use zeroize::{Zeroize, Zeroizing};

fn chain(a: &[u8], b: &[u8], c: &[u8], d: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(a.len() + b.len() + c.len() + d.len());
    out.extend_from_slice(a);
    out.extend_from_slice(b);
    out.extend_from_slice(c);
    out.extend_from_slice(d);
    out
}

/// len bytes of G on four parts. The joined input is wiped.
fn on(label: &[u8], a: &[u8], b: &[u8], c: &[u8], d: &[u8], len: usize) -> Zeroizing<Vec<u8>> {
    let mut input = chain(a, b, c, d);
    let out = Zeroizing::new(g(label, &input, len));
    input.zeroize();
    out
}

/// The dealer and the lot in three bytes.
fn lot_name(dealer: u8, a: usize) -> [u8; 3] {
    [dealer, (a >> 8) as u8, a as u8]
}

/// The seed of a party's one-time signing key.
pub fn once_seed(seed: &Seed, lasting: &Lasting, members: &Digest, party: u8) -> [u8; 32] {
    salt_from(&on(b"freshet/once", seed, lasting, members, &[party], 32), 0)
}

/// The seed of the key pair with which a party receives from a dealer.
pub fn kem_seed(seed: &Seed, lasting: &Lasting, sid: &Digest, party: u8, dealer: u8) -> [u8; 64] {
    digest_from(&on(b"freshet/kem", seed, lasting, sid, &[party, dealer], 64), 0)
}

/// The digest of an encapsulation key or of a one-time key.
pub fn key(ek: &[u8]) -> Digest {
    digest_from(&on(b"freshet/ek", ek, &[], &[], &[], 64), 0)
}

/// The name of a session.
pub fn session(group: &[u8; 96], lives: &[u8], shape: &[u8]) -> Digest {
    digest_from(&on(b"freshet/session", group, lives, shape, &[], 64), 0)
}

/// What a party signs at Join: the digests of its keys, for this session.
pub fn join(sid: &Digest, party: u8, keys: &[u8]) -> Digest {
    digest_from(&on(b"freshet/join", sid, &[party], keys, &[], 64), 0)
}

/// A dealer's randomness: bytes, and a number of values. The request enters, so that a seed that repeats gives
/// other polynomials under other weights.
pub fn dealer(
    seed: &Seed,
    lasting: &Lasting,
    sid: &Digest,
    request: &[u8],
    head: usize,
    count: usize,
) -> (Vec<u8>, Vec<u32>) {
    let mut input = chain(seed, lasting, sid, &on(b"freshet/request", request, &[], &[], &[], 64));
    let out = g_values(b"freshet/dealer", &input, head, count);
    input.zeroize();
    out
}

/// What the seed of a lot gives.
pub struct Drawn {
    /// The first part of the short vector.
    pub x1: ShortL,
    /// The second part.
    pub x2: ShortK,
    /// The opening of a nonce lot.
    pub bytes: [u8; OPENING_LEN],
    /// The opening of a key lot.
    pub values: Vec<u32>,
}

impl Drop for Drawn {
    fn drop(&mut self) {
        self.x1.zeroize();
        self.x2.zeroize();
        self.bytes.zeroize();
        self.values.zeroize();
    }
}

/// The short vector of a lot and both forms of an opening.
pub fn draw(sid: &Digest, dealer: u8, a: usize, seed: &[u8], one: &Weights, two: &Weights) -> Drawn {
    let mut input = chain(sid, &lot_name(dealer, a), seed, &[]);
    let first = draw::length(one, L);
    let end = first + draw::length(two, K);
    let (mut bytes, values) = g_values(b"freshet/draw", &input, end + OPENING_LEN, SEED);
    let mut out = Drawn { x1: [[0; 256]; L], x2: [[0; 256]; K], bytes: opening_from(&bytes, end), values };
    draw::vector(&bytes, 0, one, &mut out.x1, L);
    draw::vector(&bytes, first, two, &mut out.x2, K);
    input.zeroize();
    bytes.zeroize();
    out
}

/// Digest and pad of a key lot.
pub fn commit(sid: &Digest, dealer: u8, a: usize, opening: &[u8]) -> (Digest, VecK) {
    let mut input = chain(&lot_name(dealer, a)[1..], opening, &[], &[]);
    let out = pad_mod_q(b"freshet/commit", sid, dealer, &input);
    input.zeroize();
    out
}

/// The pad of a nonce lot, read after the first 64 bytes.
pub fn cover(sid: &Digest, dealer: u8, a: usize, opening: &[u8], bits: u32) -> VecK {
    let mut input = chain(&lot_name(dealer, a)[1..], opening, &[], &[]);
    let out = pad_bits(b"freshet/cover", sid, dealer, &input, bits).1;
    input.zeroize();
    out
}

/// The opening of a nonce lot plus the bytes that the master gives for it. The call is its own inverse.
pub fn listed(sid: &Digest, dealer: u8, a: usize, master: &[u8], opening: &[u8]) -> [u8; OPENING_LEN] {
    let mut out = opening_from(&on(b"freshet/listed", sid, &lot_name(dealer, a), master, &[], 48), 0);
    for k in 0..OPENING_LEN {
        out[k] ^= opening[k];
    }
    out
}

/// The n values that hide, or are, the points of a receiver.
pub fn stream(sid: &Digest, dealer: u8, receiver: u8, secret: &[u8; 32], n: usize) -> Vec<u32> {
    let mut input = chain(sid, &[dealer, receiver], secret, &[]);
    let out = g_values(b"freshet/stream", &input, 0, n).1;
    input.zeroize();
    out
}

/// The session, the dealer and the receiver, then the key that these two keep for echoes and columns.
pub type Link = [u8; 98];

/// The public part of a link.
pub fn pair(sid: &Digest, dealer: u8, receiver: u8) -> [u8; 66] {
    let mut out = [0; 66];
    out[..64].copy_from_slice(sid);
    out[64] = dealer;
    out[65] = receiver;
    out
}

/// The link from a dealer to a receiver.
pub fn link(sid: &Digest, dealer: u8, receiver: u8, secret: &[u8; 32]) -> Link {
    let mut out = [0; 98];
    out[..66].copy_from_slice(&pair(sid, dealer, receiver));
    out[66..].copy_from_slice(&on(b"freshet/link", sid, &[dealer, receiver], secret, &[], 32));
    out
}

/// The same form with the key for the salts of leaves. In round 3 the dealer erases all but its own.
pub fn sieve(sid: &Digest, dealer: u8, receiver: u8, secret: &[u8; 32]) -> Link {
    let mut out = [0; 98];
    out[..66].copy_from_slice(&pair(sid, dealer, receiver));
    out[66..].copy_from_slice(&on(b"freshet/sieve", sid, &[dealer, receiver], secret, &[], 32));
    out
}

/// The tag on a decision.
pub fn echo(link: &Link, decision: &Digest) -> [u8; 32] {
    salt_from(&on(b"freshet/echo", link, decision, &[], &[], 32), 0)
}

/// The salt of the leaf of lot a.
pub fn grain(sieve: &Link, a: usize) -> [u8; 32] {
    salt_from(&on(b"freshet/grain", sieve, &lot_name(0, a)[1..], &[], &[], 32), 0)
}

/// The digest of the salt and the packed points of one lot.
pub fn leaf(pair: &[u8], salted: &[u8]) -> [u8; LEAF_LEN] {
    opening_from(&on(b"freshet/leaf", pair, salted, &[], &[], 48), 0)
}

/// The tag on a covered column.
pub fn stamp(link: &Link, covered: &[u8]) -> [u8; 32] {
    salt_from(&on(b"freshet/stamp", link, covered, &[], &[], 32), 0)
}

/// The root over the leaves of all lots.
pub fn root(leaves: &[u8]) -> [u8; LEAF_LEN] {
    opening_from(&on(b"freshet/root", leaves, &[], &[], &[], 48), 0)
}

/// The n values that hide a column.
pub fn column(link: &Link, n: usize) -> Vec<u32> {
    g_values(b"freshet/column", link, 0, n).1
}

/// The digest of the digests of a dealer's key lots.
pub fn digests(list: &[u8]) -> Digest {
    digest_from(&on(b"freshet/digests", list, &[], &[], &[], 64), 0)
}

/// The digest of a dealer's bodies and listed openings.
pub fn back(back: &[u8]) -> Digest {
    digest_from(&on(b"freshet/back", back, &[], &[], &[], 64), 0)
}

/// The digest of the key that the dealer used for one receiver, given by its digest, and of the parcel.
pub fn parcel(key: &[u8], parcel: &[u8]) -> Digest {
    digest_from(&on(b"freshet/parcel", key, parcel, &[], &[], 64), 0)
}

/// The digest of a header, which the dealer signs.
pub fn header(sid: &Digest, dealer: u8, header: &[u8]) -> Digest {
    digest_from(&on(b"freshet/header", sid, &[dealer], header, &[], 64), 0)
}

/// The n weights of the degree tests, from the header without its scores.
pub fn weights(sid: &Digest, dealer: u8, front: &[u8], n: usize) -> Vec<u32> {
    g_values(b"freshet/weights", &chain(sid, &[dealer], front, &[]), 0, n).1
}

/// The n weights of the test on spares.
pub fn spot(deal: &Digest, dealer: u8, n: usize) -> Vec<u32> {
    g_values(b"freshet/spot", &chain(deal, &[dealer], &[], &[]), 0, n).1
}

/// The values that sort a dealer's lots.
pub fn spares(deal: &Digest, dealer: u8, n: usize) -> Vec<u32> {
    g_values(b"freshet/spares", &chain(deal, &[dealer], &[], &[]), 0, n).1
}

/// The first decision: the salt, the counted dealers and the digests of their headers.
pub fn deal(sid: &Digest, request: &[u8], headers: &[u8]) -> Digest {
    digest_from(&on(b"freshet/deal", sid, request, headers, &[], 64), 0)
}

/// The second decision, on the coordinator's message.
pub fn plan(deal: &Digest, request: &[u8]) -> Digest {
    digest_from(&on(b"freshet/plan", deal, request, &[], &[], 64), 0)
}

/// The rotations of the n lots of nonce v.
pub fn spins(plan: &Digest, v: usize, n: usize) -> Vec<u16> {
    exponents(b"freshet/spins", &chain(plan, &(v as u32).to_be_bytes(), &[], &[]), n)
}

/// Private values of the coordinator or of a party, for decoding and for orders.
pub fn coins(seed: &[u8], n: usize) -> Vec<u32> {
    g_values(b"freshet/coins", seed, 0, n).1
}
