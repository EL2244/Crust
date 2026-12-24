//! Each use of the hash G, with its label and the form of its input.
use crate::hash::g_values;
use crate::shape::{SEED, SEED_LEN};
use crate::{Digest, Lasting, Salt, Seed};
use nilas::commit::{digest_from, pad_bits, pad_mod_q, salt_from};
use nilas::draw::{self, Weights};
use nilas::hash::g;
use nilas::vector::{K, L, ShortK, ShortL, VecK};
use zeroize::Zeroize;

/// Label of the seed of the matrix.
pub const RHO: [u8; 14] = *b"range-keys/rho";
/// Label of the hash of a member list.
pub const LIST: [u8; 15] = *b"range-keys/list";
const COMMIT: [u8; 17] = *b"range-keys/commit";

fn digest(label: &[u8], input: &[u8]) -> Digest {
    let mut bytes = g(label, input, 64);
    let out = digest_from(&bytes, 0);
    bytes.zeroize();
    out
}

/// 32 bytes from a secret input, which is wiped.
#[inline(never)]
fn secret_32(label: &[u8], mut input: Vec<u8>) -> [u8; 32] {
    let mut bytes = g(label, &input, 32);
    let out = salt_from(&bytes, 0);
    input.zeroize();
    bytes.zeroize();
    out
}

fn chain(a: &[u8], b: &[u8], c: &[u8], d: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(a.len() + b.len() + c.len() + d.len());
    out.extend_from_slice(a);
    out.extend_from_slice(b);
    out.extend_from_slice(c);
    out.extend_from_slice(d);
    out
}

/// The seed of a party's one-time signing key.
pub fn once_seed(seed: &Seed, lasting: &Lasting, list: &Digest, party: u8) -> Vec<u8> {
    let mut input = chain(seed, lasting, list, &[party]);
    let out = g(b"range-keys/once", &input, 32);
    input.zeroize();
    out
}

/// The seed of the key pair with which a party receives from a dealer.
pub fn kem_seed(seed: &Seed, lasting: &Lasting, sid: &Digest, party: u8, dealer: u8) -> [u8; 64] {
    let mut input = chain(seed, lasting, sid, &[party, dealer]);
    let out = digest(b"range-keys/kem", &input);
    input.zeroize();
    out
}

/// The digest of an encapsulation key or of a one-time key.
pub fn key(ek: &[u8]) -> Digest {
    digest(b"range-keys/ek", ek)
}

/// What a party signs at Join: the digests of its keys, for this session.
pub fn join(sid: &Digest, party: u8, keys: &[u8]) -> Digest {
    digest(b"range-keys/join", &chain(sid, &[party], keys, &[]))
}

/// The name of a session. group is the seed of the matrix and the hash of the list, and rule names the build.
pub fn session(group: &[u8; 96], rule: &[u8], shape: &[u8], lives: &[u8], terms: &[u8]) -> Digest {
    digest(b"range-keys/session", &chain(&chain(group, rule, &[], &[]), shape, lives, terms))
}

/// A dealer's randomness: 32 bytes for each of n parties, and a number of values. The request enters, so that a seed
/// that returns under another request deals another row.
pub fn dealer(
    seed: &Seed,
    lasting: &Lasting,
    sid: &Digest,
    dealer: u8,
    request: &[u8],
    n: usize,
    count: usize,
) -> (Vec<u8>, Vec<u32>) {
    let mut input = chain(seed, lasting, sid, &chain(&[dealer], request, &[], &[]));
    let out = g_values(b"range-keys/dealer", &input, 32 * n, count);
    input.zeroize();
    out
}

/// The opening and the short vector of a lot.
pub fn draw(
    sid: &Digest,
    dealer: u8,
    lot: u16,
    seed: &[u8; SEED_LEN],
    one: &Weights,
    two: &Weights,
) -> (Vec<u32>, ShortL, ShortK) {
    let mut input = chain(sid, &[dealer], &lot.to_le_bytes(), seed);
    let first = draw::length(one, L);
    let (mut bytes, opening) = g_values(b"range-keys/draw", &input, first + draw::length(two, K), SEED);
    let mut x1 = [[0; 256]; L];
    let mut x2 = [[0; 256]; K];
    draw::vector(&bytes, 0, one, &mut x1, L);
    draw::vector(&bytes, first, two, &mut x2, K);
    input.zeroize();
    bytes.zeroize();
    (opening, x1, x2)
}

/// Digest and pad of a key lot.
pub fn commit_key(sid: &Digest, dealer: u8, lot: u16, opening: &[u8; SEED_LEN]) -> (Digest, VecK) {
    let mut input = chain(&lot.to_le_bytes(), opening, &[], &[]);
    let out = pad_mod_q(&COMMIT, sid, dealer, &input);
    input.zeroize();
    out
}

/// Digest and pad of a nonce lot.
pub fn commit_nonce(
    sid: &Digest,
    dealer: u8,
    lot: u16,
    opening: &[u8; SEED_LEN],
    bits: u32,
) -> (Digest, VecK) {
    let mut input = chain(&lot.to_le_bytes(), opening, &[], &[]);
    let out = pad_bits(&COMMIT, sid, dealer, &input, bits);
    input.zeroize();
    out
}

/// The n values that hide, or are, the points of a receiver.
pub fn stream(sid: &Digest, dealer: u8, receiver: u8, secret: &[u8; 32], n: usize) -> Vec<u32> {
    let mut input = chain(sid, &[dealer, receiver], secret, &[]);
    let (_, values) = g_values(b"range-keys/stream", &input, 0, n);
    input.zeroize();
    values
}

/// The key of the tags from a dealer to a receiver.
pub fn tag_key(sid: &Digest, dealer: u8, receiver: u8, secret: &[u8; 32]) -> [u8; 32] {
    secret_32(b"range-keys/tagkey", chain(sid, &[dealer, receiver], secret, &[]))
}

/// The tag on a decision.
#[inline(never)]
pub fn tag(key: &[u8; 32], sender: u8, receiver: u8, decision: &Digest) -> Vec<u8> {
    let mut input = chain(key, &[sender, receiver], decision, &[]);
    let out = g(b"range-keys/tag", &input, 32);
    input.zeroize();
    out
}

/// The digest of a dealer's list of digests.
pub fn digests(list: &[u8]) -> Digest {
    digest(b"range-keys/digests", list)
}

/// The digest of a dealer's bodies.
pub fn bodies(bodies: &[u8]) -> Digest {
    digest(b"range-keys/bodies", bodies)
}

/// The digest of the key that the dealer used for one receiver, given by its digest, and of the parcel.
pub fn leaf(key: &[u8], parcel: &[u8]) -> Digest {
    digest(b"range-keys/leaf", &chain(key, parcel, &[], &[]))
}

/// The digest of a header without its scores.
pub fn core(sid: &Digest, dealer: u8, front: &[u8]) -> Digest {
    digest(b"range-keys/core", &chain(sid, &[dealer], front, &[]))
}

/// The digest of a header, which the dealer signs.
pub fn header(sid: &Digest, dealer: u8, header: &[u8]) -> Digest {
    digest(b"range-keys/header", &chain(sid, &[dealer], header, &[]))
}

/// The n weights of the degree test.
pub fn weights(core: &Digest, n: usize) -> Vec<u32> {
    g_values(b"range-keys/weights", core, 0, n).1
}

/// The n weights of the test on spares.
pub fn spot(deal: &Digest, dealer: u8, n: usize) -> Vec<u32> {
    g_values(b"range-keys/spot", &chain(deal, &[dealer], &[], &[]), 0, n).1
}

/// The values that sort a dealer's lots.
pub fn spares(deal: &Digest, dealer: u8, n: usize) -> Vec<u32> {
    g_values(b"range-keys/spares", &chain(deal, &[dealer], &[], &[]), 0, n).1
}

/// The first decision: the salt, the counted dealers and the digests of their headers.
pub fn deal(sid: &Digest, salt: &Salt, dealers: &[u8], headers: &[u8]) -> Digest {
    digest(b"range-keys/deal", &chain(sid, salt, dealers, headers))
}

/// The second decision, on the coordinator's message.
pub fn plan(deal: &Digest, message: &[u8]) -> Digest {
    digest(b"range-keys/plan", &chain(deal, message, &[], &[]))
}

/// A request: the message representative, then the index and the sum.
pub fn request(plan: &Digest, mu: &[u8; 64], message: &[u8]) -> Digest {
    digest(b"range-keys/request", &chain(plan, mu, message, &[]))
}

/// The mark that fixes the sum of a nonce's bodies.
pub fn mark(sum: &[u8]) -> [u8; 32] {
    salt_from(&g(b"range-keys/mark", sum, 32), 0)
}

/// The digest of the digests of a nonce's lots.
pub fn group(digests: &[u8]) -> Digest {
    digest(b"range-keys/group", digests)
}

/// The coordinator's own values, for decoding and for its choice of key dealers.
pub fn coordinator(seed: &Seed, n: usize) -> Vec<u32> {
    g_values(b"range-keys/coordinator", seed, 0, n).1
}
