//! The oracles and pseudorandom functions that key generation adds to those of its engine, in the forms of
//! graupel::hash: cSHAKE256 under the label and KMACXOF256 under a key, each on encoded parts.
//! The last six functions give the answers as the protocol reads them. Only they and tests read the streams.
use graupel::hash::{Digest, below, uniform_half};
use graupel::sharing;
use graupel::wire::Parts;
use graupel_fhe::opening::Words;
use mldsa::{Stream, Xof};
use moulin_core::field::{Fp, P};
use zeroize::Zeroizing;

/// The labels of all inputs.
pub mod label {
    #![allow(missing_docs)]
    pub const PROJECTION: &[u8] = b"graupel/keygen/projection";
    pub const CLAIM: &[u8] = b"graupel/keygen/claim";
    pub const FORMS: &[u8] = b"graupel/keygen/forms";
    pub const PAIR: &[u8] = b"graupel/keygen/pair";
    pub const POINT: &[u8] = b"graupel/keygen/point";
    pub const ENCRYPT: &[u8] = b"graupel/keygen/encrypt";
    /// The shares of zero of rounds 23 to 29, after the prefix that the engine puts before each of its labels.
    pub const LATE: &str = "graupel/keygen/late";
}

fn number(x: usize) -> [u8; 2] {
    (x as u16).to_le_bytes()
}

/// The stream of this label and number under a coin, whose values enter in eight bytes each.
pub fn coin_stream(label: &[u8], sid: &Digest, coin: &[Fp], n: usize) -> Stream {
    let mut bytes = Vec::with_capacity(8 * coin.len());
    for k in 0..coin.len() {
        bytes.extend_from_slice(&coin[k].value().to_le_bytes());
    }
    Xof::labelled(label).with(Parts::new().with(sid).with(&bytes).with(&number(n)).bytes()).finish()
}

/// One half of a pair key: under the secret of the capsule that party a sent to party b, on the committee and both
/// capsules, the lower party's first.
pub fn pair_key_part(
    secret: &[u8],
    a: usize,
    b: usize,
    committee: &Digest,
    low: &[u8],
    high: &[u8],
) -> Stream {
    let parts = Parts::new().with(&number(a)).with(&number(b)).with(committee).with(low).with(high);
    Xof::kmac256(secret, label::PAIR).with(parts.bytes()).finish_kmac_xof()
}

/// The stream of a dealt point, or of the pad on one, from an uploader to a party, under their key.
pub fn dealt(label: &[u8], key: &[u8], sid: &Digest, from: usize, to: usize, digest: &Digest) -> Stream {
    let parts = Parts::new().with(sid).with(&number(from)).with(&number(to)).with(digest);
    Xof::kmac256(key, label).with(parts.bytes()).finish_kmac_xof()
}

/// Row k of the matrix Pi under the coin omega_2, as this many bytes.
pub fn projection_row(sid: &Digest, coin: &[Fp], k: usize, bytes: usize) -> Vec<u8> {
    let mut row = vec![0; bytes];
    coin_stream(label::PROJECTION, sid, coin, k).squeeze(&mut row);
    row
}

/// The count values below a prime that claim c draws under the coin omega_3.
pub fn claim_weights(sid: &Digest, coin: &[Fp], c: usize, count: usize, p: u64) -> Zeroizing<Vec<u64>> {
    below(coin_stream(label::CLAIM, sid, coin, c), count, p)
}

/// The count values below P that weigh the forms under the coin omega_4.
pub fn form_weights(sid: &Digest, coin: &[Fp], count: usize) -> Zeroizing<Vec<u64>> {
    below(coin_stream(label::FORMS, sid, coin, 0), count, P)
}

/// The first 32 bytes of pair_key_part.
pub fn pair_key_half(
    secret: &[u8],
    a: usize,
    b: usize,
    committee: &Digest,
    low: &[u8],
    high: &[u8],
) -> Zeroizing<[u8; 32]> {
    let mut half = Zeroizing::new([0; 32]);
    pair_key_part(secret, a, b, committee, low, high).squeeze(&mut half[..]);
    half
}

/// The count values modulo Q of a dealt point, or of the pad on one.
pub fn point(
    label: &[u8],
    key: &[u8],
    sid: &Digest,
    from: usize,
    to: usize,
    digest: &Digest,
    count: usize,
) -> Words {
    sharing::draw(count, &mut dealt(label, key, sid, from, to, digest))
}

/// The limb at the prime p of the half c1 of a row, from the table's seed and the row's kind and number.
pub fn half(seed: &[u8], kind: &[u8], number: usize, p: u64, count: usize) -> Zeroizing<Vec<u64>> {
    uniform_half(seed, kind, number, p, count)
}
