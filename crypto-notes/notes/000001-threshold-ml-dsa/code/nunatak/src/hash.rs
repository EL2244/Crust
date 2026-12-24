//! The oracles. Each hash, PRF and hash-based MAC that a run adds to FIPS 204 and ML-KEM goes through one
//! function here, so that the tie to Lean can leave this file opaque and a game can treat each as ideal. The
//! digest of a stored share is in store.rs, and tr, mu, the commitment hash, challenge and ExpandA in mldsa.
use crate::params::{COMMIT_LEN, MASK_LOW, MASK_VALUES, MASK2_LOW, MASK2_VALUES, NONCE_LEN, Q, TAG_ROWS};
use mldsa::{Stream, Xof};
use zeroize::Zeroize;

/// A key that two parties share: the pair key of a piece, or a key drawn from it for one purpose.
pub type Key = [u8; 32];
/// The name of a batch or of a key generation, SHA3-512 of its request.
pub type Sid = [u8; 64];

/// F(K_J; sid, label, number): the stream of seed J for one purpose, by KMACXOF256 under the pair key.
pub fn stream(key: &Key, sid: &Sid, label: &[u8], number: u32) -> Stream {
    let mut x = Xof::kmac256(key, b"nunatak/prf");
    x.absorb(sid);
    x.absorb_number(label.len() as u64);
    x.absorb(label);
    x.absorb(&number.to_le_bytes());
    x.finish_kmac_xof()
}

/// The name of a batch or key generation: SHA3-512 of its request. Key generation also names the pad of each link
/// message by SHA3-512 of sid and the message's tag, and forms the digest of a run and the digest that closes a
/// party's part of a split by SHA3-512 under other labels.
pub fn sid(request: &[u8]) -> Sid {
    Xof::sha3_512().with(request).digest64()
}

/// The name under which a signer pads its next body in a batch: SHA3-512 of the batch's name and of the transcript
/// that both signers hold before that body, so that a signer that has seen another body pads with another stream.
pub fn pad_name(sid: &Sid, transcript: &[u8]) -> Sid {
    Xof::sha3_512().with(sid).with(transcript).digest64()
}

/// H': the stream from which a proof under Fiat-Shamir draws what follows a chain of digests: the weights after g_0,
/// and a point after each later digest.
pub fn coin(sid: &Sid, chain: &[u8]) -> Stream {
    Xof::labelled(b"nunatak/coin").with(sid).with(chain).finish()
}

/// The generator of the weights of a proof's relations, on the seed that the first coin gives.
pub fn weights(seed: &[u8; 32]) -> Stream {
    Xof::labelled(b"nunatak/weights").with(seed).finish()
}

/// g_i: the digest of the values of one level of the dealer's proof, under the second evaluator's salt. Key generation
/// also takes it, with a label at the head of the data, for the echo, the piece hash and a signer's digest of the
/// dealing, a signer's salt and the seed of a split. Under a secret key it serves as a PRF there, and the hedge of a split
/// under a known seed needs it as a random oracle.
pub fn digest(salt: &Key, data: &[u8]) -> [u8; 64] {
    let mut out = [0; 64];
    let mut stream = Xof::kmac256(salt, b"nunatak/digest").with(data).finish_kmac_xof();
    stream.squeeze(&mut out);
    out
}

/// A MAC of 32 bytes, for one purpose. One key may serve many calls: in a batch one key covers every body of the
/// exchange, and in signing every message on the batch's attempts. In key generation it goes in clear on a plain
/// body, so it serves as a PRF there.
pub fn mac(key: &Key, label: &[u8], data: &[u8]) -> [u8; 32] {
    let mut out = [0; 32];
    let mut x = Xof::kmac256(key, b"nunatak/mac");
    x.absorb_number(label.len() as u64);
    x.absorb(label);
    x.absorb(data);
    let mut stream = x.finish_kmac_xof();
    stream.squeeze(&mut out);
    out
}

/// The hedged nonce n_J of a batch request: the first 32 bytes of cSHAKE256 under "nunatak/hedge" over the caller's
/// fresh seed, its clock (8 bytes, little endian) and 32 bytes of F(K_own; 0^64, "nunatak/nonce-hedge", 0), so that a
/// repeated seed alone does not repeat n_J.
pub fn hedge(seed: &[u8; 32], clock: u64, key: &Key) -> [u8; 32] {
    let mut mixed = [0u8; 32];
    stream(key, &[0u8; 64], b"nunatak/nonce-hedge", 0).squeeze(&mut mixed);
    let out = Xof::labelled(b"nunatak/hedge").with(seed).with(&clock.to_le_bytes()).with(&mixed).digest32();
    mixed.zeroize();
    out
}

/// The coins of an encapsulation in key generation: the first 32 bytes of cSHAKE256 under "nunatak/kem-coins" over the
/// party's own coins for the peer and the peer's encapsulation key, so that a seed that serves two runs gives other
/// coins for another key.
pub fn coins(own: &[u8; 32], ek: &[u8]) -> [u8; 32] {
    Xof::labelled(b"nunatak/kem-coins").with(own).with(ek).digest32()
}

// The values that signing reads, each as one function of a pair key, the batch's name and a number, so that the tie
// can treat each as an ideal table. The streams and orders are those of the specification, sections 3 and 6.

/// A nonce's piece: Y_J (1280 values below q) and the dither u_J (1280 values below 8).
pub fn nonce_piece(key: &Key, sid: &Sid, number: u32) -> (Vec<u32>, Vec<u8>) {
    let mut s = stream(key, sid, b"nunatak/nonce", number);
    let (mut y, mut dither) = (vec![0u32; NONCE_LEN], vec![0u8; NONCE_LEN]);
    uniform(&mut s, &mut y);
    small(&mut s, 3, &mut dither);
    (y, dither)
}

/// An attempt's piece: the masks m_J (1280 values in [-171, 170]) and m'_J (1536 in [-9, 8]), and the dither u'_J
/// (1536 values below 16).
pub fn attempt_piece(key: &Key, sid: &Sid, number: u32) -> (Vec<i32>, Vec<i32>, Vec<u8>) {
    let mut s = stream(key, sid, b"nunatak/attempt", number);
    let (mut mask, mut mask2, mut dither2) =
        (vec![0i32; NONCE_LEN], vec![0i32; COMMIT_LEN], vec![0u8; COMMIT_LEN]);
    range(&mut s, MASK_LOW, MASK_VALUES, 511, &mut mask);
    range(&mut s, MASK2_LOW, MASK2_VALUES, 31, &mut mask2);
    small(&mut s, 4, &mut dither2);
    (mask, mask2, dither2)
}

/// An attempt's eta_J (1536 values below 16), for pieces A and B.
pub fn eta(key: &Key, sid: &Sid, number: u32) -> Vec<u8> {
    let mut s = stream(key, sid, b"nunatak/eta", number);
    let mut out = vec![0u8; COMMIT_LEN];
    small(&mut s, 4, &mut out);
    out
}

/// The key (Delta, beta) of the tag on an attempt's eta, as two elements of GF(2^256) in 32 bytes each.
pub fn eta_key(key: &Key, sid: &Sid, number: u32) -> ([u8; 32], [u8; 32]) {
    let mut s = stream(key, sid, b"nunatak/eta-key", number);
    let (mut delta, mut beta) = ([0u8; 32], [0u8; 32]);
    s.squeeze(&mut delta);
    s.squeeze(&mut beta);
    (delta, beta)
}

/// The masks (K, K') of an attempt's two vector tags, nine values below q each.
pub fn tag_masks(key: &Key, sid: &Sid, number: u32) -> ([u32; TAG_ROWS], [u32; TAG_ROWS]) {
    let mut s = stream(key, sid, b"nunatak/tag-masks", number);
    let (mut mask, mut mask2) = ([0u32; TAG_ROWS], [0u32; TAG_ROWS]);
    uniform(&mut s, &mut mask);
    uniform(&mut s, &mut mask2);
    (mask, mask2)
}

/// The batch's chi: nine rows of 2816 values below q, row after row.
pub fn chi(key: &Key, sid: &Sid) -> Vec<u32> {
    let mut s = stream(key, sid, b"nunatak/chi", 0);
    let mut out = vec![0u32; TAG_ROWS * (NONCE_LEN + COMMIT_LEN)];
    uniform(&mut s, &mut out);
    out
}

/// The batch's 256 masks K_k of the key tags, K_0 first, nine values below q each.
pub fn key_masks(key: &Key, sid: &Sid) -> Vec<[u32; TAG_ROWS]> {
    let mut s = stream(key, sid, b"nunatak/key-masks", 0);
    let mut out = vec![[0u32; TAG_ROWS]; 256];
    for k in 0..256 {
        uniform(&mut s, &mut out[k]);
    }
    out
}

/// The batch's key of the signers' MACs in signing, from seed C.
pub fn online_mac_key(key: &Key, sid: &Sid) -> Key {
    let mut out = [0u8; 32];
    stream(key, sid, b"nunatak/online-mac", 0).squeeze(&mut out);
    out
}

// Samplers on a stream. All but small keep values by rejection, as the samplers of FIPS 204 do: time shows only how
// many candidates were refused, which says nothing of the values kept. They stand here, beside the streams, so that
// the code that calls them has no loop that may not end.

/// A value below q, from 23 bits of three bytes.
pub fn below_q(stream: &mut Stream) -> u32 {
    let mut z = Q;
    while ct::open(z >= Q) {
        let mut b = [0u8; 3];
        stream.squeeze(&mut b);
        z = b[0] as u32 | (b[1] as u32) << 8 | ((b[2] & 127) as u32) << 16;
    }
    z
}

/// Fills out with values below q.
pub fn uniform(stream: &mut Stream, out: &mut [u32]) {
    for i in 0..out.len() {
        out[i] = below_q(stream);
    }
}

/// A value below bound, from the bits of two bytes under mask. The mask is one less than a power of two, and at
/// least bound - 1.
pub fn below(stream: &mut Stream, bound: u32, mask: u32) -> u32 {
    let mut z = bound;
    while ct::open(z >= bound) {
        let mut b = [0u8; 2];
        stream.squeeze(&mut b);
        z = (b[0] as u32 | (b[1] as u32) << 8) & mask;
    }
    z
}

/// Fills out with values of [low, low + count), each drawn as [below] under mask and shifted by low.
pub fn range(stream: &mut Stream, low: i32, count: u32, mask: u32, out: &mut [i32]) {
    for i in 0..out.len() {
        out[i] = low + below(stream, count, mask) as i32;
    }
}

/// Fills out with values below 2^bits, for bits from 1 to 8, one byte each.
pub fn small(stream: &mut Stream, bits: u32, out: &mut [u8]) {
    let mask = ((1u32 << bits) - 1) as u8;
    let mut b = [0u8; 1];
    for i in 0..out.len() {
        stream.squeeze(&mut b);
        out[i] = b[0] & mask;
    }
}

/// A coin of GF(2^256) as four words (bit i of the 32 bytes, little endian, is the coefficient of x^i), drawn again
/// while it is a node: an element whose bits above the lowest 16 are all zero.
pub fn coin_words(stream: &mut Stream) -> [u64; 4] {
    let mut a = four_words(stream);
    while ct::open(((a[1] | a[2] | a[3]) == 0) & (a[0] < 1 << 16)) {
        a = four_words(stream);
    }
    a
}

/// 32 bytes of a stream as four little-endian words.
fn four_words(stream: &mut Stream) -> [u64; 4] {
    let mut b = [0u8; 32];
    stream.squeeze(&mut b);
    let mut a = [0u64; 4];
    for i in 0..4 {
        let mut w = [0u8; 8];
        w.copy_from_slice(&b[8 * i..8 * i + 8]);
        a[i] = u64::from_le_bytes(w);
    }
    a
}

/// A coin of Z_q[x]/(x^11 - 2) as its 11 coefficients, each a value below q, drawn again while it is a node: a
/// constant below 2^16.
pub fn coin_residues(stream: &mut Stream) -> [u32; 11] {
    let mut c = eleven_residues(stream);
    while ct::open(is_constant_node(&c)) {
        c = eleven_residues(stream);
    }
    c
}

/// 11 values below q.
fn eleven_residues(stream: &mut Stream) -> [u32; 11] {
    let mut c = [0u32; 11];
    for i in 0..11 {
        c[i] = below_q(stream);
    }
    c
}

/// Whether 11 coefficients are a constant below 2^16.
fn is_constant_node(c: &[u32; 11]) -> bool {
    let mut high = 0;
    for i in 1..11 {
        high |= c[i];
    }
    (high == 0) & (c[0] < 1 << 16)
}

// The oracles of the proofs' coins as functions that return values, so that the tie can answer a call from a table.

/// The first count weights of GF(2^256) from a hidden coin's seed: 32 bytes each of the generator's stream.
pub fn weight_words(seed: &[u8; 32], count: usize) -> Vec<[u64; 4]> {
    let mut s = weights(seed);
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(four_words(&mut s));
    }
    out
}

/// The first count weights of GF(2^256) from the oracle's own stream H'(sid, g_0).
pub fn oracle_words(sid: &Sid, first: &[u8; 64], count: usize) -> Vec<[u64; 4]> {
    let mut s = coin(sid, first);
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(four_words(&mut s));
    }
    out
}

/// The first count weights of Z_q[x]/(x^11 - 2) from a hidden coin's seed, 11 values below q each.
pub fn weight_residues(seed: &[u8; 32], count: usize) -> Vec<[u32; 11]> {
    let mut s = weights(seed);
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(eleven_residues(&mut s));
    }
    out
}

/// The first count weights of Z_q[x]/(x^11 - 2) from the oracle's own stream H'(sid, g_0).
pub fn oracle_residues(sid: &Sid, first: &[u8; 64], count: usize) -> Vec<[u32; 11]> {
    let mut s = coin(sid, first);
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(eleven_residues(&mut s));
    }
    out
}

/// The first 32 bytes of H'(sid, g_0), which a chain takes before its next digest.
pub fn coin_head(sid: &Sid, first: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    coin(sid, first).squeeze(&mut out);
    out
}

/// A point of GF(2^256) that follows a chain's input, drawn again while it is a node.
pub fn point_words(sid: &Sid, input: &[u8]) -> [u64; 4] {
    coin_words(&mut coin(sid, input))
}

/// A point of Z_q[x]/(x^11 - 2) that follows a chain's input, drawn again while it is a node.
pub fn point_residues(sid: &Sid, input: &[u8]) -> [u32; 11] {
    coin_residues(&mut coin(sid, input))
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_point_with_two_equal_or_one_early_high_coefficient_is_no_node() {
        let with =
            |first: u32, second: u32| super::is_constant_node(&[3, first, second, 0, 0, 0, 0, 0, 0, 0, 0]);
        assert!(with(0, 0) && !with(7, 7) && !with(7, 0));
    }
}
