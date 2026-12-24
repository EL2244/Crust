//! The oracles (specification, section 3). Each call of F, G', the MAC and a coin's stream goes through one function
//! here, so that a proof can treat each function as the ideal object that it assumes. The one-time MAC on the top
//! masks (link::eta_mac) draws its keys from F. The hashes of FIPS 204 come from mldsa, and the stream of a proof's
//! weights from nunatak.
//!
//! F is KMACXOF256 under a key, G' is cSHAKE256 under its own label with 64 bytes of output, and the MAC is
//! KMACXOF256 cut to 32 bytes. Each of the three reads the version of the rules, names its purpose, and takes an
//! injective code of its inputs (see [crate::code]). A coin's stream and the stream of weights read the version
//! through their input, which is made of values of G'.
use crate::code;
use crate::params::{COMMIT_LEN, KEY_POLYS, MASK_LOW, MASK_VALUES, MASK2_LOW, MASK2_VALUES, NONCE_LEN};
use mldsa::{Stream, Xof};
use nunatak::draw;
use nunatak::field::{Field, Gf256};
use nunatak::tags::{TAG_COLUMNS, Tag, draw_mask};

/// The version of the rules that every call reads beside its purpose, so that two versions of the code never share a
/// nonce and each has its own signature for a message (proofs/stateless-four.md, section 2).
pub const RULES: u32 = 1;

/// A key of 32 bytes: a seed, a pair key, a cookie key, or a key of one session drawn from one of them.
pub type Key = [u8; 32];
/// A view: the output of G', 64 bytes.
pub type View = [u8; 64];

/// F(key; purpose, input): a stream under a key.
pub fn prf(key: &Key, purpose: &[u8], input: &[u8]) -> Stream {
    prf_at(RULES, key, purpose, input)
}

/// F under an earlier version of the rules: stored key tags are made under the version of their dealing, and are
/// checked under it after the rules change.
pub fn prf_at(rules: u32, key: &Key, purpose: &[u8], input: &[u8]) -> Stream {
    let mut x = Xof::kmac256(key, b"nunatak-stateless/prf");
    x.absorb(&rules.to_le_bytes());
    x.absorb_string(purpose);
    x.absorb_string(input);
    x.finish_kmac_xof()
}

/// A key of one purpose, drawn from a key: the first 32 bytes of F(key; purpose, input).
pub fn derive(key: &Key, purpose: &[u8], input: &[u8]) -> Key {
    let mut out = [0u8; 32];
    prf(key, purpose, input).squeeze(&mut out);
    out
}

/// G'(purpose, input).
pub fn view(purpose: &[u8], input: &[u8]) -> View {
    view_at(RULES, purpose, input)
}

/// G' under a given version of the rules: the digest of stored keys is taken under the version that they store.
pub fn view_at(rules: u32, purpose: &[u8], input: &[u8]) -> View {
    let mut x = Xof::labelled(b"nunatak-stateless/view");
    x.absorb(&rules.to_le_bytes());
    x.absorb_string(purpose);
    x.absorb_string(input);
    x.digest64()
}

/// A stream of G' on a view, from which a proof reads a coin.
pub fn coin_stream(chain: &View) -> Stream {
    let mut x = Xof::labelled(b"nunatak-stateless/coin");
    x.absorb(chain);
    x.finish()
}

/// A MAC of 32 bytes under a key, for one purpose.
pub fn mac(key: &Key, purpose: &[u8], input: &[u8]) -> [u8; 32] {
    let mut x = Xof::kmac256(key, b"nunatak-stateless/mac");
    x.absorb(&RULES.to_le_bytes());
    x.absorb_string(purpose);
    x.absorb_string(input);
    let mut out = [0u8; 32];
    x.finish_kmac_xof().squeeze(&mut out);
    out
}

// The values that the steps of a session read, each as one function of what names it, so that a proof can treat each
// as an ideal table. The streams and their orders are those of the specification's Table 6, Algorithms 3 and 4,
// section 4.1 on key tags, and the coins of the proofs.

/// The piece of seed key for nonce nu of the message mu, from F(k_j; "nonce", kd, mu, nu): Y_j (1280 values below q),
/// then the dither u_j (1280 values below 8).
pub fn nonce_piece(key: &Key, kd: &View, mu: &[u8; 64], nu: u32) -> (Vec<u32>, Vec<u8>) {
    let mut label = Vec::new();
    code::fixed(&mut label, kd);
    code::fixed(&mut label, mu);
    code::number(&mut label, nu);
    let mut s = prf(key, b"nonce", &label);
    let mut y = vec![0u32; NONCE_LEN];
    let mut dither = vec![0u8; NONCE_LEN];
    draw::uniform(&mut s, &mut y);
    small(&mut s, 3, &mut dither);
    (y, dither)
}

/// The piece of seed key for attempt (nu, a) of the message mu, from F(k_j; "attempt", kd, mu, nu, a): the masks m_j
/// (1280 values in [-126, 125]) and m'_j (1536 in [-9, 8]), then the dither u'_j (1536 values below 16).
pub fn attempt_piece(key: &Key, kd: &View, mu: &[u8; 64], nu: u32, a: u32) -> (Vec<i32>, Vec<i32>, Vec<u8>) {
    let mut label = Vec::new();
    code::fixed(&mut label, kd);
    code::fixed(&mut label, mu);
    code::number(&mut label, nu);
    code::number(&mut label, a);
    let mut s = prf(key, b"attempt", &label);
    let mut mask = vec![0i32; NONCE_LEN];
    let mut mask2 = vec![0i32; COMMIT_LEN];
    let mut dither2 = vec![0u8; COMMIT_LEN];
    range(&mut s, MASK_LOW, MASK_VALUES, 255, &mut mask);
    range(&mut s, MASK2_LOW, MASK2_VALUES, 31, &mut mask2);
    small(&mut s, 4, &mut dither2);
    (mask, mask2, dither2)
}

/// The lasting key that seed k_P gives verifier w, from F(k_P; "tag-key", kd, w) under the version rules of the key's
/// dealing: chi (9 rows of 2816 values below q, row after row), then the 2816 masks K_{p,k} at place 256 p + k.
pub fn lasting(key: &Key, kd: &View, rules: u32, w: u32) -> (Vec<u32>, Vec<Tag>) {
    let mut label = Vec::new();
    code::fixed(&mut label, kd);
    code::number(&mut label, w);
    let mut s = prf_at(rules, key, b"tag-key", &label);
    let mut chi = vec![0u32; nunatak::params::TAG_ROWS * TAG_COLUMNS];
    draw::uniform(&mut s, &mut chi);
    let mut masks = Vec::with_capacity(KEY_POLYS * 256);
    for _ in 0..KEY_POLYS * 256 {
        masks.push(draw_mask(&mut s));
    }
    (chi, masks)
}

/// The mask K of polynomial poly of one item of a session, for verifier w: the first draw of
/// F(k_P; "tag-mask", kd, mu, item, poly, w), nine values below q.
pub fn item_mask(key: &Key, kd: &View, mu: &[u8; 64], item: &[u8], poly: u32, w: u32) -> Tag {
    let mut label = Vec::new();
    code::fixed(&mut label, kd);
    code::fixed(&mut label, mu);
    code::string(&mut label, item);
    code::number(&mut label, poly);
    code::number(&mut label, w);
    draw_mask(&mut prf(key, b"tag-mask", &label))
}

/// The point of a proof that follows a chain: the first element of GF(2^256) that is not a node among the draws of
/// the stream of G' on the chain ([coin_stream]), as 32 bytes.
pub fn coin_point(chain: &View) -> [u8; 32] {
    let point = Gf256::coin(&mut coin_stream(chain));
    let mut out = [0u8; 32];
    point.to_bytes(&mut out);
    out
}

// Two samplers on a stream: the shifted Below and Small of the specification's section 3.

/// Fills out with values of [low, low + count), each drawn by nunatak's below under mask and shifted by low.
fn range(stream: &mut Stream, low: i32, count: u32, mask: u32, out: &mut [i32]) {
    for i in 0..out.len() {
        out[i] = low + draw::below(stream, count, mask) as i32;
    }
}

/// Fills out with values below 2^bits, for bits from 1 to 8, one byte each, by the low bits of each byte.
fn small(stream: &mut Stream, bits: u32, out: &mut [u8]) {
    let mask = ((1u32 << bits) - 1) as u8;
    let mut b = [0u8; 1];
    for i in 0..out.len() {
        stream.squeeze(&mut b);
        out[i] = b[0] & mask;
    }
}
