//! Tags of the dealer (the specification's section 6, the dealer's tags).
//!
//! A vector tag authenticates a pair (x, x') of vectors mod q, where x has the 1280 values of a response psi and x'
//! the 1536 values of a response psi'. The verifier holds a key chi, 9 rows of 2816 values mod q (columns 0 to 1279
//! for x, 1280 to 2815 for x'), and a mask K of 9 values. The prover holds chi(x, x') + K, where chi(x, x') is the
//! product of chi with x followed by x'. The map is linear, so the dealer's tags on a nonce, on a commitment and on
//! the key add up to a tag on a response: with key tags U_k = chi(8 X^k s1, -16 X^k s2) + K_k for k < 256, the sum
//! of c_k U_k over the coefficients of a challenge c is chi(8 c s1, -16 c s2) + sum c_k K_k. A false value passes
//! with chance q^-9 at the first try, since the verifier's key is unknown to the prover.
//!
//! A one-time MAC over GF(2^256) authenticates a field element x as Delta x + beta. The polynomial tag on an eta
//! reads its 768 bytes (1536 values below 16, two to a byte, low nibble first) as 24 blocks x_1 to x_24 of 32 bytes
//! and is beta + sum x_j Delta^j. A false eta passes with chance at most 24 / 2^256.
//!
//! A tag of 9 values below q travels as 27 bytes, three little-endian bytes a value.
use crate::field::Field;
use crate::params::{COMMIT_LEN, NONCE_LEN, Q, TAG_ROWS};
use mldsa::Stream;
use mldsa::ring::{Poly, add, intt, mul, ntt, reduce, sub};
use zeroize::Zeroize;

/// The field of the one-time MACs, GF(2^256).
pub use crate::field::Gf256;

/// Columns of a key for vector tags: a psi, then a psi'.
pub const TAG_COLUMNS: usize = NONCE_LEN + COMMIT_LEN;
/// Bytes of an encoded vector tag.
pub const TAG_BYTES: usize = 3 * TAG_ROWS;
/// Key tags, one for each power X^k of R_q.
pub const KEY_TAGS: usize = 256;
/// Polynomials of a piece of the key: 5 of s1, then 6 of s2.
const BLOCKS: usize = (NONCE_LEN + COMMIT_LEN) / 256;

/// A vector tag, or a mask: 9 values mod q.
pub type Tag = [u32; TAG_ROWS];

/// A key chi for vector tags: 9 rows of 2816 values mod q, row after row.
pub struct Chi {
    values: Vec<u32>,
}

impl Drop for Chi {
    fn drop(&mut self) {
        self.values.zeroize();
    }
}

impl Chi {
    /// The batch's chi under a pair key (hash::chi).
    pub fn of(key: &crate::hash::Key, sid: &crate::hash::Sid) -> Chi {
        Chi { values: crate::hash::chi(key, sid) }
    }

    /// A key from its values, 9 rows of 2816 values below q, row after row, as an oracle of a crate that uses this
    /// one drew them.
    pub fn from_values(values: Vec<u32>) -> Chi {
        Chi { values }
    }

    /// Draws a key from a stream, row after row, with draw::uniform, for a crate with streams of its own.
    pub fn draw(stream: &mut Stream) -> Chi {
        let mut values = vec![0; TAG_ROWS * TAG_COLUMNS];
        crate::draw::uniform(stream, &mut values);
        Chi { values }
    }

    /// chi(x, x'), for x of 1280 values and x' of 1536 values, all below q.
    pub fn apply(&self, x: &[u32], x2: &[u32]) -> Tag {
        let mut t = [0; TAG_ROWS];
        for r in 0..TAG_ROWS {
            let row = r * TAG_COLUMNS;
            t[r] =
                add(dot(&self.values, row, x, NONCE_LEN), dot(&self.values, row + NONCE_LEN, x2, COMMIT_LEN));
        }
        t
    }
}

/// The sum of a[from + i] x[i] for i < n, mod q. Sixteen products and a reduced value stay below 2^51, so a
/// reduction after each sixteen keeps the sum below 2^52.
fn dot(a: &[u32], from: usize, x: &[u32], n: usize) -> u32 {
    let mut sum: u64 = 0;
    for i in 0..n {
        sum = sum.wrapping_add((a[from + i] as u64).wrapping_mul(x[i] as u64));
        if i % 16 == 15 {
            sum = reduce(sum) as u64;
        }
    }
    reduce(sum)
}

/// Draws a mask of 9 values, for a crate with streams of its own.
pub fn draw_mask(stream: &mut Stream) -> Tag {
    let mut t = [0; TAG_ROWS];
    crate::draw::uniform(stream, &mut t);
    t
}

/// The batch's 256 masks K_k of the key tags under a pair key (hash::key_masks).
pub fn key_masks(key: &crate::hash::Key, sid: &crate::hash::Sid) -> Vec<Tag> {
    crate::hash::key_masks(key, sid)
}

/// The masks (K, K') of attempt t's two vector tags under a pair key (hash::tag_masks).
pub fn tag_masks(key: &crate::hash::Key, sid: &crate::hash::Sid, t: u32) -> (Tag, Tag) {
    crate::hash::tag_masks(key, sid, t)
}

/// The dealer's key tags U_k = chi(8 X^k s1, -16 X^k s2) + K_k for k < 256, on a piece s1 (1280 values mod q) and s2
/// (1536), where X^k s shifts each polynomial of s in R_q.
///
/// Row r of chi(8 X^k s1, -16 X^k s2) is a sum of inner products <a, X^k s> of a block a of 256 values of the row with
/// one polynomial s. With the adjoint a* (a*_0 = a_0, a*_j = -a_(256 - j)), <a, b> is coefficient 0 of a* b in R_q,
/// so <a, X^k s> is coefficient 0 of P = a* s for k = 0, and -P_(256 - k) for k > 0. One product by the NTT for each
/// block thus gives all 256 shifts.
pub fn key_tags(chi: &Chi, masks: &[Tag], s1: &[u32], s2: &[u32]) -> Vec<Tag> {
    let mut piece = [[0; 256]; BLOCKS];
    transform(s1, 8, &mut piece, 0, NONCE_LEN / 256);
    transform(s2, Q - 16, &mut piece, NONCE_LEN / 256, COMMIT_LEN / 256);
    let mut tags = vec![[0; TAG_ROWS]; KEY_TAGS];
    for r in 0..TAG_ROWS {
        let mut p = correlation(chi, r, &piece);
        tags[0][r] = add(p[0], masks[0][r]);
        for k in 1..KEY_TAGS {
            // Q - p lies in [1, Q]; add reduces it. (sub(0, p) compiles to a test of p against zero.)
            tags[k][r] = add(Q.wrapping_sub(p[256 - k]), masks[k][r]);
        }
        p.zeroize();
    }
    piece.zeroize();
    tags
}

/// Writes the transforms of factor times each of the count polynomials of s into out, from place first.
fn transform(s: &[u32], factor: u32, out: &mut [Poly; BLOCKS], first: usize, count: usize) {
    for p in 0..count {
        for j in 0..256 {
            out[first + p][j] = mul(factor, s[256 * p + j]);
        }
        ntt(&mut out[first + p]);
    }
}

/// The sum over the blocks of row r of chi of the adjoint of the block times the piece's polynomial, in R_q. The sum
/// of eleven products of transforms stays below 2^50, so one reduction serves.
fn correlation(chi: &Chi, r: usize, piece: &[Poly; BLOCKS]) -> Poly {
    let mut sum = [0u64; 256];
    for b in 0..BLOCKS {
        let mut a = adjoint(&chi.values, r * TAG_COLUMNS + 256 * b);
        ntt(&mut a);
        for j in 0..256 {
            sum[j] = sum[j].wrapping_add((a[j] as u64).wrapping_mul(piece[b][j] as u64));
        }
        a.zeroize();
    }
    let mut out = [0; 256];
    for j in 0..256 {
        out[j] = reduce(sum[j]);
    }
    sum.zeroize();
    intt(&mut out);
    out
}

/// The adjoint a* of the 256 values a from place from: a*_0 = a_0 and a*_j = -a_(256 - j) mod q.
fn adjoint(v: &[u32], from: usize) -> Poly {
    let mut a = [0; 256];
    a[0] = v[from];
    for j in 1..256 {
        a[j] = sub(0, v[from + 256 - j]);
    }
    a
}

/// sum_k c_k t_k over 256 tags, for a public challenge c with coefficients 0, 1 and q - 1 (read as -1).
pub fn combine(c: &Poly, tags: &[Tag]) -> Tag {
    let mut sum = [0; TAG_ROWS];
    for k in 0..KEY_TAGS {
        if c[k] == 1 {
            sum = plus(&sum, &tags[k]);
        } else if c[k] == Q - 1 {
            sum = minus(&sum, &tags[k]);
        }
    }
    sum
}

/// a + b.
pub fn plus(a: &Tag, b: &Tag) -> Tag {
    let mut t = [0; TAG_ROWS];
    for r in 0..TAG_ROWS {
        t[r] = add(a[r], b[r]);
    }
    t
}

/// a - b.
fn minus(a: &Tag, b: &Tag) -> Tag {
    let mut t = [0; TAG_ROWS];
    for r in 0..TAG_ROWS {
        t[r] = sub(a[r], b[r]);
    }
    t
}

/// Whether two tags are equal. The verdict is public.
pub fn same(a: &Tag, b: &Tag) -> bool {
    let mut d = 0;
    for r in 0..TAG_ROWS {
        d |= a[r] ^ b[r];
    }
    ct::open(d == 0)
}

/// Appends a tag as 27 bytes.
pub fn encode(t: &Tag, out: &mut Vec<u8>) {
    for r in 0..TAG_ROWS {
        out.push(t[r] as u8);
        out.push((t[r] >> 8) as u8);
        out.push((t[r] >> 16) as u8);
    }
}

/// The tag in 27 bytes from place from, or None if a value is q or more. The bytes may be secret (the dealer's tags
/// that a signer keeps), so only whether each value is below q is opened.
pub fn decode(bytes: &[u8], from: usize) -> Option<Tag> {
    let mut t = [0; TAG_ROWS];
    let mut below = true;
    for r in 0..TAG_ROWS {
        let at = from + 3 * r;
        t[r] = bytes[at] as u32 | (bytes[at + 1] as u32) << 8 | (bytes[at + 2] as u32) << 16;
        // No branch on the value: the verdict alone is opened.
        below &= ct::open(((Q - 1).wrapping_sub(t[r]) >> 31) == 0);
    }
    if below { Some(t) } else { None }
}

/// Bytes of an element of GF(2^256).
pub const FIELD_BYTES: usize = 32;
/// Blocks of 32 bytes in the 768 bytes of a packed eta.
const ETA_BLOCKS: usize = 24;

/// The 32 bytes of a field element, little endian.
pub fn field_bytes(x: &Gf256) -> [u8; FIELD_BYTES] {
    let mut b = [0; FIELD_BYTES];
    x.to_bytes(&mut b);
    b
}

/// The field element of the 32 bytes from place from. Any 32 bytes name one.
pub fn field_from(bytes: &[u8], from: usize) -> Gf256 {
    match Gf256::from_bytes(&bytes[from..from + FIELD_BYTES]) {
        Some(x) => x,
        None => Gf256::zero(),
    }
}

/// The one-time MAC Delta x + beta on a field element x, for a crate that tags its own coins.
pub fn field_mac(delta: &Gf256, beta: &Gf256, x: &Gf256) -> Gf256 {
    delta.mul(*x).add(*beta)
}

/// The polynomial tag beta + sum x_j Delta^j, for j from 1 to 24, on an eta of 1536 values below 16. Block x_j is
/// bytes 32 (j - 1) to 32 j - 1 of the packed eta, two values to a byte, low nibble first. Horner's rule goes from
/// x_24 down.
pub fn eta_tag(delta: &Gf256, beta: &Gf256, eta: &[u8]) -> Gf256 {
    let mut sum = Gf256::zero();
    let mut block = [0u8; FIELD_BYTES];
    for b in 0..ETA_BLOCKS {
        let first = 2 * FIELD_BYTES * (ETA_BLOCKS - 1 - b);
        for i in 0..FIELD_BYTES {
            block[i] = (eta[first + 2 * i] & 15) | (eta[first + 2 * i + 1] & 15) << 4;
        }
        sum = sum.add(field_from(&block, 0)).mul(*delta);
    }
    block.zeroize();
    sum.add(*beta)
}

/// Whether tag is the polynomial tag on an eta of 1536 values under the key (Delta, beta). The verdict is public.
pub fn eta_matches(delta: &Gf256, beta: &Gf256, eta: &[u8], tag: &Gf256) -> bool {
    ct::open(eta_tag(delta, beta, eta).add(*tag).is_zero())
}

#[cfg(test)]
mod tests {
    use super::*;
    use mldsa::Xof;

    fn stream(label: &[u8]) -> Stream {
        Xof::labelled(b"nunatak/test-tags").with(label).finish()
    }

    fn values(label: &[u8], n: usize) -> Vec<u32> {
        let mut v = vec![0; n];
        crate::draw::uniform(&mut stream(label), &mut v);
        v
    }

    /// 256 masks of the key tags.
    fn draw_key_masks(stream: &mut Stream) -> Vec<Tag> {
        (0..KEY_TAGS).map(|_| draw_mask(stream)).collect()
    }

    /// X^k s for each polynomial of s, by the definition of R_q.
    fn shifted(s: &[u32], k: usize) -> Vec<u32> {
        let mut out = vec![0; s.len()];
        for p in 0..s.len() / 256 {
            for j in 0..256 {
                let v = s[256 * p + j];
                if j + k < 256 {
                    out[256 * p + j + k] = v;
                } else {
                    out[256 * p + j + k - 256] = sub(0, v);
                }
            }
        }
        out
    }

    fn times(s: &[u32], f: u32) -> Vec<u32> {
        let mut out = vec![0; s.len()];
        for i in 0..s.len() {
            out[i] = mul(f, s[i]);
        }
        out
    }

    #[test]
    fn key_tags_match_the_definition() {
        let chi = Chi::draw(&mut stream(b"chi"));
        let masks = draw_key_masks(&mut stream(b"masks"));
        let (s1, s2) = (values(b"s1", NONCE_LEN), values(b"s2", COMMIT_LEN));
        let fast = key_tags(&chi, &masks, &s1, &s2);
        assert_eq!(fast.len(), KEY_TAGS);
        for k in 0..KEY_TAGS {
            let x = times(&shifted(&s1, k), 8);
            let x2 = times(&shifted(&s2, k), Q - 16);
            assert_eq!(fast[k], plus(&chi.apply(&x, &x2), &masks[k]), "shift {k}");
        }
    }

    #[test]
    fn key_tags_sum_to_a_tag_on_the_product_with_a_challenge() {
        let chi = Chi::draw(&mut stream(b"chi"));
        let masks = draw_key_masks(&mut stream(b"masks"));
        let (s1, s2) = (values(b"s1", NONCE_LEN), values(b"s2", COMMIT_LEN));
        let tags = key_tags(&chi, &masks, &s1, &s2);
        let c = mldsa::sample::sample_in_ball(&[5; 48], 49);
        let mut cs1 = vec![0; NONCE_LEN];
        let mut cs2 = vec![0; COMMIT_LEN];
        for p in 0..NONCE_LEN / 256 {
            let mut s = [0; 256];
            s.copy_from_slice(&s1[256 * p..256 * p + 256]);
            cs1[256 * p..256 * p + 256].copy_from_slice(&mldsa::ring::multiply(&c, &s));
        }
        for p in 0..COMMIT_LEN / 256 {
            let mut s = [0; 256];
            s.copy_from_slice(&s2[256 * p..256 * p + 256]);
            cs2[256 * p..256 * p + 256].copy_from_slice(&mldsa::ring::multiply(&c, &s));
        }
        let want = plus(&chi.apply(&times(&cs1, 8), &times(&cs2, Q - 16)), &combine(&c, &masks));
        assert_eq!(combine(&c, &tags), want);
    }

    #[test]
    fn a_change_of_one_value_fails_the_tag() {
        let chi = Chi::draw(&mut stream(b"chi"));
        let (x, x2) = (values(b"x", NONCE_LEN), values(b"x2", COMMIT_LEN));
        let tag = chi.apply(&x, &x2);
        for i in 0..NONCE_LEN {
            let mut y = x.clone();
            y[i] = add(y[i], 1);
            assert!(!same(&chi.apply(&y, &x2), &tag), "place {i} of x");
        }
        for i in 0..COMMIT_LEN {
            let mut y2 = x2.clone();
            y2[i] = sub(y2[i], 1);
            assert!(!same(&chi.apply(&x, &y2), &tag), "place {i} of x'");
        }
        assert!(same(&chi.apply(&x, &x2), &tag));
    }

    #[test]
    fn tags_encode_in_27_bytes_and_refuse_values_from_q() {
        let t = draw_mask(&mut stream(b"t"));
        let mut bytes = Vec::new();
        encode(&t, &mut bytes);
        assert_eq!(bytes.len(), TAG_BYTES);
        assert_eq!(decode(&bytes, 0), Some(t));
        let mut high = bytes.clone();
        high[3 * 4..3 * 4 + 3].copy_from_slice(&[0x01, 0xe0, 0x7f]);
        assert_eq!(decode(&high, 0), None);
        high[3 * 4] = 0;
        assert_eq!(decode(&high, 0).map(|v| v[4]), Some(Q - 1));
    }
    /// beta + sum x_j Delta^j with each power of Delta formed apart.
    fn eta_tag_by_powers(delta: &Gf256, beta: &Gf256, eta: &[u8]) -> Gf256 {
        let mut packed = vec![0u8; 768];
        for i in 0..768 {
            packed[i] = eta[2 * i] | eta[2 * i + 1] << 4;
        }
        let mut sum = *beta;
        let mut power = Gf256::one();
        for j in 1..=24 {
            power = power.mul(*delta);
            sum = sum.add(field_from(&packed, 32 * (j - 1)).mul(power));
        }
        sum
    }

    #[test]
    fn the_tag_on_eta_matches_its_definition_and_refuses_a_change() {
        let mut s = stream(b"eta");
        let (delta, beta) = (Gf256::draw(&mut s), Gf256::draw(&mut s));
        let mut eta = vec![0u8; COMMIT_LEN];
        crate::draw::small(&mut s, 4, &mut eta);
        let tag = eta_tag(&delta, &beta, &eta);
        assert!(tag == eta_tag_by_powers(&delta, &beta, &eta));
        assert!(eta_matches(&delta, &beta, &eta, &tag));
        for i in [0, 1, 63, 64, 767, 1535] {
            let mut other = eta.clone();
            other[i] ^= 1 << (i % 4);
            assert!(!eta_matches(&delta, &beta, &other, &tag), "value {i}");
        }
        assert!(!eta_matches(&delta, &beta, &eta, &tag.add(Gf256::one())));
        assert!(!eta_matches(&delta, &beta.add(Gf256::one()), &eta, &tag));
        assert!(field_from(&field_bytes(&tag), 0) == tag);
        let x = Gf256::draw(&mut s);
        assert!(field_mac(&delta, &beta, &x) == delta.mul(x).add(beta));
    }

    #[test]
    fn tags_that_differ_alike_in_two_rows_are_not_the_same() {
        let (a, mut b) = ([5; TAG_ROWS], [5; TAG_ROWS]);
        assert!(same(&a, &b));
        b[..2].fill(4);
        assert!(!same(&a, &b));
    }
}
