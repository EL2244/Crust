//! The piece that a party deals and holds, on the grid of step 2^-10, with its key part and image.
use crate::Digest;
use crate::Key;
use crate::Party;
use crate::frame::PIECE;
use crate::frame::hr;
use crate::hash;
use crate::params::Row;
use crate::wipe::Wiped;
use gauss::Shape;
use mldsa::Matrix;
use mldsa::Poly;
use mldsa::SignedPoly;
use mldsa::encode::pack;
use mldsa::ring;

/// The most draws of a piece.
pub(crate) const TRIES: u8 = 64;
/// Bytes of an image.
pub(crate) fn image_len(row: &Row) -> usize {
    736 * row.k2()
}

/// The set U of all parties but i, in as many bytes as T parties take.
pub(crate) fn others(t: usize, i: Party) -> Vec<u8> {
    let set = ((1u64 << t) - 1) ^ (1 << (i - 1));
    set.to_le_bytes()[..t.div_ceil(8)].to_vec()
}
/// The shape of the integer piece, 2^10 times the piece.
pub(crate) fn shape(row: &Row) -> Shape {
    Shape::new((row.x1, 1), (row.x2, 1), row.l1(), row.k2())
}
/// The key of F under which the piece and the samples of its check are drawn.
pub(crate) fn piece_key(row: &Row, seed: &[u8], sid: &Digest, set: &[u8]) -> Wiped<Key> {
    hr(row.set, b"piece/key").part(seed).part(sid).part(set).secret()
}
/// The label of the samples of draw r.
pub(crate) fn check_label(row: &Row, sid: &Digest, set: &[u8], r: u8) -> Digest {
    hr(row.set, b"check").part(sid).part(set).part(&[r]).public()
}
/// Draw r of the integer piece, or None if the draw fails.
pub(crate) fn draw(
    row: &Row,
    shape: &Shape,
    key: &Key,
    sid: &Digest,
    set: &[u8],
    r: u8,
) -> Option<Wiped<Vec<SignedPoly>>> {
    let label = hr(row.set, b"piece").part(sid).part(set).part(&[r]).public();
    let mut blocks = Wiped::new(vec![[0u8; 136]; shape.blocks()]);
    hash::f(key, PIECE, 0, &label, &mut blocks.0);
    let (mut one, mut two) =
        (Wiped::new(vec![[0i32; 256]; row.l1()]), Wiped::new(vec![[0i32; 256]; row.k2()]));
    let good = shape.sample(&blocks.0, &mut one.0, &mut two.0);
    #[cfg(feature = "trial-rows")]
    let good = good & crate::hooks::passes();
    let mut out = Wiped::new(Vec::with_capacity(row.both()));
    out.0.extend_from_slice(&one.0);
    out.0.extend_from_slice(&two.0);
    if ct::open(good) { Some(out) } else { None }
}
/// The polynomials from first on and below end of the key part, which is the piece rounded down.
pub(crate) fn key_part(x: &[SignedPoly], first: usize, end: usize) -> Wiped<Vec<SignedPoly>> {
    let mut out = Wiped::new(vec![[0i32; 256]; end - first]);
    for l in first..end {
        for j in 0..256 {
            out.0[l - first][j] = x[l][j] >> 10;
        }
    }
    out
}
fn lift(s: &[SignedPoly]) -> Wiped<Vec<Poly>> {
    let mut out = Wiped::new(vec![[0u32; 256]; s.len()]);
    for l in 0..s.len() {
        out.0[l] = ring::lifted(&s[l]);
    }
    out
}
/// The image of the key part, packed at 23 bits.
pub(crate) fn image(a: &Matrix, x: &[SignedPoly]) -> Wiped<Vec<u8>> {
    let s = lift(&key_part(x, 0, x.len()).0);
    let (mut t, mut out) = (Wiped::new(vec![[0u32; 256]; a.k]), Wiped::new(vec![0u8; 736 * a.k]));
    a.times(&s.0[..a.l], &mut t.0);
    for l in 0..a.k {
        ring::add_assign(&mut t.0[l], &s.0[a.l + l]);
        pack(&t.0[l], 23, &mut out.0, 736 * l);
    }
    out
}
