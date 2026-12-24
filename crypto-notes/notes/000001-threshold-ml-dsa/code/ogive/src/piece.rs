//! Pieces of the key and their images.
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::describe::Terms;
use crate::frame::PIECE;
use crate::frame::h;
use crate::params::K2;
use crate::params::L1;
use crate::params::Pieces;
use crate::wipe::Wiped;
use gauss::Shape;
use mldsa::Matrix;
use mldsa::Poly;
use mldsa::ring;
use rime::parts;
use rime::parts::Vector;

/// Bytes of an image at 23 bits a value.
pub(crate) const IMAGE: usize = 736 * K2;

/// The piece of block c from its seed, or None if the draw fails. No piece is drawn again.
pub(crate) fn piece(terms: &Terms, seed: &[u8], sid: &Digest, c: Parties) -> Option<Vector> {
    let key: Wiped<Key> = h(terms.form, b"piece/key").part(seed).part(sid).word(c).secret();
    let label = h(terms.form, b"piece").part(sid).word(c).part(&[0]).public();
    let (x, good) = drawn(terms, &key.0, &label);
    if ct::open(good) { Some(x) } else { None }
}
/// The draw of a piece under a key and label of F, and whether it is good.
fn drawn(terms: &Terms, key: &Key, label: &Digest) -> (Vector, bool) {
    if terms.row.pieces == Pieces::Stock {
        parts::bounded(65, key, label)
    } else {
        let shape = Shape::new((terms.row.piece[0], 256), (terms.row.piece[1], 256), L1, K2);
        parts::gaussian(65, &shape, key, PIECE, label)
    }
}
/// A x1 mod q.
pub(crate) fn first_image(a: &Matrix, x: &Vector) -> Wiped<Vec<Poly>> {
    let (mut lifted, mut out) = (Wiped::new(vec![[0u32; 256]; L1]), Wiped::new(vec![[0u32; 256]; K2]));
    for l in 0..L1 {
        lifted.0[l] = ring::lifted(&x.one()[l]);
    }
    a.times(&lifted.0, &mut out.0);
    out
}
/// The image A x1 + x2 mod q, for coefficients below q in size.
pub(crate) fn image(a: &Matrix, x: &Vector) -> Wiped<Vec<Poly>> {
    let mut out = first_image(a, x);
    for l in 0..K2 {
        for i in 0..256 {
            out.0[l][i] = ring::add(out.0[l][i], ring::from_signed(x.two()[l][i]));
        }
    }
    out
}

/// The crate's own tests can turn the verdict on a draw to a failure.
#[cfg(test)]
use crate::switch::draws as ct;
