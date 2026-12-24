//! The lines of vectors/parts.txt that only keys on replicated pieces have.
use super::{family, shares};
use crate::params::Row;
use crate::vectors::{digest, text, words};

/// The weights of pieces, and one piece.
pub(crate) fn of_row(r: &Row, put: &mut impl FnMut(&str, String)) {
    put("weights", text(&family::piece_weights(r)[1..=r.t.min(r.holders())]));
    let mut x = vec![[0; 256]; r.both()];
    assert!(shares::piece(r, &shares::piece_shape(r), &[3; 32], &[4; 64], 5, &mut x));
    put("piece", digest(&words(&x)));
}
