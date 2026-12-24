//! Pieces of the key. Each set of T - 1 parties indexes a piece, which the parties outside the set hold.
use crate::Parties;
use crate::arith::Pair;
use crate::arith::add_scaled;
use crate::arith::zero;
use crate::frame::PIECE;
use crate::frame::h;
use crate::keycheck::key_check;
use crate::keycheck::worst_case_check;
use crate::params::Row;
use crate::sample;
use crate::wipe::Wiped;
use gauss::Shape;

/// The shape of a Gaussian piece. Rows of stock pieces give it a variance of 1/4, which they do not read.
pub(crate) fn piece_shape(row: &Row) -> Shape {
    let (l, k) = (row.level.l, row.level.k);
    Shape::new((row.piece[0].max(64), 256), (row.piece[1].max(64), 256), l, k)
}
/// The key check on a scaled share at place at.
pub(crate) fn short(row: &Row, at: usize, x: &Pair) -> bool {
    let p = row.places[at];
    if row.suite.shaped() {
        crate::shaped::math::key_check(row, x)
    } else if !row.bases.is_empty() {
        worst_case_check(&row.level, p.nb, p.nom, row.off, row.filter, x)
    } else {
        key_check(&row.level, p.nb, p.nom, row.tilt, row.off, x)
    }
}
/// Try number r of the piece of c, and whether it is good.
fn attempt(row: &Row, shape: &Shape, key: &[u8], sid: &[u8], c: Parties, r: u8) -> (Wiped<Pair>, bool) {
    let k = crate::wipe::cut::<32>(key, 0);
    let label = h(row, b"piece").part(sid).word(c).part(&[r]).public();
    if row.suite.stock() {
        sample::bounded(&row.level, &k.0, &label)
    } else {
        sample::gaussian(&row.level, shape, &k.0, PIECE, &label)
    }
}
/// Whether a piece, scaled as a share, passes the key check.
fn keeps(row: &Row, e: &Pair) -> bool {
    let mut scaled = zero(&row.level);
    add_scaled(1, e, &mut scaled.0);
    short(row, 0, &scaled.0)
}
/// Try number r among tries: the piece if it is kept, and whether the search ends, as it does at a failed draw.
fn try_piece(
    row: &Row,
    shape: &Shape,
    key: &[u8],
    sid: &[u8],
    c: Parties,
    r: u8,
    tries: u8,
) -> (Option<Wiped<Pair>>, bool) {
    let (e, good) = attempt(row, shape, key, sid, c, r);
    if !ct::open(good) {
        (None, true)
    } else if tries == 1 || ct::open(keeps(row, &e.0)) {
        (Some(e), true)
    } else {
        (None, false)
    }
}
fn search(row: &Row, shape: &Shape, key: &[u8], sid: &[u8], c: Parties, tries: u8) -> Option<Wiped<Pair>> {
    let (mut found, mut ended) = (None, false);
    for r in 0..tries {
        if !ended {
            let (e, end) = try_piece(row, shape, key, sid, c, r, tries);
            found = e;
            ended = end;
        }
    }
    found
}
/// Where N = T the piece is a whole share, so a Gaussian piece is drawn again, up to 64 times, until it passes the key
/// check; a stock piece is not.
fn tries(row: &Row) -> u8 {
    if row.n == row.t && !row.suite.stock() { 64 } else { 1 }
}
/// The piece of c from its seed, or None if a draw fails or no try is kept.
pub(crate) fn piece(row: &Row, shape: &Shape, seed: &[u8], sid: &[u8], c: Parties) -> Option<Wiped<Pair>> {
    let key: Wiped<[u8; 32]> = h(row, b"piece/key").part(seed).part(sid).word(c).secret();
    search(row, shape, &key.0[..], sid, c, tries(row))
}
