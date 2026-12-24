//! The refusals of unlucky draws in the opening, under planted draws.
use super::opening::{open, points_and_halves};
use super::*;
use crate::oracle::Key;
use crate::plant::under;

/// A transcript over a block of nonces and a proof, all zero.
fn zeros() -> Rounds<'static> {
    Rounds::new(16, Key([0; 64]), &[0; 64], 2).unwrap()
}

#[test]
fn equal_points_are_refused() {
    let points = |drawn: &[u64]| under(drawn, || points_and_halves(&mut zeros()).err()).0;
    let apart: Vec<u64> = (0..20).collect();
    assert_eq!(points(&apart), None);
    for (s, other) in (0..5).flat_map(|s| (0..s).map(move |other| (s, other))) {
        // Point s takes the words from..to of the other point: z, one word of z, or y.
        let copied = |from: usize, to: usize| {
            let mut drawn = apart.clone();
            drawn.copy_within(4 * other + from..4 * other + to, 4 * s + from);
            points(&drawn)
        };
        assert_eq!(copied(0, 2), Some(Refusal::Proof("points")));
        assert_eq!([copied(0, 1), copied(1, 2), copied(2, 4)], [None; 3])
    }
}

/// A level of two folds. Each draws the word of its nonce, r and beta, and points, a nonce and five coins lie between
/// them. The proof ends soon after the second fold.
#[test]
fn a_fold_at_1_is_refused() {
    let mut sys = crate::constants::system(16).unwrap();
    sys.levels[0].k = 2;
    let (layout, values, templates, terms) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let terms = TermList { big_mu: 0, big_mr: 0, layout, values, templates, terms };
    let (none, zero) = (Vec::new, E2::ZERO);
    let (delta, rp, rx, rs, ts) = (none(), none(), none(), none(), none());
    let w0 = W0 { sys: &sys, terms: &terms, delta, rp, rx, rs, rh: zero, ts, m1: zero, m2: zero };
    let folds = |first: [u64; 4], second: [u64; 4]| {
        let points: Vec<u64> = (0..20).collect();
        let drawn = [&points[..], &[0], &first, &points, &[0; 11], &[0], &second].concat();
        let (verdict, record) = under(&drawn, || {
            let mut t = zeros();
            let samples = points_and_halves(&mut t)?;
            open(&mut t, &sys, &Key([0; 64]), zero, &w0, [0; 4], samples)
        });
        (verdict.unwrap_err(), record.drawn.len() >= drawn.len())
    };
    assert_eq!(folds([1, 0, 2, 0], [2, 0, 2, 0]), (Refusal::Proof("a fold at 1"), false));
    assert_eq!(folds([2, 0, 2, 0], [1, 0, 2, 0]), (Refusal::Proof("a fold at 1"), true));
    assert_eq!(folds([1, 1, 1, 0], [0, 0, 1, 0]), (Refusal::Proof("a read past the end"), true))
}
