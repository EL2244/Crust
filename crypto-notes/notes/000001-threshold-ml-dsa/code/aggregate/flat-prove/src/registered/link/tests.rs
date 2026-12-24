//! Tests of the registered form's records: their sums, their bounds and the maps of the four sides.

use super::*;
use crate::link::Lines;
use flat_verify::link::Share;
use flat_verify::planes::Part;

/// Builds the folds of the given entries with every weight and every base set to one.
fn folds(tree: Tree, entries: &[Entry]) -> Folds {
    let one = (F::ONE, Fp::ONE);
    let weights = Weights { entries: one, records: one };
    let places = powers::Places::new(tree, &[F::ONE; 14], &[Fp::ONE; 14], &weights);
    Folds::new(tree, entries, &places)
}
/// Full entries at the largest exponents give rows whose digest sums fit in `top` bits.
#[test]
fn the_longest_rows_do_not_wrap() {
    for pin in &flat_verify::pins::REGISTERED {
        let tree = Tree::new(pin, 1);
        let (e, r, top) = (tree.log_places(), tree.r, tree.top);
        let entries = vec![[u64::MAX; WORDS]; 1 << (e + r)];
        let mut folds = folds(tree, &entries);
        let (q, p) = (u64::from(fq::Q) - 1, fp::P - 1);
        let largest = |m: u64, field: usize, t: usize| if t >= field { m } else { 2 * m };
        for fields in [&mut folds.entries, &mut folds.records] {
            for (v, list) in fields.ring.exponents.iter_mut().enumerate() {
                list.iter_mut().for_each(|x| x.0 = from_fn(|t| [largest(q, v, t); 8]))
            }
            for (m, list) in fields.digest.exponents.iter_mut().enumerate() {
                list.iter_mut().for_each(|x| x.0 = from_fn(|t| [largest(p, m / 3, t); 8]))
            }
        }
        let places = 17u128 << tree.log_nodes();
        let ring = |t: u128| places * ((1 << 23) - 1) * u128::from(q) * (17 - t);
        let digest = |t: u128| places * 40_957 * u128::from(p) * (9 - t);
        let sums: Vec<u128> = (0..9).map(ring).chain((0..5).map(digest)).collect();
        assert!(sums[..9].iter().all(|s| *s >> 64 == 0));
        assert!(sums[9] >> 64 != 0 && sums[9] >> top == 0);
        let bits = top - 64;
        let mut high = vec![0u64; tree.high_words()];
        for y in 0..1 << r {
            for t in 0..5 {
                let (at, field) = (bits * (5 * y + t), sums[9 + t] >> 64);
                high[at / 64] |= (field << (at % 64)) as u64;
                if at % 64 + bits > 64 {
                    high[at / 64 + 1] |= (field >> (64 - at % 64)) as u64
                }
            }
        }
        let row: Vec<u64> = sums.iter().map(|s| *s as u64).collect();
        assert_eq!(folds.rows(), [row.repeat(1 << r), high].concat(), "n = {}", tree.n);
    }
}
#[test]
fn the_sums_stop_at_their_bound() {
    let sums = |fields: usize, places: usize| {
        let part = |m| Part { plane: m, segment: m, weight: 1 };
        let side = Side::<1> {
            parts: (0..fields).map(part).collect(),
            exponents: vec![vec![Lines([[1; 8]]); 64]; fields],
        };
        std::panic::catch_unwind(|| side.sums(0..places, |_, _| Vector::splat(u64::MAX))).ok()
    };
    assert_eq!(sums(15, 273), Some([[4095; 8]]));
    assert_eq!(sums(16, 256), None)
}
#[test]
fn the_maps_skip_the_empty_words() {
    let (n, r, top, slots) = (3, 3, 68, 3);
    let (tree, block) = (Tree { n, r, top, slots }, vec![0; 1024 << n]);
    let part = |plane: usize| Part { plane, segment: 0, weight: 1 << plane };
    let ring = Share {
        parts: (0..12).map(part).collect(),
        weights: vec![F::ONE; 9],
        entry: vec![F::ONE; tree.log_places()],
    };
    let digest = Share { parts: vec![], weights: vec![Fp::ONE; 15], entry: vec![Fp::ONE; tree.log_places()] };
    let planes = Planes::new(tree.block(), tree.log_nodes(), &block, (ring, digest));
    let taken = |side: &[u32]| side.iter().filter(|j| **j != ABSENT).count() / 4;
    let taken = |map: Vec<u32>| map.chunks(1024).map(taken).collect::<Vec<_>>();
    assert_eq!(maps(tree, &planes).map(taken), [[6, 119, 14, 0], [6, 128, 16, 0]])
}
#[test]
#[should_panic(expected = "assertion failed")]
fn more_entries_than_the_tree_has_are_refused() {
    let (n, r, top, slots) = (2, 3, 68, 1);
    folds(Tree { n, r, top, slots }, &[[0; WORDS]; 512]);
}
