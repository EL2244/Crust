use moulin_core::hash::g;

use super::*;
use crate::profile::{D18, D35};

fn random(count: usize) -> Vec<Fp> {
    g("lines/test/paley", &[]).values(count).to_vec()
}

/// Entry i of U x, or of U^T x, from the definition.
fn direct(chi: &[i8], x: &[Fp], i: usize, transposed: bool) -> Fp {
    let at = |j: usize| if transposed { entry(chi, j, i) } else { entry(chi, i, j) };
    (0..x.len()).fold(Fp::ZERO, |sum, j| if at(j) == 1 { sum + x[j] } else { sum - x[j] })
}

#[test]
fn small_orders_meet_the_definition_at_all_lengths_of_pieces() {
    for order in [4, 8, 12, 20, 44, 60, 104, 128, 132, 252, 264] {
        let (chi, x) = (character(order - 1), random(order));
        for piece in [1, 2, 4, 16, 64, 128, 512] {
            let paley = Paley::with_piece(order, piece);
            let (y, z) = (paley.apply(&x), paley.apply_transposed(&x));
            assert!(
                (0..order).all(|i| y[i] == direct(&chi, &x, i, false) && z[i] == direct(&chi, &x, i, true))
            );
            assert!(*y != *z);
        }
    }
}

/// Whether U^T U x is the order times x.
fn is_hadamard(order: usize, piece: usize) -> bool {
    let (paley, x) = (Paley::with_piece(order, piece), random(order));
    let back = paley.apply_transposed(&paley.apply(&x));
    (0..order).all(|i| back[i] == x[i] * Fp::reduce(order as u64))
}

#[test]
fn the_matrix_is_hadamard() {
    assert!(is_hadamard(D18.lines(), PIECE) && is_hadamard(D35.lines(), PIECE) && is_hadamard(44, 8));
    // Control: 35 is no prime.
    assert!(!is_hadamard(36, 8));
}

#[test]
fn sampled_rows_meet_the_definition_at_full_size() {
    for order in [D18.lines(), D35.lines()] {
        let (paley, chi, mut x) = (Paley::new(order), character(order - 1), random(order));
        let (y, z) = (paley.apply(&x), paley.apply_transposed(&x));
        let edges = (0..21).flat_map(|s| [PIECE * s, PIECE * s + 1]);
        let rows = Vec::from_iter(edges.chain((1..22).map(|i| 30_011 * i)).chain([order - 1]));
        assert_eq!(rows.len(), 64);
        assert!(
            rows.iter().all(|&i| y[i] == direct(&chi, &x, i, false) && z[i] == direct(&chi, &x, i, true))
        );
        // Control: a change of the last input moves every row.
        x[order - 1] = x[order - 1] + Fp::ONE;
        assert!(rows.iter().all(|&i| y[i] != direct(&chi, &x, i, false)));
    }
}
