//! Signatures with consistent hashes, from a signer that breaks at most one rule.
#![no_main]

use faest::params::{DEGREE, N_MASK, N_MULT};
use std::sync::Arc;
use tf_core::{BitMatrix, Gf128};
use tf_fuzz::signer::Signer;

fn flip(matrix: &mut BitMatrix, row: usize, lane: usize) {
    matrix.row_mut(row)[lane / 64] ^= 1 << (lane % 64);
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let input = &mut tf_fuzz::Input(data);
    let (scheme, rule) = (tf_fuzz::scheme(input).1, input.byte() % 11);
    let (params, place, error) = (scheme.params, input.below(1 << 24), Gf128::from_bytes(input.array()));
    let k = input.array();
    let mut signer = Signer::honest(scheme, k, input.array());
    (signer.root, signer.iv_pre) = (Gf128::from_bytes(input.array()), input.array());
    signer.tidy = place >> 23 == 1;
    // What the verdict must be. A wrong correction passes if the challenge bits that it meets are zero.
    let expected = match rule {
        0 => Some(true),
        1 => (signer.first_counter = (place as u32) << 7, Some(true)).1,
        2 => (flip(&mut signer.witness, 0, place % params.ell()), Some(false)).1,
        3 => (signer.key.y[place % 16] ^= 1 << (place / 16 % 8), Some(false)).1,
        4 => (signer.grinding_bits = 1 + place as u128 % ((1 << params.w_grind()) - 1), Some(false)).1,
        5 => (signer.fits = false, Some(false)).1,
        6 => (signer.u_error[place % 4] = error, Some(error == Gf128::ZERO)).1,
        7 => (signer.a_error[place % DEGREE] = error, Some(error == Gf128::ZERO)).1,
        8 => {
            let (row, lane) = (place % (params.tau() - 1), place / params.tau() % params.ell());
            (signer.tamper = Arc::new(move |c| flip(&mut c.c, row, lane)), None).1
        }
        9 => {
            let (row, lane) = (place % N_MASK, place / N_MASK % N_MULT);
            (signer.tamper = Arc::new(move |c| flip(&mut c.c_mult, row, lane)), None).1
        }
        // A wrong commitment passes if its leaf is hidden.
        _ => {
            let (i, j) =
                (place % params.tau(), place / params.tau() % params.vector_leaves(params.tau() - 1));
            let at = params.leaf_index(i, j) * params.leaf_commitment_bytes();
            signer.tamper = Arc::new(move |c| c.tree.leaf_commitments[at] ^= 1);
            signer.hide = (input.byte() == 1 && params.tau() > 11).then_some((i, j));
            signer.hide.map(|_| true)
        }
    };
    let message = input.edit(b"");
    let accepted = tf_fuzz::verify(&signer.key, &message, &signer.sign(&message));
    assert_eq!(accepted, expected.unwrap_or(accepted) && k[0] & 3 != 3);
});
