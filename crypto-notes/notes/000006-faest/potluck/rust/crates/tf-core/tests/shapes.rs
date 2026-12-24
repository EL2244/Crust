//! Operands of the wrong shape are refused; the kernels on raw pointers rely on this.

use std::panic::catch_unwind;
use tf_core::bits::{transpose_into, xor_into};
use tf_core::shake::{Shake128, tagged_hash};
use tf_core::sliced::windows;
use tf_core::{BitMatrix, Prg};

fn zero(rows: usize, lanes: usize) -> BitMatrix {
    BitMatrix::zero(rows, lanes)
}

macro_rules! refused {
    ($($call:expr),* $(,)?) => {
        $(assert!(catch_unwind(|| _ = $call).is_err(), stringify!($call));)*
    };
}

#[test]
fn matrices_of_other_shapes_are_refused() {
    refused![
        xor_into(&mut [0; 2], &[0; 3]),
        xor_into(&mut [0; 3], &[0; 2]),
        BitMatrix::from_bytes(2, 9, &[0; 3]),
        BitMatrix::from_bytes(2, 9, &[0; 5]),
        zero(2, 64).to_elements(),
        zero(1, 9).get(0, 9),
        zero(2, 64) ^ &zero(1, 128),
        zero(2, 9).reshape(1, 17),
        zero(2, 64).reshape(1, 64),
        BitMatrix::stack(&[&zero(1, 9), &zero(1, 8)]),
        BitMatrix::stack(&[&zero(1, 9), &zero(1, 10)]),
        zero(2, 9).xor_lanes(0, &zero(1, 9), 0..0),
        zero(2, 9).xor_lanes(0, &zero(3, 9), 0..9),
        zero(2, 10).xor_lanes(0, &zero(2, 9), 0..10),
        zero(2, 9).xor_lanes(1, &zero(2, 9), 0..9),
        zero(3, 64).mix_rows(&zero(1, 2)),
        zero(3, 64).mix_rows(&zero(1, 4)),
        transpose_into(&mut [0; 64], &[0; 65], 64, 64),
        transpose_into(&mut [0; 65], &[0; 64], 64, 64),
        windows(1).next().unwrap().load::<2>(&zero(1, 64)),
        windows(1).next().unwrap().load::<2>(&zero(3, 64)),
    ];
}

#[test]
fn eight_sponges_refuse_inputs_of_different_lengths() {
    for other in [&[0; 1][..], &[0; 3]] {
        let mut inputs = [&[0; 2][..]; 8];
        inputs[7] = other;
        refused![Shake128::new().times8().absorb(inputs)];
    }
}

#[test]
fn padding_bits_are_ignored() {
    assert_eq!(BitMatrix::from_bytes(1, 9, &[0, 0xfe]), zero(1, 9));
}

#[test]
fn widths_next_to_a_whole_word_take_the_general_path() {
    let matrix = Prg::new([1; 32]).matrix(3, 56);
    assert_eq!(BitMatrix::from_bytes(3, 56, &matrix.to_bytes()), matrix);
    let matrix = Prg::new([1; 32]).matrix(2, 63);
    assert_eq!(
        matrix.reshape(3, 42),
        BitMatrix::from_fn(3, 42, |r, l| matrix.get((42 * r + l) / 63, (42 * r + l) % 63))
    );
}

#[test]
fn a_single_part_is_its_own_stack() {
    let matrix = Prg::new([1; 32]).matrix(2, 9);
    assert!(BitMatrix::stack(&[&matrix]) == matrix && BitMatrix::concat(&[&matrix]) == matrix);
}

#[test]
fn a_random_matrix_comes_from_the_stream() {
    let mut bytes = [0; 16];
    Prg::new([1; 32]).fill(&mut bytes);
    assert_eq!(Prg::new([1; 32]).matrix(2, 64).to_bytes(), bytes);
}

#[test]
fn a_tagged_hash_puts_the_length_before_each_field() {
    // SHAKE256 of 01 00 00 00 00 00 00 00 "d" 02 00 00 00 00 00 00 00 "ab", from Python's hashlib.
    assert_eq!(tagged_hash("d", &[b"ab"]).bytes(), 0x10e268a9ba958747_u64.to_be_bytes());
}
