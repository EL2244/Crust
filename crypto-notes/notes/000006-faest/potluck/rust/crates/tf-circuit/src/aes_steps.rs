//! The linear steps of AES, for a few blocks. Row `8 * byte + bit` of a matrix stands for one bit:
//! it may hold the bit itself or a QuickSilver commitment to it.

use tf_core::BitMatrix;
use tf_core::bits::xor_into;
use tf_mpc::Shared;

/// The constant that the S-box adds after [`sbox_matrix`].
pub const SBOX_CONSTANT: u8 = 0x63;

/// The first row of the circulant MixColumns matrix.
pub const MIX_COLUMNS: [u8; 4] = [2, 3, 1, 1];

/// The bits of `bytes`, one per row, in the first of `lanes` lanes.
pub fn bit_rows(bytes: &[u8], lanes: usize) -> BitMatrix {
    let mut bits = BitMatrix::zero(8 * bytes.len(), lanes);
    (0..bits.rows()).for_each(|row| bits.row_mut(row)[0] = (bytes[row / 8] >> (row % 8) & 1).into());
    bits
}

/// The byte that ShiftRows moves to position `byte`.
pub fn shifted(byte: usize) -> usize {
    byte / 16 * 16 + 5 * byte % 16
}

/// The byte that lies `steps` places further round the column of `byte`.
pub fn rotated(byte: usize, steps: usize) -> usize {
    byte / 4 * 4 + (byte + steps) % 4
}

pub fn shift_rows(state: &BitMatrix) -> BitMatrix {
    select_bytes(state, shifted)
}

pub fn inverse_shift_rows(state: &BitMatrix) -> BitMatrix {
    select_bytes(state, |byte| shifted(shifted(shifted(byte))))
}

/// The linear part of the affine map in the S-box.
pub fn sbox_matrix(state: &BitMatrix) -> BitMatrix {
    sum_of_rotations(state, &[0, 4, 5, 6, 7])
}

pub fn inverse_sbox_matrix(state: &BitMatrix) -> BitMatrix {
    sum_of_rotations(state, &[2, 5, 7])
}

pub fn mix_columns(state: &BitMatrix) -> BitMatrix {
    let [second, third, fourth] = [1, 2, 3].map(|steps| select_bytes(state, |byte| rotated(byte, steps)));
    double(&(state.clone() ^ &second)) ^ &second ^ &third ^ &fourth
}

/// RotWord of the last word of each round key: the inputs of the key schedule's S-boxes.
pub fn rotated_last_words(round_keys: &BitMatrix) -> BitMatrix {
    round_keys.select_rows((0..round_keys.rows() / 4).map(|row| row / 32 * 128 + 96 + (row + 8) % 32))
}

/// The first word of each round key.
pub fn first_words(round_keys: &BitMatrix) -> BitMatrix {
    round_keys.select_rows((0..round_keys.rows() / 4).map(|row| row / 32 * 128 + row % 32))
}

/// The round key after `previous`, given its first word.
pub fn next_round_key(previous: &Shared, first_word: &Shared) -> Shared {
    let mut words = vec![first_word.clone()];
    for word in 1..4 {
        words.push(previous.select_rows(32 * word..32 * (word + 1)) ^ &words[word - 1]);
    }
    Shared::stack(&Vec::from_iter(&words))
}

fn select_bytes(state: &BitMatrix, source: impl Fn(usize) -> usize) -> BitMatrix {
    state.select_rows((0..state.rows()).map(|row| 8 * source(row / 8) + row % 8))
}

/// Bit `i` of each byte becomes the sum of its bits `i + offset`, modulo 8.
fn sum_of_rotations(state: &BitMatrix, offsets: &[usize]) -> BitMatrix {
    let mut out = BitMatrix::zero(state.rows(), state.lanes());
    for row in 0..state.rows() {
        for offset in offsets {
            xor_into(out.row_mut(row), state.row(row / 8 * 8 + (row + offset) % 8));
        }
    }
    out
}

/// Multiplies each byte by `x`, modulo x^8 + x^4 + x^3 + x + 1.
fn double(state: &BitMatrix) -> BitMatrix {
    let mut out = sum_of_rotations(state, &[7]);
    for byte in 0..state.rows() / 8 {
        for bit in [1, 3, 4] {
            xor_into(out.row_mut(8 * byte + bit), state.row(8 * byte + 7));
        }
    }
    out
}
