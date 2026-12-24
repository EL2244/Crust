//! The coefficients of the constraint polynomials (FAEST v3, Fig. 7.19, up to but excluding ZKHash).
//!
//! Witness bit `i` is committed as the polynomial `v[i] + w[i] * X`. Each constraint is a polynomial
//! of degree 7 in these, and its leading coefficient vanishes for a valid witness.
//!
//! Until they are combined into bytes, commitments to bits are kept one to a row: the first 128
//! lanes hold the bit as a field element, and each further 128 hold `v` for one presignature.

mod polynomials;

use crate::aes_steps::{self, MIX_COLUMNS, SBOX_CONSTANT, bit_rows};
use crate::owf::public_round_keys;
use faest::params::DEGREE;
use faest::quicksilver::{ZETA, embed};
use faest::{Params, PublicKey};
use polynomials::{Polynomials, add_multiple, multiply, squares};
use tf_core::aes::RCON;
use tf_core::{BitMatrix, Gf128};
use tf_mpc::{Abb, Result, Shared};

/// The coefficients of all `C` constraints for each presignature of a batch, in three rounds.
///
/// `witness` is 1 x `ell`, and each `v` is `ell` x 128. Each result is `7 * C` x 128, and its row
/// `j * C + c` is the coefficient of `X^j` in constraint `c`.
pub fn coefficients(
    abb: &mut dyn Abb,
    params: &Params,
    pk: &PublicKey,
    witness: &Shared,
    v: &[&Shared],
) -> Result<Vec<Shared>> {
    let ell = witness.lanes();
    let padding = Shared::zero(abb.one().len(), ell, 127);
    let v = Shared::concat(v);
    let bits = Shared::concat(&[&witness.transpose(), &padding, &v]);
    let wires = Wires::new(abb, params, pk, &bits);

    // The inverse of a byte is the product of all its conjugates but the first. Going forwards, the
    // S-box output is therefore a weighted sum of the eight products that leave out one conjugate.
    // Going backwards, the S-box input is one such product. Both are computed by halves: `all` is
    // the product of a group of conjugates, and `sum` is the weighted sum within the group.
    let s: [_; 8] = conjugates(&wires.sbox_inputs);
    let t: [_; 8] = conjugates(&wires.inverses);
    let [k, k_squared] = conjugates(&wires.key_sbox_inputs);
    let [i, i_squared] = conjugates(&wires.key_inverses);
    let [w0, w1] = [0, 1].map(|row| as_polynomials(&bits.select_rows([row])));
    let [sum01, sum23, sum45, sum67] =
        [0, 2, 4, 6].map(|j| s[j + 1].scale(ZETA[j]) ^ &s[j].scale(ZETA[j + 1]));

    #[rustfmt::skip]
    let [all01, all23, all45, all67, t23, t45, t67, key_left, key_right, key_space] = multiply(abb, [
        [&s[0], &s[1]], [&s[2], &s[3]], [&s[4], &s[5]], [&s[6], &s[7]],
        [&t[2], &t[3]], [&t[4], &t[5]], [&t[6], &t[7]],
        [&k_squared, &i], [&k, &i_squared], [&w0, &w1],
    ])?;
    #[rustfmt::skip]
    let [all03, all47, sum03_left, sum03_right, sum47_left, sum47_right, t13, t47] = multiply(abb, [
        [&all01, &all23], [&all45, &all67],
        [&sum01, &all23], [&all01, &sum23], [&sum45, &all67], [&all45, &sum67],
        [&t[1], &t23], [&t45, &t67],
    ])?;
    let (sum03, sum47) = (sum03_left ^ &sum03_right, sum47_left ^ &sum47_right);
    let [left, right, backwards] = multiply(abb, [[&sum03, &all47], [&all03, &sum47], [&t13, &t47]])?;

    // The S-box constant is left out, as it would only change the leading coefficient.
    let forwards = left ^ &right;
    let [middle_keys] = conjugates(&wires.middle_keys);
    let mut encryption = backwards ^ &middle_keys;
    for (steps, factor) in MIX_COLUMNS.into_iter().enumerate() {
        let source = |byte| aes_steps::shifted(aes_steps::rotated(byte, steps));
        encryption = encryption
            ^ &forwards.map(|bytes| bytes.select_rows((0..bytes.rows()).map(source))).scale(factor);
    }

    // For a bit `w`, (v + w * X) * (v + (w + 1) * X) = v^2 + v * X, which is F2-linear in `v`.
    let zero = Shared::zero(abb.one().len(), ell, v.lanes());
    let is_bit = Polynomials { coefficients: vec![v.map(squares), v, zero] };
    let groups = [&is_bit, &key_space, &interleave(&(key_left ^ &k), &(key_right ^ &i)), &encryption];
    Ok((0..bits.lanes() / 128 - 1).map(|presignature| gather(&groups, presignature)).collect())
}

/// Commitments to the AES values that the constraints relate, all of them affine in the witness.
struct Wires {
    /// The states before SubBytes in rounds 1, 3, 5, 7 and 9.
    sbox_inputs: Shared,
    /// The round keys that end those rounds.
    middle_keys: Shared,
    /// The states just after inversion in rounds 2, 4, 6, 8 and 10.
    inverses: Shared,
    /// The inputs of the key schedule's S-boxes; none if the schedule is public.
    key_sbox_inputs: Shared,
    /// Their inverses.
    key_inverses: Shared,
}

impl Wires {
    fn new(abb: &dyn Abb, params: &Params, pk: &PublicKey, bits: &Shared) -> Self {
        let constant = |bytes: &[u8]| abb.constant(&bit_rows(bytes, bits.lanes()));
        let undo_affine = |outputs: Shared| {
            (constant(&vec![SBOX_CONSTANT; outputs.rows() / 8]) ^ &outputs)
                .map(aes_steps::inverse_sbox_matrix)
        };
        let key = bits.select_rows(0..128);
        let states = bits.select_rows(bits.rows() - 4 * 128..bits.rows());

        let (plaintext, ciphertext, round_keys, key_sbox_inputs, key_inverses);
        if params.even_mansour() {
            round_keys = public_round_keys(&pk.x).chunks(16).map(constant).collect();
            (ciphertext, plaintext) = (constant(&pk.y) ^ &key, key);
            (key_sbox_inputs, key_inverses) = (bits.select_rows([]), bits.select_rows([]));
        } else {
            round_keys = (0..RCON.len()).fold(vec![key], |mut keys, round| {
                let first_word = bits.select_rows(128 + 32 * round..160 + 32 * round);
                keys.push(aes_steps::next_round_key(&keys[round], &first_word));
                keys
            });
            (ciphertext, plaintext) = (constant(&pk.y), constant(&pk.x));
            let [before, after] =
                [0, 1].map(|skip| Shared::stack(&Vec::from_iter(&round_keys[skip..][..RCON.len()])));
            key_sbox_inputs = before.map(aes_steps::rotated_last_words);
            let round_constants = constant(RCON.map(|rcon| [rcon, 0, 0, 0]).as_flattened());
            key_inverses = undo_affine((before ^ &after).map(aes_steps::first_words) ^ &round_constants);
        }

        let [first_keys, middle_keys] =
            [0, 1].map(|skip| Shared::stack(&Vec::from_iter(round_keys[skip..RCON.len()].iter().step_by(2))));
        let outputs = Shared::stack(&[&states, &(ciphertext ^ &round_keys[RCON.len()])]);
        Self {
            sbox_inputs: Shared::stack(&[&plaintext, &states.map(aes_steps::mix_columns)]) ^ &first_keys,
            middle_keys,
            inverses: undo_affine(outputs.map(aes_steps::inverse_shift_rows)),
            key_sbox_inputs,
            key_inverses,
        }
    }
}

/// Commitments to `b`, `b^2`, `b^4` and so on, for each byte `b` whose bits are committed (Fig. 7.5).
fn conjugates<const N: usize>(bits: &Shared) -> [Polynomials; N] {
    let mut weights: [Gf128; 8] = std::array::from_fn(|bit| embed(1 << bit));
    std::array::from_fn(|_| {
        let bytes = bits.map(|plane| {
            let mut bytes = BitMatrix::zero(plane.rows() / 8, plane.lanes());
            (0..plane.rows())
                .for_each(|row| add_multiple(bytes.row_mut(row / 8), weights[row % 8], plane.row(row)));
            bytes
        });
        weights = weights.map(|weight| weight * weight);
        as_polynomials(&bytes)
    })
}

/// Pairs each presignature's constant term with a copy of the committed value.
fn as_polynomials(commitments: &Shared) -> Polynomials {
    let (value, v) = (commitments.slice_lanes(0..128), commitments.slice_lanes(128..commitments.lanes()));
    let values = Shared::concat(&vec![&value; v.lanes() / 128]);
    Polynomials { coefficients: vec![v, values] }
}

/// The rows of `even` and `odd` in turn.
fn interleave(even: &Polynomials, odd: &Polynomials) -> Polynomials {
    let pairs = even.coefficients.iter().zip(&odd.coefficients);
    Polynomials {
        coefficients: pairs.map(|(a, b)| Shared::concat(&[a, b]).reshape(2 * a.rows(), a.lanes())).collect(),
    }
}

/// One presignature's result: every constraint lifted to full degree, without its leading coefficient.
fn gather(groups: &[&Polynomials], presignature: usize) -> Shared {
    let mut parts = Vec::new();
    for power in 0..DEGREE {
        for Polynomials { coefficients } in groups {
            parts.push(match power.checked_sub(DEGREE + 1 - coefficients.len()) {
                Some(j) => coefficients[j].slice_lanes(128 * presignature..128 * (presignature + 1)),
                None => Shared::zero(coefficients[0].planes().len(), coefficients[0].rows(), 128),
            });
        }
    }
    Shared::stack(&Vec::from_iter(&parts))
}
