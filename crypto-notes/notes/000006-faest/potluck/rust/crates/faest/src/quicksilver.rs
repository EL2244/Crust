//! The degree-7 QuickSilver proof for AES (Section 7).
//!
//! A committed bit `w` with tag `v` is the polynomial `v + w X`, and the constant 1 is `X`. The
//! verifier evaluates the constraints at `X = Delta`. The prover runs the same code at seven points
//! and interpolates, which is enough because a valid witness makes the coefficient of `X^7` vanish.

use crate::PublicKey;
use crate::hash::{self, Chall2};
use crate::params::DEGREE;
use crate::vole::{Correlation, Keys};
use tf_core::aes::{Aes128, RCON};
use tf_core::{BitMatrix, Gf128};

/// The generator of the AES field inside GF(2^128) (Appendix A.1).
pub const ALPHA: Gf128 = Gf128::new(0x053d_8555_a997_9a1c_a13f_e8ac_5560_ce0d);

/// The S-box's affine map is `y -> ZETA[8] + sum of ZETA[i] * y^(2^i)`.
pub const ZETA: [u8; 9] = [0x05, 0x09, 0xf9, 0x25, 0xf4, 0x01, 0xb5, 0x8f, 0x63];

/// For each constraint in the order of Fig. 7.19, its coefficients of `X^0` to `X^6`. The witness
/// must be valid for `key`; `v` holds the tags of its bits.
pub fn coefficients(key: &PublicKey, witness: &BitMatrix, v: &[Gf128]) -> Vec<[Gf128; DEGREE]> {
    let mut bits = Vec::with_capacity(v.len());
    let mut out = Vec::with_capacity(key.scheme.params.constraints());
    for i in 0..v.len() {
        bits.push(Gf128::ONE.times_bit(witness.get(0, i)));
        // (v + w X)(v + (w + 1) X) X^5 does not depend on the bit w.
        out.push([Gf128::ZERO, Gf128::ZERO, Gf128::ZERO, Gf128::ZERO, Gf128::ZERO, v[i] * v[i], v[i]]);
    }
    let (tags, values) = (Wires::new(key, v, Gf128::ZERO), Wires::new(key, &bits, Gf128::ONE));
    let mut evaluations = Vec::with_capacity(DEGREE);
    for point in 0..DEGREE {
        let x = Gf128::new(point as u128);
        evaluations.push(tags.plus_multiple(&values, x).constraints(x));
    }
    for constraint in 0..evaluations[0].len() {
        out.push(interpolate(&evaluations, constraint));
    }
    out
}

/// The coefficients of one constraint, from its values at the points 0 to 6.
fn interpolate(evaluations: &[Vec<Gf128>], constraint: usize) -> [Gf128; DEGREE] {
    let (mut values, mut out) = ([Gf128::ZERO; DEGREE], [Gf128::ZERO; DEGREE]);
    for point in 0..DEGREE {
        values[point] = evaluations[point][constraint];
    }
    for j in 0..DEGREE {
        out[j] = Gf128::dot(&INTERPOLATION[j], &values);
    }
    out
}

/// The response `a_0` to `a_6` to the second challenge. It is F2-linear in the coefficients and the
/// correlation, so it applies to additive shares too.
pub fn respond(
    chall2: &Chall2,
    coefficients: &[[Gf128; DEGREE]],
    correlation: &Correlation,
) -> [Gf128; DEGREE] {
    add(zk_hash(chall2, coefficients), correlation.proof_masks())
}

/// OWFVerify (Fig. 7.19): the `a_0` with which `a_1` to `a_6` pass.
pub(crate) fn expected_a0(
    key: &PublicKey,
    chall2: &Chall2,
    keys: &Keys,
    d: &BitMatrix,
    a: &[Gf128; DEGREE - 1],
) -> Gf128 {
    let (delta, power) = (keys.delta, powers(keys.delta));
    let mut bits = Vec::with_capacity(keys.q.len());
    let mut rows = Vec::with_capacity(key.scheme.params.constraints());
    for i in 0..keys.q.len() {
        let bit = keys.q[i] ^ delta.times_bit(d.get(0, i));
        bits.push(bit);
        rows.push([bit * (bit ^ delta) * power[5]]);
    }
    let constraints = Wires::new(key, &bits, delta).constraints(delta);
    for i in 0..constraints.len() {
        rows.push([constraints[i]]);
    }
    let mut sum = zk_hash(chall2, &rows)[0];
    for j in 0..DEGREE - 1 {
        sum ^= (keys.q_bar[j] * power[j]) ^ (a[j] * power[j + 1]);
    }
    sum
}

/// ZKHash (Fig. 4.4) of each column, without the mask.
fn zk_hash<const N: usize>(chall2: &Chall2, rows: &[[Gf128; N]]) -> [Gf128; N] {
    let key = hash::decode::<4>(chall2);
    let mut sums = [[Gf128::ZERO; 2]; N];
    for row in 0..rows.len() {
        for j in 0..N {
            sums[j] = [(sums[j][0] * key[2]) ^ rows[row][j], (sums[j][1] * key[3]) ^ rows[row][j]];
        }
    }
    let mut out = [Gf128::ZERO; N];
    for j in 0..N {
        out[j] = Gf128::dot(&sums[j], &[key[0], key[1]]);
    }
    out
}

/// Eight committed bits.
type Byte = [Gf128; 8];
/// An AES state or round key.
type State = [Byte; 16];

/// The linear functions of the witness that the AES constraints multiply.
struct Wires {
    /// The two key bits that may not both be set.
    low_key_bits: [Gf128; 2],
    /// For each inversion `y = 1 / x` of a secret key schedule: `x`, `x^2`, `y` and `y^2`.
    key_inversions: Vec<[Gf128; 4]>,
    /// For each byte of rounds 1, 3, ..., 9: the conjugates of the S-box's input.
    forward: Vec<[Gf128; 8]>,
    /// For the same bytes: the round key.
    round_keys: Vec<[Gf128; 1]>,
    /// For each byte of rounds 2, 4, ..., 10: the conjugates of the inversion's output.
    backward: Vec<[Gf128; 8]>,
}

impl Wires {
    /// The linear part of Figs. 7.14 to 7.18, where `one` stands for the constant 1.
    fn new(key: &PublicKey, witness: &[Gf128], one: Gf128) -> Self {
        let mut wires = Self {
            low_key_bits: [witness[0], witness[1]],
            key_inversions: Vec::with_capacity(40),
            forward: Vec::with_capacity(80),
            round_keys: Vec::with_capacity(80),
            backward: Vec::with_capacity(80),
        };
        let bases = bases();
        let (round_keys, input, output) = wires.encryption(key, &bases, witness, one);

        // The witness ends with four states.
        let (first, mut state) = (witness.len() / 8 - 64, input);
        for pair in 0..5 {
            let shifted = if pair < 4 {
                read_state(witness, first + 16 * pair)
            } else {
                add_states(&output, &round_keys[10])
            };
            for i in 0..16 {
                wires.forward.push(conjugates(&bases, add(state[i], round_keys[2 * pair][i])));
                wires.round_keys.push(conjugates(&bases, round_keys[2 * pair + 1][i]));
                // Undoing ShiftRows takes byte i from position 13 i.
                wires.backward.push(conjugates(&bases, inverse_affine(shifted[13 * i % 16], one)));
            }
            state = mix_bits(&shifted);
        }
        wires
    }

    /// The round keys, the plaintext and the ciphertext.
    fn encryption(
        &mut self,
        key: &PublicKey,
        bases: &Bases,
        witness: &[Gf128],
        one: Gf128,
    ) -> ([State; 11], State, State) {
        let y = constant_state(&key.y, one);
        if key.scheme.params.even_mansour {
            let k = read_state(witness, 0);
            (public_round_keys(&key.x, one), k, add_states(&k, &y))
        } else {
            (self.expand_key(bases, witness, one), constant_state(&key.x, one), y)
        }
    }

    /// The round keys of a secret key schedule, whose inversions it records.
    fn expand_key(&mut self, bases: &Bases, witness: &[Gf128], one: Gf128) -> [State; 11] {
        let mut round_keys = [read_state(witness, 0); 11];
        for round in 0..10 {
            let previous = round_keys[round];
            let mut current = previous;
            for i in 0..16 {
                current[i] = if i < 4 {
                    read_byte(witness, 16 + 4 * round + i)
                } else {
                    add(previous[i], current[i - 4])
                };
            }
            for i in 0..4 {
                let rcon = constant(if i == 0 { RCON[round] } else { 0 }, one);
                let x = conjugates::<2>(bases, previous[12 + (i + 1) % 4]);
                let y = conjugates::<2>(bases, inverse_affine(add(add(current[i], previous[i]), rcon), one));
                self.key_inversions.push([x[0], x[1], y[0], y[1]]);
            }
            round_keys[round + 1] = current;
        }
        round_keys
    }

    /// `self + x * other`.
    fn plus_multiple(&self, other: &Self, x: Gf128) -> Self {
        Self {
            low_key_bits: plus_multiple(self.low_key_bits, &other.low_key_bits, x),
            key_inversions: combine(&self.key_inversions, &other.key_inversions, x),
            forward: combine(&self.forward, &other.forward, x),
            round_keys: combine(&self.round_keys, &other.round_keys, x),
            backward: combine(&self.backward, &other.backward, x),
        }
    }

    /// The values of the constraints of Fig. 7.18, each raised to degree 7 by powers of `one`.
    fn constraints(&self, one: Gf128) -> Vec<Gf128> {
        let power = powers(one);
        let mut out = Vec::with_capacity(1 + 2 * self.key_inversions.len() + self.forward.len());
        out.push(self.low_key_bits[0] * self.low_key_bits[1] * power[5]);
        for i in 0..self.key_inversions.len() {
            let [x, x_squared, y, y_squared] = self.key_inversions[i];
            out.push(Gf128::dot(&[x_squared, x], &[y, one]) * power[5]);
            out.push(Gf128::dot(&[y_squared, y], &[x, one]) * power[5]);
        }
        let (basis, mut zeta) = (powers(ALPHA), [Gf128::ZERO; 9]);
        for i in 0..9 {
            zeta[i] = Gf128::dot(&basis, &constant(ZETA[i], Gf128::ONE));
        }
        let sbox_constant = zeta[8] * power[7];
        for pair in 0..self.forward.len() / 16 {
            let mut shifted = [Gf128::ZERO; 16];
            for i in 0..16 {
                // ShiftRows takes byte i from position 5 i.
                shifted[i] = linear_sbox(&self.forward[16 * pair + 5 * i % 16], &zeta) ^ sbox_constant;
            }
            let mixed = mix_elements(&shifted);
            for i in 0..16 {
                let y = &self.backward[16 * pair + i];
                let inverse = (y[1] * (y[2] * y[3])) * ((y[4] * y[5]) * (y[6] * y[7]));
                out.push(inverse ^ mixed[i] ^ (self.round_keys[16 * pair + i][0] * power[6]));
            }
        }
        out
    }
}

/// Byte number `i` of the witness.
fn read_byte(witness: &[Gf128], i: usize) -> Byte {
    let mut byte = [Gf128::ZERO; 8];
    byte.copy_from_slice(&witness[8 * i..8 * i + 8]);
    byte
}

/// The sixteen bytes from number `first` on.
fn read_state(witness: &[Gf128], first: usize) -> State {
    let mut state = [[Gf128::ZERO; 8]; 16];
    for i in 0..16 {
        state[i] = read_byte(witness, first + i);
    }
    state
}

/// A public byte.
fn constant(byte: u8, one: Gf128) -> Byte {
    let mut bits = [Gf128::ZERO; 8];
    for i in 0..8 {
        bits[i] = one.times_bit(byte >> i & 1 == 1);
    }
    bits
}

fn constant_state(bytes: &[u8; 16], one: Gf128) -> State {
    let mut state = [[Gf128::ZERO; 8]; 16];
    for i in 0..16 {
        state[i] = constant(bytes[i], one);
    }
    state
}

fn public_round_keys(key: &[u8; 16], one: Gf128) -> [State; 11] {
    let cipher = Aes128::new(Gf128::from_bytes(*key));
    let mut round_keys = [[[Gf128::ZERO; 8]; 16]; 11];
    for round in 0..11 {
        round_keys[round] = constant_state(&cipher.round_keys()[round].to_bytes(), one);
    }
    round_keys
}

/// The inverse of the S-box's affine map (Fig. 7.6).
fn inverse_affine(x: Byte, one: Gf128) -> Byte {
    let mut y = x;
    for i in 0..8 {
        y[i] = x[(i + 7) % 8] ^ x[(i + 5) % 8] ^ x[(i + 2) % 8];
    }
    y[0] ^= one;
    y[2] ^= one;
    y
}

/// The S-box without its constant (Fig. 7.7): the sum over `i` of `zeta[i]` times all conjugates
/// of the input but the `i`-th.
fn linear_sbox(x: &[Gf128; 8], zeta: &[Gf128; 9]) -> Gf128 {
    let (a, b) = (join((x[0], zeta[0]), (x[1], zeta[1])), join((x[2], zeta[2]), (x[3], zeta[3])));
    let (c, d) = (join((x[4], zeta[4]), (x[5], zeta[5])), join((x[6], zeta[6]), (x[7], zeta[7])));
    join(join(a, b), join(c, d)).1
}

/// A pair is a product of conjugates and the corresponding partial sum.
#[inline]
fn join((p, f): (Gf128, Gf128), (q, g): (Gf128, Gf128)) -> (Gf128, Gf128) {
    (p * q, Gf128::dot(&[f, g], &[q, p]))
}

/// The position that lies `rows` places further round the column of position `i`.
const fn below(i: usize, rows: usize) -> usize {
    i - i % 4 + (i + rows) % 4
}

/// MixColumns on committed bits (Fig. 7.9).
fn mix_bits(state: &State) -> State {
    let mut mixed = *state;
    for i in 0..16 {
        let b = add(state[i], state[below(i, 1)]);
        let doubled = [b[7], b[0] ^ b[7], b[1], b[2] ^ b[7], b[3] ^ b[7], b[4], b[5], b[6]];
        mixed[i] = add(add(doubled, state[below(i, 1)]), add(state[below(i, 2)], state[below(i, 3)]));
    }
    mixed
}

/// MixColumns on field elements (Fig. 7.8).
fn mix_elements(state: &[Gf128; 16]) -> [Gf128; 16] {
    let mut mixed = *state;
    for i in 0..16 {
        let doubled = (state[i] ^ state[below(i, 1)]) * ALPHA;
        mixed[i] = doubled ^ state[below(i, 1)] ^ state[below(i, 2)] ^ state[below(i, 3)];
    }
    mixed
}

/// Entry `i` of row `j` is `ALPHA^(i * 2^j)`.
type Bases = [[Gf128; 8]; 8];

fn bases() -> Bases {
    let (mut bases, mut root) = ([[Gf128::ZERO; 8]; 8], ALPHA);
    for j in 0..8 {
        bases[j] = powers(root);
        root = root * root;
    }
    bases
}

/// `x, x^2, x^4, ...` for the element `x` of the AES field with these bits (Fig. 7.5).
fn conjugates<const N: usize>(bases: &Bases, bits: Byte) -> [Gf128; N] {
    let mut out = [Gf128::ZERO; N];
    for j in 0..N {
        out[j] = Gf128::dot(&bases[j], &bits);
    }
    out
}

/// The image of a byte of the AES field in GF(2^128) (ByteCombine, Fig. 3.4).
pub fn embed(byte: u8) -> Gf128 {
    Gf128::dot(&powers(ALPHA), &constant(byte, Gf128::ONE))
}

fn powers(x: Gf128) -> [Gf128; 8] {
    let mut powers = [Gf128::ONE; 8];
    for i in 1..8 {
        powers[i] = powers[i - 1] * x;
    }
    powers
}

#[inline]
fn add<const N: usize>(mut a: [Gf128; N], b: [Gf128; N]) -> [Gf128; N] {
    for i in 0..N {
        a[i] ^= b[i];
    }
    a
}

#[inline]
fn plus_multiple<const N: usize>(mut a: [Gf128; N], b: &[Gf128; N], x: Gf128) -> [Gf128; N] {
    for i in 0..N {
        a[i] ^= x * b[i];
    }
    a
}

fn combine<const N: usize>(a: &[[Gf128; N]], b: &[[Gf128; N]], x: Gf128) -> Vec<[Gf128; N]> {
    let mut out = Vec::with_capacity(a.len());
    for i in 0..a.len() {
        out.push(plus_multiple(a[i], &b[i], x));
    }
    out
}

fn add_states(a: &State, b: &State) -> State {
    let mut sum = *a;
    for i in 0..16 {
        sum[i] = add(a[i], b[i]);
    }
    sum
}

/// Row `j` maps a polynomial's values at the points 0 to 6 to its coefficient of `X^j`.
const INTERPOLATION: [[Gf128; DEGREE]; DEGREE] = [
    [Gf128::new(1), Gf128::new(0), Gf128::new(0), Gf128::new(0), Gf128::new(0), Gf128::new(0), Gf128::new(0)],
    [
        Gf128::new(0x9555555555555555555555555555551d),
        Gf128::new(0x6db6db6db6db6db6db6db6db6db6db5b),
        Gf128::new(0xedb6db6db6db6db6db6db6db6db6db19),
        Gf128::new(0x924924924924924924924924924924d8),
        Gf128::new(0xadb6db6db6db6db6db6db6db6db6db38),
        Gf128::new(0x38e38e38e38e38e38e38e38e38e38e24),
        Gf128::new(0x1249249249249249249249249249249b),
    ],
    [
        Gf128::new(0xeaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd),
        Gf128::new(0x1249249249249249249249249249249b),
        Gf128::new(0xd6db6db6db6db6db6db6db6db6db6ddf),
        Gf128::new(0xe85e85e85e85e85e85e85e85e85e859e),
        Gf128::new(0x24924924924924924924924924924936),
        Gf128::new(0x36db6db6db6db6db6db6db6db6db6dad),
        Gf128::new(0xd42f42f42f42f42f42f42f42f42f429c),
    ],
    [
        Gf128::new(0x7222222222222222222222222222221a),
        Gf128::new(0x6db6db6db6db6db6db6db6db6db6db5a),
        Gf128::new(0x8b6db6db6db6db6db6db6db6db6db69d),
        Gf128::new(0x94f94f94f94f94f94f94f94f94f94fdd),
        Gf128::new(0xe6db6db6db6db6db6db6db6db6db6dc7),
        Gf128::new(0xf94f94f94f94f94f94f94f94f94f9487),
        Gf128::new(0x1f94f94f94f94f94f94f94f94f94f940),
    ],
    [
        Gf128::new(0xcbbbbbbbbbbbbbbbbbbbbbbbbbbbbbdc),
        Gf128::new(0xd42f42f42f42f42f42f42f42f42f429c),
        Gf128::new(0x371c71c71c71c71c71c71c71c71c71dc),
        Gf128::new(0x69f29f29f29f29f29f29f29f29f29f1c),
        Gf128::new(0x2e85e85e85e85e85e85e85e85e85e849),
        Gf128::new(0xb60d60d60d60d60d60d60d60d60d608e),
        Gf128::new(0xd9f29f29f29f29f29f29f29f29f29f47),
    ],
    [
        Gf128::new(0x988888888888888888888888888888c7),
        Gf128::new(0x871c71c71c71c71c71c71c71c71c7187),
        Gf128::new(0xe6db6db6db6db6db6db6db6db6db6dc7),
        Gf128::new(0xf94f94f94f94f94f94f94f94f94f9487),
        Gf128::new(0x61c71c71c71c71c71c71c71c71c71c40),
        Gf128::new(0x7e53e53e53e53e53e53e53e53e53e500),
        Gf128::new(0x1f94f94f94f94f94f94f94f94f94f940),
    ],
    [
        Gf128::new(0x5eeeeeeeeeeeeeeeeeeeeeeeeeeeeec0),
        Gf128::new(0x417a17a17a17a17a17a17a17a17a1780),
        Gf128::new(0x61c71c71c71c71c71c71c71c71c71c40),
        Gf128::new(0x7e53e53e53e53e53e53e53e53e53e500),
        Gf128::new(0x20bd0bd0bd0bd0bd0bd0bd0bd0bd0bc0),
        Gf128::new(0x3f29f29f29f29f29f29f29f29f29f280),
        Gf128::new(0x1f94f94f94f94f94f94f94f94f94f940),
    ],
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn interpolation_inverts_evaluation() {
        for (j, k) in (0..DEGREE).flat_map(|j| (0..DEGREE).map(move |k| (j, k))) {
            let values = std::array::from_fn(|point| powers(Gf128::new(point as u128))[k]);
            assert_eq!(Gf128::dot(&INTERPOLATION[j], &values), Gf128::new(u128::from(j == k)));
        }
    }
}
