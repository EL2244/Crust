//! SHAKE128 on secret inputs.
//!
//! The states of `n` instances form a matrix of 5 rows, as [`Abb::chi`] wants them: Keccak word
//! `(x, y)` of instance `i` is word `y * n + i` of row `x`. This wastes no lanes for any `n`, and
//! the rotations of steps theta and rho are rotations of machine words.
//!
//! A round has 1600 ANDs, but the first needs only those with two secret operands and the last
//! two only those that reach the output. For FAEST's H5 that leaves 34 982 of 38 400.

use crate::rounds::RoundPrice;
use std::array::from_fn;
use tf_core::bits::{bytes_mut, xor_bits, xor_into};
use tf_core::shake::{ROTATIONS, ROUND_CONSTANTS};
use tf_core::sliced::{self, Wide};
use tf_core::{BitMatrix, ct};
use tf_mpc::{Abb, Field, Product, Result, Shared};

/// The rate of SHAKE128 in bytes.
const RATE: usize = 168;
const ROUNDS: usize = ROUND_CONSTANTS.len();

/// A round with more ANDs than this evaluates all of chi, which backends do more cheaply per AND.
const SPARSE_LIMIT: usize = 1400;

/// One state, or a set of positions in a state, with word `(x, y)` at index `x + 5 * y`.
type Words = [u64; 25];

/// Row `i` of the result is the first `output_bits` bits of
/// `SHAKE128(prefix[i] || secret[i] || suffix)`. Takes 24 rounds, or 13 if `price` allows.
///
/// The parts of the input are whole bytes, and input and output must each fit in one block.
pub fn shake128<A: Abb + ?Sized>(
    abb: &mut A,
    price: RoundPrice,
    prefix: &BitMatrix,
    secret: &Shared,
    suffix: &[u8],
    output_bits: usize,
) -> Result<Shared> {
    let instances = secret.rows();
    let suffix_start = (prefix.lanes() + secret.lanes()) / 8;
    assert!(prefix.rows() == instances && (prefix.lanes() | secret.lanes()).is_multiple_of(8));
    assert!(suffix_start + suffix.len() < RATE && output_bits <= 8 * RATE);

    // Up to the first chi, the state is kept as the sum of a public and a secret part.
    let mut public = states(instances, |i, words| {
        let block = bytes_mut(words);
        block[..prefix.lanes() / 8].copy_from_slice(prefix.row_bytes(i));
        block[suffix_start..][..suffix.len()].copy_from_slice(suffix);
        block[suffix_start + suffix.len()] ^= 0x1f;
        block[RATE - 1] ^= 0x80;
    });
    let mut state = secret.map(|plane| {
        states(instances, |i, words| xor_bits(words, prefix.lanes(), plane.row(i), 0..plane.lanes()))
    });
    theta_rho_pi(&mut public);

    let mut ands = ands_reaching(interval(0, output_bits));
    let secret_ands = ands_between(interval(prefix.lanes(), secret.lanes()));
    ands[0] = from_fn(|word| ands[0][word] & secret_ands[word]);

    state.planes_mut().iter_mut().for_each(theta_rho_pi);

    let done = if instances <= price.keccak_states() {
        state = all_but_last_round(abb, state, public)?;
        ROUNDS - 1
    } else {
        let image = partial_chi(abb, &state, &ands[0])?;
        state = shifted_chi(abb.one(), &state, image, &public);
        iota(state.planes_mut(), abb.one(), 0);
        1
    };
    for round in done..ROUNDS {
        state.planes_mut().iter_mut().for_each(theta_rho_pi);
        state = partial_chi(abb, &state, &ands[round])?;
        iota(state.planes_mut(), abb.one(), round);
    }

    Ok(state.map(|plane| {
        let mut output = BitMatrix::zero(instances, output_bits);
        for i in 0..instances {
            for (index, word) in output.row_mut(i).iter_mut().enumerate() {
                *word = plane.row(index % 5)[index / 5 * instances + i];
            }
        }
        output.clear_padding();
        output
    }))
}

/// Continues from `secret + public`, the input of the first chi, at two Keccak rounds per message.
///
/// The output of each odd round is revealed under a mask. The next chi then acts on a public value
/// plus a secret that was known from the start, so its products can all be made beforehand.
fn all_but_last_round<A: Abb + ?Sized>(abb: &mut A, secret: Shared, mut public: BitMatrix) -> Result<Shared> {
    let lanes = secret.lanes();
    let masks = (1..ROUNDS / 2).map(|_| abb.random(5, lanes)).collect::<Result<Vec<_>>>()?;
    let mut secrets: Vec<_> = std::iter::once(secret).chain(masks.iter().cloned()).collect();
    secrets[1..].iter_mut().flat_map(Shared::planes_mut).for_each(theta_rho_pi);
    let images = abb.chi(&Shared::concat(&secrets.iter().collect::<Vec<_>>()))?;
    let even_round = |one: &[bool], pair: usize, public: &BitMatrix| {
        let image = images.slice_lanes(pair * lanes..(pair + 1) * lanes);
        let mut state = shifted_chi(one, &secrets[pair], image, public);
        iota(state.planes_mut(), one, 2 * pair);
        state
    };
    for (pair, mask) in masks.into_iter().enumerate() {
        let mut state = even_round(abb.one(), pair, &public);
        state.planes_mut().iter_mut().for_each(theta_rho_pi);
        let [next, after] = [1, 2].map(|steps| state.select_rows((0..5).map(|x| along(x, steps))));
        let mask = mask ^ &state ^ &after;
        let [scalar, vector, mask] = &[next, after, mask].map(|rows| rows.reshape(1, 5 * lanes));
        public = abb.mul_masked(Product { field: Field::Gf2, scalar, vector }, mask)?.reshape(5, lanes);
        iota(std::slice::from_mut(&mut public), &[true], 2 * pair + 1);
        theta_rho_pi(&mut public);
    }
    Ok(even_round(abb.one(), ROUNDS / 2 - 1, &public))
}

/// Chi of `secret + public`, given the `image` of `secret`. The cross terms are linear in `secret`.
fn shifted_chi(one: &[bool], secret: &Shared, mut image: Shared, public: &BitMatrix) -> Shared {
    for (image, secret) in image.planes_mut().iter_mut().zip(secret.planes()) {
        add_products(image, secret, public);
        add_products(image, public, secret);
    }
    let mut public_image = linear_part(public);
    add_products(&mut public_image, public, public);
    image.add_public(one, &public_image);
    image
}

/// Adds the round constant to every instance.
fn iota(planes: &mut [BitMatrix], one: &[bool], round: usize) {
    for (plane, &one) in planes.iter_mut().zip(one) {
        let (instances, constant) = (plane.stride() / 5, ROUND_CONSTANTS[round] & ct::mask(one));
        plane.row_mut(0)[..instances].iter_mut().for_each(|word| *word ^= constant);
    }
}

/// Lays out the states that `fill(i, &mut zero_state)` describes.
fn states(instances: usize, fill: impl Fn(usize, &mut Words)) -> BitMatrix {
    let mut out = BitMatrix::zero(5, 320 * instances);
    for i in 0..instances {
        let mut words = [0; 25];
        fill(i, &mut words);
        for (index, &word) in words.iter().enumerate() {
            out.row_mut(index % 5)[index / 5 * instances + i] = word;
        }
    }
    out
}

/// The index of the word `steps` places further along the same Keccak row.
const fn along(word: usize, steps: usize) -> usize {
    word - word % 5 + (word + steps) % 5
}

/// The index of the word that step pi moves to index `word`.
const fn pi_source(word: usize) -> usize {
    let (x, y) = (word % 5, word / 5);
    (x + 3 * y) % 5 + 5 * x
}

/// The linear steps of a round, on every instance.
fn theta_rho_pi(states: &mut BitMatrix) {
    let instances = states.stride() / 5;
    for window in sliced::windows(instances) {
        let (mut words, mut parity) = ([[Wide::ZERO; 5]; 5], [Wide::ZERO; 5]);
        for y in 0..5 {
            words[y] = window.shifted(y * instances).load(states);
            parity = from_fn(|x| parity[x] ^ words[y][x]);
        }
        let theta: [_; 5] = from_fn(|x| parity[(x + 4) % 5] ^ parity[(x + 1) % 5].rotate_left(1));
        for y in 0..5 {
            let mut moved = [Wide::ZERO; 5];
            for x in 0..5 {
                let source = pi_source(x + 5 * y);
                moved[x] = (words[x][source % 5] ^ theta[source % 5]).rotate_left(ROTATIONS[source]);
            }
            window.shifted(y * instances).store(states, moved);
        }
    }
}

/// Chi without its products: `x[i] + x[i + 2]`.
fn linear_part(states: &BitMatrix) -> BitMatrix {
    let mut out = states.clone();
    (0..5).for_each(|x| xor_into(out.row_mut(x), states.row(along(x, 2))));
    out
}

/// `target[i] += left[i + 1] * right[i + 2]`.
fn add_products(target: &mut BitMatrix, left: &BitMatrix, right: &BitMatrix) {
    for x in 0..5 {
        let operands = left.row(along(x, 1)).iter().zip(right.row(along(x, 2)));
        target.row_mut(x).iter_mut().zip(operands).for_each(|(word, (a, b))| *word ^= a & b);
    }
}

/// Chi, except that the product `x[i + 1] * x[i + 2]` may be left out at positions outside `ands`.
fn partial_chi<A: Abb + ?Sized>(abb: &mut A, state: &Shared, ands: &Words) -> Result<Shared> {
    let instances = state.lanes() / 320;
    let count: usize = ands.iter().map(|word| word.count_ones() as usize).sum();
    if count > SPARSE_LIMIT {
        return abb.chi(state);
    }

    let packing = Packing::new(ands, instances);
    let [scalar, vector] = &[1, 2].map(|steps| state.map(|plane| packing.gather(plane, steps)));
    let products = abb.mul(&[Product { field: Field::Gf2, scalar, vector }])?;
    Ok(Shared::combine(&[state, &products[0]], |planes| packing.scatter(planes[1], linear_part(planes[0]))))
}

/// Moves a set of positions of every state into one row without gaps, and back.
///
/// Each state's bits are squeezed into as few words as possible. The row holds the first word of
/// every state, then the second, and so on, and finally the bits that do not fill a word.
struct Packing {
    instances: usize,
    /// The number of positions.
    count: usize,
    pieces: Vec<Piece>,
}

/// Neighbouring positions that move together.
struct Piece {
    word: usize,
    mask: u64,
    packed_word: usize,
    rotation: u32,
}

impl Packing {
    fn new(positions: &Words, instances: usize) -> Self {
        let (mut count, mut pieces) = (0, Vec::new());
        for (word, &(mut left)) in positions.iter().enumerate() {
            while left != 0 {
                let (from, to) = (left.trailing_zeros(), (count % 64) as u32);
                let length = (left >> from).trailing_ones().min(64 - to);
                let mask = u64::MAX >> (64 - length) << from;
                pieces.push(Piece { word, mask, packed_word: count / 64, rotation: 64 + to - from });
                (left, count) = (left ^ mask, count + length as usize);
            }
        }
        Self { instances, count, pieces }
    }

    /// The bits that lie `steps` places further along the Keccak row than the positions.
    fn gather(&self, states: &BitMatrix, steps: usize) -> BitMatrix {
        let (n, whole, rest) = (self.instances, self.count / 64, self.count % 64);
        let mut packed = BitMatrix::zero(whole + 1, 64 * n);
        for &Piece { word, mask, packed_word, rotation } in &self.pieces {
            let pairs =
                packed.row_mut(packed_word).iter_mut().zip(&states.row((word + steps) % 5)[word / 5 * n..]);
            pairs.for_each(|(target, source)| *target ^= (source & mask).rotate_left(rotation));
        }
        let mut row = BitMatrix::zero(1, self.count * n);
        let (body, tail) = row.words_mut().split_at_mut(whole * n);
        body.copy_from_slice(&packed.words()[..whole * n]);
        (0..n).for_each(|i| xor_bits(tail, i * rest, &packed.row(whole)[i..], 0..rest));
        row
    }

    /// Adds `row` to the positions of `states`.
    fn scatter(&self, row: &BitMatrix, mut states: BitMatrix) -> BitMatrix {
        let (n, whole, rest) = (self.instances, self.count / 64, self.count % 64);
        let (body, tail) = row.words().split_at(whole * n);
        let mut last = vec![0; n];
        (0..n).for_each(|i| xor_bits(&mut last[i..], 0, tail, i * rest..(i + 1) * rest));
        for &Piece { word, mask, packed_word, rotation } in &self.pieces {
            let packed = if packed_word < whole { &body[packed_word * n..][..n] } else { &last };
            let pairs = states.row_mut(word % 5)[word / 5 * n..].iter_mut().zip(packed);
            pairs.for_each(|(target, source)| *target ^= source.rotate_right(rotation) & mask);
        }
        states
    }
}

/// The `length` positions from bit `start` of the state.
fn interval(start: usize, length: usize) -> Words {
    let mut set = [0; 25];
    xor_bits(&mut set, start, &[u64::MAX; 25], 0..length);
    set
}

/// The columns that contain a member of `set`.
fn columns(set: &Words) -> [u64; 5] {
    from_fn(|x| (0..5).fold(0, |any, y| any | set[x + 5 * y]))
}

/// The ANDs of the first round in which both operands depend on the positions `input`.
fn ands_between(input: Words) -> Words {
    let columns = columns(&input);
    let after_theta =
        |word: usize| input[word] | columns[(word + 4) % 5] | columns[(word + 1) % 5].rotate_left(1);
    let after_pi = |word| after_theta(pi_source(word)).rotate_left(ROTATIONS[pi_source(word)]);
    from_fn(|word| after_pi(along(word, 1)) & after_pi(along(word, 2)))
}

/// For each round, the ANDs on which the positions `needed` of the final state depend.
fn ands_reaching(mut needed: Words) -> [Words; ROUNDS] {
    let mut ands = [[0; 25]; ROUNDS];
    for round in (0..ROUNDS).rev() {
        ands[round] = needed;
        let mut before_rho = [0; 25];
        for word in 0..25 {
            let before_chi = needed[word] | needed[along(word, 4)] | needed[along(word, 3)];
            before_rho[pi_source(word)] = before_chi.rotate_right(ROTATIONS[pi_source(word)]);
        }
        let columns = columns(&before_rho);
        needed = from_fn(|word| {
            before_rho[word] | columns[(word + 1) % 5] | columns[(word + 4) % 5].rotate_right(1)
        });
    }
    ands
}
