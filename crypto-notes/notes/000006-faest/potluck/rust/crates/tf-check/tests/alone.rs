//! The check with a committee of one, whose shares are the values themselves.

use tf_check::gates::product::{GATE, Z};
use tf_check::gates::{chi, inverse};
use tf_check::tower::{Sliced, add, mul, part};
use tf_check::{Committee, Gate, Layer, Shares, Transcript, Vector, Wire};
use tf_core::{BitMatrix, Gf128, Prg};
use tf_net::{Error, Result};

struct Alone {
    coins: Prg,
    random: Prg,
    drawn: Vec<Gf128>,
    opened: Vec<Gf128>,
    /// The number of elements in each toss and each resharing.
    sizes: Vec<usize>,
    /// What it adds to the claimed sum in the last opening.
    error: Gf128,
}

impl Alone {
    fn new(random: u8, error: Gf128) -> Self {
        let [coins, random] = [4, random].map(|seed| Prg::new([seed; 32]));
        Self { coins, random, drawn: Vec::new(), opened: Vec::new(), sizes: Vec::new(), error }
    }
}

impl Committee for Alone {
    fn random(&mut self, count: usize) -> Result<Shares> {
        self.drawn = (0..count).map(|_| self.random.gf128()).collect();
        Ok(vec![self.drawn.clone()])
    }

    fn toss(&mut self, count: usize) -> Result<Vec<Gf128>> {
        self.sizes.push(count);
        Ok((0..count).map(|_| self.coins.gf128()).collect())
    }

    fn reshare(&mut self, additive: Vec<Gf128>) -> Result<Shares> {
        self.sizes.push(additive.len());
        Ok(vec![additive])
    }

    fn open(&mut self, mut shares: Shares) -> Result<Vec<Gf128>> {
        *shares[0].last_mut().unwrap() ^= self.error;
        self.opened = shares.remove(0);
        Ok(self.opened.clone())
    }
}

/// Checks `tiles` tiles of zeros, with the same wrong product in each of the `wrong` ones.
fn is_rejected(tiles: usize, wrong: &[usize], error: Gf128) -> bool {
    const GATES: usize = 64;
    let mut transcript = Transcript::default();
    let mut layer = transcript.add(&GATE, tiles * GATES * Vector::LANES);
    wrong.iter().for_each(|tile| Vector::words_mut(layer.wire::<4>(tile * GATES, Z))[0] = 1);
    let result = tf_check::verify(&mut Alone::new(5, error), vec![transcript]);
    matches!(result, Err(Error::Abort("products")))
}

#[test]
fn equal_errors_in_distant_tiles_do_not_cancel() {
    assert!(!is_rejected(513, &[], Gf128::ZERO));
    assert!((0..=9).all(|power| is_rejected((1 << power) + 1, &[0, 1 << power], Gf128::ZERO)));
}

#[test]
fn every_bit_of_the_last_equation_is_compared() {
    assert!(!is_rejected(1, &[], Gf128::ZERO));
    assert!((0..128).all(|bit| is_rejected(1, &[], Gf128::new(1 << bit))));
}

/// With the coins and the operands unchanged, each opened entry moves with a random element of its
/// own: by that element in `v`, and by a multiple of it, the same for 16 entries, in `u`.
#[test]
fn the_last_opening_is_masked_by_the_random_parts() {
    // One, several and the most blocks of a last step, and more, which takes an earlier step.
    for blocks in [1, 5, 64, 65] {
        let [first, second] = [5, 6].map(|random| {
            let (mut transcript, mut operands) = (Transcript::default(), Prg::new([7; 32]));
            let products = (0..blocks * Vector::LANES).map(|_| operands.blocks()).map(|[x, y]| [x, y, x * y]);
            transcript.large_products.extend(products);
            let mut committee = Alone::new(random, Gf128::ZERO);
            tf_check::verify(&mut committee, vec![transcript]).unwrap();
            committee
        });
        let sum = |a: &[Gf128], b: &[Gf128]| a.iter().zip(b).map(|(&a, &b)| a ^ b).collect::<Vec<_>>();
        let (moved, cause) = (sum(&first.opened, &second.opened), sum(&first.drawn, &second.drawn));
        let length = cause.len() / 2;
        assert_eq!(moved.len(), 2 * length + 1);
        assert_eq!(moved[length..2 * length], cause[length..]);
        for (moved, cause) in moved[..length].chunks(16).zip(cause.chunks(16)) {
            let scale = moved[0] * cause[0].inverse();
            assert!(
                scale != Gf128::ZERO
                    && moved.iter().zip(cause).all(|(&moved, &cause)| moved == scale * cause)
            );
        }
    }
}

fn coordinates<'a>(layer: &'a mut Layer, index: usize, wire: Wire) -> &'a mut [Vector] {
    if wire.width == 2 { layer.wire::<2>(index, wire) } else { layer.wire::<4>(index, wire) }
}

/// Checks two layers of right gates on random operands, with 64 lanes of one coordinate flipped in the given group and wire.
fn accepts(gate: &'static Gate, fault: Option<(usize, Wire)>) -> bool {
    let (mut transcript, mut coins) = (Transcript::default(), Prg::new([8; 32]));
    for (first, groups) in [(0, 3), (3, 70)] {
        let layer = &mut transcript.add(gate, groups * Vector::LANES);
        for index in 0..groups {
            for &wire in gate.operands {
                coins.fill(tf_core::bits::bytes_mut(Vector::words_mut(coordinates(layer, index, wire))));
            }
            for relation in gate.relations {
                let mut read = |wire| -> Sliced {
                    let value = coordinates(layer, index, wire);
                    std::array::from_fn(|bit| value.get(bit).copied().unwrap_or(Vector::ZERO))
                };
                let value = relation.products.iter().fold([Vector::ZERO; 4], |sum, &(c, x, y)| {
                    let c: Sliced =
                        [0, 1, 2, 3].map(|bit| Vector::from_words([!0 * (c >> bit & 1) as u64; 8]));
                    add(sum, mul(mul(c, read(x)), read(y)))
                });
                let result = coordinates(layer, index, relation.result);
                result.copy_from_slice(&value[..result.len()]);
            }
            if let Some((_, wire)) = fault.filter(|fault| fault.0 == first + index) {
                Vector::words_mut(coordinates(layer, index, wire))[9] ^= !0;
            }
        }
    }
    tf_check::verify(&mut Alone::new(5, Gf128::ZERO), vec![transcript]).is_ok()
}

#[test]
fn every_wire_of_every_gate_is_checked() {
    for gate in [&GATE, &chi::GATE, &inverse::GATE] {
        assert!(accepts(gate, None));
        let wires = gate.relations.iter().map(|relation| &relation.result).chain(gate.operands);
        for (group, &wire) in [0, 3, 63, 64, 72].into_iter().cycle().zip(wires) {
            assert!(!accepts(gate, Some((group, wire))));
        }
    }
}

#[test]
fn rows_are_loaded_and_stored_where_they_exist() {
    let source = Prg::new([9; 32]).matrix(7, 19 * 64);
    let mut target = BitMatrix::zero(7, 19 * 64);
    for (first, index) in [1, 4].into_iter().flat_map(|first| [0, 1, 2].map(|index| (first, index))) {
        let mut rows = Vector::load_rows::<4>(&source, first, index);
        for (row, words) in (first..).zip(Vector::words(&rows).chunks(8)) {
            let word = |i| (row < 7).then(|| source.row(row).get(8 * index + i).copied()).flatten();
            assert_eq!(words, (0..8).map(|i| word(i).unwrap_or(0)).collect::<Vec<_>>());
        }
        assert_eq!(Vector::words(&rows).len(), 32);
        assert_eq!([Vector::words_mut(&mut rows).len(), Vector::elements_mut(&mut rows).len()], [32, 16]);
        Vector::store_rows(&mut target, first, index, rows);
    }
    assert_eq!(target, BitMatrix::from_fn(7, 19 * 64, |row, lane| row > 0 && source.get(row, lane)));
    let [a, b] = [1, 2].map(|word| Vector::from_words([word; 8]));
    assert_eq!(Vector::words(&part::<2, 2>([a, b], 1)), Vector::words(&[b, Vector::ZERO]));
}

/// With a coin too few, θ would also serve as a weight. The bound on the folds assumes these parts.
#[test]
fn the_steps_have_the_sizes_that_the_bounds_assume() {
    let (mut transcript, mut committee) = (Transcript::default(), Alone::new(5, Gf128::ZERO));
    transcript.add(&GATE, 65 * Vector::LANES);
    transcript.large_products.resize(255 * Vector::LANES, Default::default());
    assert_eq!(transcript.bytes(), 65 * 12 * 64 + 255 * 512 * 48);
    tf_check::verify(&mut committee, vec![transcript]).unwrap();
    // θ, four runs, one relation, two tiles and 255 blocks; the grid outside the gates and its point;
    // then folds of 4, 8 and 33 parts.
    assert_eq!(committee.sizes, [1 + 4 + 1 + 2 + 255, 15 * 15 - 8 * 8, 2, 9, 3, 35, 7, 560, 32]);
    assert_eq!(tf_core::tally::take()["check folds"], 3);
}
