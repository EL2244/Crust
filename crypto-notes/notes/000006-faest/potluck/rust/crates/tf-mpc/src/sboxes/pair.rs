//! Two layers of S-boxes in one round, at about twenty times the traffic of two masked layers.
//!
//! The first layer is local, given every monomial in the bits of its input mask. That leaves a share
//! of the second layer's input `x`. Write `x_k` for `x^(2^k)`, so that the inverse is `x_1 ... x_7`.
//! Take pads `s_1..s_6` and `t_0..t_6`, and let `s_0 = t_7 = 1` and `R_ij = s_(j-i)^(2^i)`. All learn
//!
//! ```text
//! e_k = s_k + s_(k-1) x_k                                  for k = 1..6,
//! f_i = sum of R_ij t_j + R_ij t_(j+1) x_(j+1) over j = i..6,  for i = 0..6.
//! ```
//!
//! Then `v_i = f_i + sum of e_(j-i)^(2^i) v_j over j > i` equals `t_i + x_(i+1) ... x_7`, so the inverse
//! has the mask `t_0` and the offset `v_0`.
//!
//! Each of these 34 products is revealed as three products in GF(16), each under its own coins, and the
//! pads are sums of those coins. Secrecy rests on an order in which every operand uses only earlier
//! coins: the first layer's output, `e_1` to `e_6`, then `f_6` down to `f_0`.

use super::bytes::{self, FROM_GF16, TO_GF16, image, power, times};
use crate::{Abb, Field, Product, Result, Shared};
use std::array::from_fn;
use std::ops::{BitXor, Range};
use std::sync::LazyLock;
use tf_core::{BitMatrix, sliced};

/// The rounds of preparation.
pub const ROUNDS: usize = 3;

/// The products that are revealed for the second layer: one for each `e_k`, then those of each `f_i`.
const TERMS: usize = 6 + 28;

/// The terms that sum to `f_i`.
fn terms_of_f(i: usize) -> Range<usize> {
    let start = 6 + (0..i).map(|earlier| 7 - earlier).sum::<usize>();
    start..start + 7 - i
}

/// The `(i, j, l)` for which neither factor of `R_ij t_l` is 1.
fn pad_products() -> impl Iterator<Item = (usize, usize, usize)> {
    (1..7).flat_map(|j| (0..j).flat_map(move |i| (j..7.min(j + 2)).map(move |l| (i, j, l))))
}

/// The monomials that are made in `round`, as sets of bits. Inversion has degree 7.
fn monomials(round: usize) -> impl Iterator<Item = usize> + Clone {
    (0..255usize).filter(move |set| set.count_ones().next_power_of_two() == 2 << round)
}

/// Public matrices. A product of bytes is three products in GF(16) (Karatsuba), held in 12 rows of
/// which row `3 * bit + part` belongs to product `part`.
struct Maps {
    /// From a byte to its three operands.
    split: BitMatrix,
    /// From the three products to the byte.
    join: BitMatrix,
    /// A right inverse of `join`.
    unjoin: BitMatrix,
    /// Entry `k` raises to the power `2^k`.
    frobenius: [BitMatrix; 8],
    /// From all monomials of a byte to its inverse.
    inverse: BitMatrix,
}

static MAPS: LazyLock<Maps> = LazyLock::new(|| {
    let to_byte =
        |inputs, byte: &dyn Fn(usize) -> u8| BitMatrix::from_fn(8, inputs, |bit, i| byte(i) >> bit & 1 == 1);
    let to_parts = |parts: fn(u8, u8) -> [u8; 3]| {
        BitMatrix::from_fn(12, 8, |row, i| {
            parts(TO_GF16[i] & 15, TO_GF16[i] >> 4)[row % 3] >> (row / 3) & 1 == 1
        })
    };
    let inverses: [u8; 256] = from_fn(|byte| power(byte as u8, 254));
    Maps {
        split: to_parts(|a, b| [a, b, a ^ b]),
        // (a + b x)(c + d x) = a c (1 + x) + b d (x + x^2) + (a + b)(c + d) x.
        join: to_byte(12, &|row| times(image(&FROM_GF16, 1 << (row / 3)), [3, 6, 2][row % 3])),
        unjoin: to_parts(|a, b| [a, 0, a ^ b]),
        frobenius: from_fn(|k| to_byte(8, &|i| power(1 << i, 1 << k))),
        inverse: to_byte(256, &|set| {
            (0..256).filter(|byte| byte & !set == 0).fold(0, |sum, byte| sum ^ inverses[byte])
        }),
    }
});

/// The first layer of a pair.
pub struct First {
    /// Row `set` is the product of those bits of the input mask.
    monomials: Shared,
    /// Hides the output, which is revealed as a product with 1.
    random: Shared,
}

impl First {
    /// Takes the mask of the layer's input, and also returns that of its output.
    pub fn new(abb: &mut dyn Abb, input: &Shared) -> Result<(Self, Shared)> {
        let mut monomials = Shared::zero(abb.one().len(), 256, input.lanes());
        set_rows(&mut monomials, 0..1, &one(abb, input.lanes()));
        set_rows(&mut monomials, (0..8).map(|bit| 1 << bit), input);
        let random = abb.random(12, input.lanes())?;
        let output = random.mix_rows(&MAPS.join);
        Ok((Self { monomials, random }, output))
    }

    /// The inverse of the input with this offset.
    fn look_up(&self, offset: &BitMatrix) -> Shared {
        assert_eq!(offset.lanes(), self.monomials.lanes());
        self.monomials.map(|plane| {
            let (mut shifted, stride) = (plane.clone(), plane.stride());
            for bit in 0..8 {
                for group in shifted.words_mut().chunks_exact_mut((2 * stride) << bit) {
                    let (without, with) = group.split_at_mut(stride << bit);
                    let terms = without.iter().zip(offset.row(bit).iter().cycle());
                    with.iter_mut().zip(terms).for_each(|(word, (rest, offset))| *word ^= rest & offset);
                }
            }
            shifted.mix_rows(&MAPS.inverse)
        })
    }
}

/// Both layers.
pub struct Pair {
    first: First,
    /// The mask of the second layer's input.
    input: Shared,
    /// Hides each term separately. The pads are sums of it.
    random: Shared,
    s: [Shared; 7],
    t: [Shared; 8],
    /// In the order of [`pad_products`].
    pad_products: Vec<Shared>,
}

impl Pair {
    /// Takes the mask of the second layer's input, and also returns that of its output.
    pub fn new(abb: &mut dyn Abb, first: First, input: &Shared) -> Result<(Self, Shared)> {
        let lanes = input.lanes();
        let random = abb.random(12, TERMS * lanes)?;
        let pads = cut(&random.mix_rows(&MAPS.join), lanes);
        let s = from_fn(|k| if k == 0 { one(abb, lanes) } else { pads[k - 1].clone() });
        let t: [_; 8] = from_fn(|i| if i == 7 { one(abb, lanes) } else { sum(&pads[terms_of_f(i)]) });
        let output = t[0].clone();
        Ok((Self { first, input: input.clone(), random, s, t, pad_products: Vec::new() }, output))
    }

    /// The products of one round of preparation.
    pub fn operands(&self, round: usize) -> Vec<(Field, [Shared; 2])> {
        let upper = |set: usize| (0..1 << round).fold(set, |set, _| set & (set - 1));
        let half = |lower: bool| {
            let rows = monomials(round).map(|set| if lower { set ^ upper(set) } else { upper(set) });
            let rows = self.first.monomials.select_rows(rows);
            rows.reshape(1, rows.rows() * rows.lanes())
        };
        let mut operands = vec![(Field::Gf2, [true, false].map(half))];
        if round == 0 {
            let (r, t): (Vec<_>, Vec<_>) =
                pad_products().map(|(i, j, l)| (self.r(i, j), self.t[l].clone())).unzip();
            operands.push((Field::Gf16, [r, t].map(|bytes| in_gf16(&concat(&bytes).mix_rows(&MAPS.split)))));
        }
        operands
    }

    /// Takes the results for [`operands`](Self::operands) from `results`.
    pub fn absorb(&mut self, round: usize, results: &mut impl Iterator<Item = Shared>) {
        let mut next = || results.next().expect("one result per product");
        let rows = next().reshape(monomials(round).count(), self.first.monomials.lanes());
        set_rows(&mut self.first.monomials, monomials(round), &rows);
        if round == 0 {
            self.pad_products = cut(&next().map(join), self.input.lanes());
        }
    }

    fn r(&self, i: usize, j: usize) -> Shared {
        self.s[j - i].mix_rows(&MAPS.frobenius[i])
    }

    /// `R_ij t_l`.
    fn rt(&self, i: usize, j: usize, l: usize) -> Shared {
        match pad_products().position(|indices| indices == (i, j, l)) {
            Some(index) => self.pad_products[index].clone(),
            None if i == j => self.t[l].clone(),
            None => self.r(i, j),
        }
    }

    /// The output offsets of both layers, given the first one's input offset and the affine map from
    /// its output offset to the second one's input offset.
    pub fn evaluate(
        self,
        abb: &mut dyn Abb,
        offset: &BitMatrix,
        between: impl Fn(&BitMatrix) -> BitMatrix,
    ) -> Result<[BitMatrix; 2]> {
        let (first_lanes, lanes) = (offset.lanes(), self.input.lanes());
        let inverse = self.first.look_up(offset);
        let constant = between(&BitMatrix::zero(8, first_lanes));
        let future_offset = self.first.random.mix_rows(&MAPS.join) ^ &inverse;
        let mut x = future_offset.map(|plane| between(plane) ^ &constant) ^ &self.input;
        abb.add_public(&mut x, &constant);
        let x = MAPS.frobenius.each_ref().map(|map| x.mix_rows(map));

        // Two factors and an addend per term. The pad of e_k or f_i comes from `random`.
        let zero = |lanes| Shared::zero(abb.one().len(), 8, lanes);
        let mut terms = vec![[one(abb, first_lanes), inverse, zero(first_lanes)]];
        terms.extend((1..7).map(|k| [self.s[k - 1].clone(), x[k].clone(), zero(lanes)]));
        for (i, j) in (0..7).flat_map(|i| (i..7).map(move |j| (i, j))) {
            let addend = if i == j { zero(lanes) } else { self.rt(i, j, j) };
            terms.push([self.rt(i, j, j + 1), x[j + 1].clone(), addend]);
        }
        let [left, right, addends] = from_fn(|column| concat(terms.iter().map(|term| &term[column])));
        let [scalar, vector] = &[left, right].map(|bytes| in_gf16(&bytes.mix_rows(&MAPS.split)));
        let mask = in_gf16(&(concat([&self.first.random, &self.random]) ^ &addends.mix_rows(&MAPS.unjoin)));
        let revealed = join(&abb.mul_masked(Product { field: Field::Gf16, scalar, vector }, &mask)?);

        let terms: [_; TERMS] =
            from_fn(|n| revealed.slice_lanes(first_lanes + n * lanes..first_lanes + (n + 1) * lanes));
        let mut v: [_; 7] = from_fn(|i| sum(&terms[terms_of_f(i)]));
        for (i, j) in (0..6).rev().flat_map(|i| (i + 1..7).map(move |j| (i, j))) {
            let e = terms[j - i - 1].mix_rows(&MAPS.frobenius[i]);
            for at in sliced::windows(e.stride()) {
                let total = bytes::add(at.load(&v[i]), bytes::mul(at.load(&e), at.load(&v[j])));
                at.store(&mut v[i], total);
            }
        }
        let [second, ..] = v;
        Ok([revealed.slice_lanes(0..first_lanes), second])
    }
}

/// The byte 1 in every lane.
fn one(abb: &dyn Abb, lanes: usize) -> Shared {
    let mut bytes = BitMatrix::zero(8, lanes);
    bytes.row_mut(0).fill(u64::MAX);
    bytes.clear_padding();
    abb.constant(&bytes)
}

/// Puts the three parts of 12 rows side by side, as one element of GF(16) per lane.
fn in_gf16(parts: &Shared) -> Shared {
    parts.reshape(4, 3 * parts.lanes())
}

/// From products laid out by [`in_gf16`] to bytes.
fn join(products: &BitMatrix) -> BitMatrix {
    products.reshape(12, products.lanes() / 3).mix_rows(&MAPS.join)
}

fn concat<'a>(parts: impl IntoIterator<Item = &'a Shared>) -> Shared {
    Shared::concat(&parts.into_iter().collect::<Vec<_>>())
}

fn cut(all: &Shared, lanes: usize) -> Vec<Shared> {
    (0..all.lanes()).step_by(lanes).map(|start| all.slice_lanes(start..start + lanes)).collect()
}

fn sum<T: Clone + for<'a> BitXor<&'a T, Output = T>>(terms: &[T]) -> T {
    terms[1..].iter().fold(terms[0].clone(), |sum, term| sum ^ term)
}

/// Overwrites the listed rows of `target` with the first rows of `source`.
fn set_rows(target: &mut Shared, rows: impl Iterator<Item = usize> + Clone, source: &Shared) {
    for (target, source) in target.planes_mut().iter_mut().zip(source.planes()) {
        rows.clone().enumerate().for_each(|(from, to)| target.row_mut(to).copy_from_slice(source.row(from)));
    }
}

#[cfg(test)]
mod tests {
    use crate::sboxes::{Direct, Sboxes, masked};
    use crate::{Abb, Shared, clear::Clear};
    use tf_core::BitMatrix;

    /// The first layer sees every offset under every mask, and the second every byte.
    #[test]
    fn matches_two_direct_layers() {
        let bytes = |shift: usize| BitMatrix::from_fn(8, 1 << 16, |bit, lane| lane >> (shift + bit) & 1 == 1);
        let circuit = |sboxes: &mut dyn Sboxes, (first, second): &mut (Shared, Shared)| {
            let one = &sboxes.one().to_vec();
            let next = |inverses: &Shared| {
                let mut layer = inverses.select_rows((0..8).rev());
                layer.add_public(one, &bytes(4));
                layer
            };
            first.add_public(one, &bytes(8));
            *first = sboxes.invert_before(first, &next)?;
            *second = sboxes.invert(&next(first))?;
            Ok(())
        };
        let mut abb = Clear::alone([0; 32]);
        let mut state = (abb.constant(&bytes(0)), abb.constant(&bytes(0)));
        let mut expected = state.clone();
        masked(&mut abb, usize::MAX, &mut state, circuit).unwrap();
        let bits: u64 = abb.products.iter().map(|(&(field, m), n)| (field.degree() * m) as u64 * n).sum();
        assert_eq!(bits, (246 + 36 * 12 + 35 * 12) << 16);
        circuit(&mut Direct(&mut abb), &mut expected).unwrap();
        assert!(state.0.planes() == expected.0.planes() && state.1.planes() == expected.1.planes());
    }

    #[test]
    fn the_constant_one_has_no_padding() {
        assert_eq!(super::one(&Clear::alone([0; 32]), 3).planes()[0].row(0), [7]);
    }
}
