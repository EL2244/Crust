//! Inversion of `x = m + r` with one product, where `m` is public and `r` was known in advance.
//!
//! Write `x_j` for `x^(4^j)`, which is linear in `x`. Multiplying out `x^21 = x_0 x_1 x_2` and
//! `x^85 = x_0 x_1 x_2 x_3` shows that both are linear in `r`, `r^5`, `r^17`, `r^21` and `r^85`.
//! The norm `x^85` lies in GF(4), and `x^254 = ((x^85)^2 x^21)^4`.

use super::bytes::{Byte, FROM_GF16, G, TO_GF16, add, apply, image, linear, mul, power, preimage, times};
use crate::{Field, Product, Result, Shared};
use std::array::from_fn;
use tf_core::sliced::{self, Wide, Window};
use tf_core::{BitMatrix, ct};

/// Those five powers of the masks of many layers, side by side. Each layer begins a new word.
pub struct Powers {
    r: Shared,
    r5: Shared,
    /// In GF(16) coordinates, as is `r21`.
    r17: Shared,
    r21: Shared,
    /// The product of the two GF(4) coordinates of `r^17`; the rest of `r^85` is linear.
    r85_cross: Shared,
}

impl Powers {
    /// Calls `multiply` twice, with 12 and 10 product bits per lane.
    pub fn new(
        planes: usize,
        layers: Vec<Shared>,
        mut multiply: impl FnMut(&[Product]) -> Result<Vec<Shared>>,
    ) -> Result<Self> {
        let r = side_by_side(planes, layers);

        // r^5 and r^17 are quadratic forms in the four GF(4) coordinates of r.
        let operands = PAIRS.as_chunks().0.iter().map(|&[(i, j), (_, k)]| {
            let pick = |plane: usize, at: Window, coordinate: usize| -> [Wide; 2] {
                apply::<8, 8>(TO_GF4, at.load(&r.planes()[plane])).as_chunks().0[coordinate]
            };
            let vector = |plane, at| {
                let ([a, b], [c, d]) = (pick(plane, at, j), pick(plane, at, k));
                [a, b, c, d]
            };
            (build(&r, |plane, at| pick(plane, at, i)), build(&r, vector))
        });
        let operands: Vec<_> = operands.collect();
        let products = operands.iter().map(|(scalar, vector)| Product { field: Field::Gf4, scalar, vector });
        let cross = multiply(&products.collect::<Vec<_>>())?;
        drop(operands);
        let terms = |plane: usize, at: Window| -> (Byte, [Wide; 12]) {
            let parts: [[Wide; 4]; 3] = from_fn(|part| at.load(&cross[part].planes()[plane]));
            (at.load(&r.planes()[plane]), from_fn(|row| parts[row / 4][row % 4]))
        };
        let r5 = build::<8>(&r, |plane, at| {
            let (r, cross) = terms(plane, at);
            add(apply(SQUARES_5, r), apply(CROSS_5, cross))
        });
        let r17 = build::<4>(&r, |plane, at| {
            let (r, cross) = terms(plane, at);
            add(apply(SQUARES_17, r), apply(CROSS_17, cross))
        });
        drop(cross);

        // r^21 = r^17 r^4 and r^85 = (r^17)^5.
        let r4 = build::<8>(&r, |plane, at| apply(FOURTH_POWER_TO_GF16, at.load(&r.planes()[plane])));
        let halves = build::<4>(&r, |plane, at| apply(GF16_TO_GF4, at.load(&r17.planes()[plane])));
        let mut products = multiply(&[
            Product { field: Field::Gf16, scalar: &r17, vector: &r4 },
            Product {
                field: Field::Gf4,
                scalar: &halves.select_rows(0..2),
                vector: &halves.select_rows(2..4),
            },
        ])?;
        Ok(Self { r21: products.remove(0), r85_cross: products.remove(0), r, r5, r17 })
    }

    /// `(x^85)^2` and `x^21` in GF(4) coordinates, for the layer that begins at `word`.
    pub fn factors(&self, one: &[bool], word: usize, m: &BitMatrix) -> [Shared; 2] {
        let [mut scalar, mut vector] = [2, 8].map(|rows| Shared::zero(one.len(), rows, m.lanes()));
        for window in sliced::windows(m.stride()) {
            let m_0: Byte = window.load(m);
            let m_1 = apply(FOURTH_POWER, m_0);
            let m_2 = apply(FOURTH_POWER, m_1);
            let m_3 = apply(FOURTH_POWER, m_2);
            let m17 = mul(m_0, m_2);
            let m170: [Wide; 2] = apply(SQUARE_TO_GF4, mul(m17, apply(FOURTH_POWER, m17)));
            for (plane, &one) in one.iter().enumerate() {
                let (at, one) = (window.shifted(word), Wide::splat(ct::mask(one)));
                let r_0: Byte = at.load(&self.r.planes()[plane]);
                let r17: [Wide; 4] = at.load(&self.r17.planes()[plane]);
                let x_2 = add(apply(SIXTEENTH_POWER, r_0), from_fn(|bit| m_2[bit] & one));

                // a = r_0 x_1, and b + c = r_0 x_1 x_2.
                let a = add(at.load(&self.r5.planes()[plane]), mul(m_1, r_0));
                let b = add(apply(FROM_GF16, at.load(&self.r21.planes()[plane])), mul(m_2, a));
                let c = mul(m_1, apply(EMBED_GF16, r17));
                let x21 = add(add(b, c), mul(m_0, add(apply(FOURTH_POWER, a), mul(m_1, x_2))));
                window.store::<8>(&mut vector.planes_mut()[plane], apply(TO_GF4, x21));

                // The 14 mixed terms of x^85 are the conjugates of m_3 b and of m_3 c, which has only two.
                let mixed = apply(TRACE_SQUARE_TO_GF4, mul(m_3, add(b, apply(TIMES_HALF, c))));
                let r170 =
                    add(apply(SQUARES_170, r17), apply(CROSS_170, at.load(&self.r85_cross.planes()[plane])));
                window.store::<2>(
                    &mut scalar.planes_mut()[plane],
                    add(add(mixed, r170), from_fn(|bit| m170[bit] & one)),
                );
            }
        }
        scalar.planes_mut().iter_mut().chain(vector.planes_mut()).for_each(BitMatrix::clear_padding);
        [scalar, vector]
    }
}

/// The linear map from the product of the two [`Powers::factors`] to the inverse.
pub fn inverse_from_product(product: &BitMatrix) -> BitMatrix {
    let mut out = BitMatrix::zero(8, product.lanes());
    for at in sliced::windows(out.stride()) {
        at.store::<8>(&mut out, apply(GF4_TO_FOURTH_POWER, at.load(product)));
    }
    out
}

fn side_by_side(planes: usize, layers: Vec<Shared>) -> Shared {
    let lanes = layers.iter().map(|layer| layer.lanes().next_multiple_of(64)).sum();
    let (mut all, mut word) = (Shared::zero(planes, 8, lanes), 0);
    for layer in layers {
        for (all, plane) in all.planes_mut().iter_mut().zip(layer.planes()) {
            (0..8).for_each(|row| all.row_mut(row)[word..][..plane.stride()].copy_from_slice(plane.row(row)));
        }
        word += layer.lanes().div_ceil(64);
    }
    all
}

/// The secret with the planes and lanes of `like` whose `N` rows are `rows(plane, window)`.
#[inline(always)]
fn build<const N: usize>(like: &Shared, rows: impl Fn(usize, Window) -> [Wide; N]) -> Shared {
    let mut out = Shared::zero(like.planes().len(), N, like.lanes());
    for (plane, out) in out.planes_mut().iter_mut().enumerate() {
        for at in sliced::windows(out.stride()) {
            at.store(out, rows(plane, at));
        }
    }
    out
}

/// A basis over GF(4) whose first two elements span GF(16).
const BASIS: [u8; 4] = [1, G, 2, times(2, G)];
/// Every pair of coordinates in that basis, grouped so that two pairs share their first member.
const PAIRS: [(usize, usize); 6] = [(0, 1), (0, 2), (1, 2), (1, 3), (3, 0), (3, 2)];

const FROM_GF4: [u8; 8] = linear!(8, |i| times(BASIS[i / 2], power(G, 5 * (i % 2))));
const TO_GF4: [u8; 8] = linear!(8, |i| preimage(&FROM_GF4, 1 << i));
const EMBED_GF16: [u8; 4] = linear!(4, |i| FROM_GF16[i]);
const GF16_TO_GF4: [u8; 4] = linear!(4, |i| image(&TO_GF4, FROM_GF16[i]));

const FOURTH_POWER: [u8; 8] = linear!(8, |i| power(1 << i, 4));
const SIXTEENTH_POWER: [u8; 8] = linear!(8, |i| power(1 << i, 16));
const FOURTH_POWER_TO_GF16: [u8; 8] = linear!(8, |i| image(&TO_GF16, FOURTH_POWER[i]));
const GF4_TO_FOURTH_POWER: [u8; 8] = linear!(8, |i| power(FROM_GF4[i], 4));
const SQUARE_TO_GF4: [u8; 8] = linear!(8, |i| image(&TO_GF4, power(1 << i, 2)));

/// The trace to GF(16).
const TRACE: [u8; 8] = linear!(8, |i| (1 << i) ^ SIXTEENTH_POWER[i]);
/// Multiplication by an element of trace 1, which undoes the doubling when the trace meets GF(16).
const TIMES_HALF: [u8; 8] = linear!(8, |i| times(1 << i, preimage(&TRACE, 1)));
/// The square of the trace to GF(4).
const TRACE_SQUARE_TO_GF4: [u8; 8] = linear!(8, |i| image(&SQUARE_TO_GF4, TRACE[i] ^ power(TRACE[i], 4)));

/// The terms of the quadratic form `x^exponent` that involve one GF(4) coordinate. Their sum is linear.
const fn squares(x: u8, exponent: usize) -> u8 {
    image(&linear!(8, |i| power(FROM_GF4[i], exponent)), image(&TO_GF4, x))
}

/// What bit `row % 2` of the product of pair `row / 2` adds to that form.
const fn cross(row: usize, exponent: usize) -> u8 {
    let (a, b) = (BASIS[PAIRS[row / 2].0], BASIS[PAIRS[row / 2].1]);
    times(FROM_GF4[row % 2], power(a ^ b, exponent) ^ power(a, exponent) ^ power(b, exponent))
}

const SQUARES_5: [u8; 8] = linear!(8, |i| squares(1 << i, 5));
const CROSS_5: [u8; 12] = linear!(12, |i| cross(i, 5));
const SQUARES_17: [u8; 8] = linear!(8, |i| image(&TO_GF16, squares(1 << i, 17)));
const CROSS_17: [u8; 12] = linear!(12, |i| image(&TO_GF16, cross(i, 17)));
const SQUARES_170: [u8; 4] = linear!(4, |i| image(&SQUARE_TO_GF4, squares(FROM_GF16[i], 5)));
const CROSS_170: [u8; 2] = linear!(2, |i| image(&SQUARE_TO_GF4, CROSS_5[i]));

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Abb, clear::Clear};

    #[test]
    fn inverts_every_offset_under_every_mask() {
        let bytes = |shift: usize| BitMatrix::from_fn(8, 1 << 16, |bit, lane| lane >> (shift + bit) & 1 == 1);
        let mut abb = Clear::alone([0; 32]);
        let layers = vec![abb.random(8, 64).unwrap(), abb.constant(&bytes(0))];
        let [scalar, vector] =
            Powers::new(1, layers, |products| abb.mul(products)).unwrap().factors(&[true], 1, &bytes(8));
        let inverses = inverse_from_product(&Field::Gf4.product(&scalar.planes()[0], &vector.planes()[0]));
        for (lane, inverse) in inverses.transpose().to_bytes().into_iter().enumerate() {
            assert_eq!(inverse, power((lane ^ lane >> 8) as u8, 254));
        }
        let bits: u64 = abb.products.iter().map(|(&(field, m), n)| (field.degree() * m) as u64 * n).sum();
        assert_eq!(bits, 22 * (64 + (1 << 16)));
    }

    /// Shares of the products are not zero in the lanes between two layers.
    #[test]
    fn factors_have_no_padding() {
        let ones = |product: &Product| BitMatrix::from_fn(product.vector.rows(), 64, |_, _| true);
        let multiply = |all: &[Product]| Ok(all.iter().map(|p| Shared::from_planes(vec![ones(p)])).collect());
        let powers = Powers::new(1, vec![Shared::zero(1, 8, 1)], multiply).unwrap();
        let factors = powers.factors(&[true], 0, &BitMatrix::zero(8, 1));
        assert!(factors.iter().all(|factor| factor.planes()[0].words().iter().all(|&word| word < 2)));
    }
}
