//! The non-linear operations. Each multiplies plane by plane, which gives additive shares, reshares
//! them, and records the gates in that plane's transcript. Lanes are padded to whole vectors.

use crate::party::Party;
use crate::{Planes, shared};
use std::sync::Arc;
use tf_check::tower::{Sliced, add, linear, mul, part};
use tf_check::{Layer, Transcript, Vector, gates};
use tf_core::{BitMatrix, bits::xor_into};
use tf_mpc::{Field, Product, Result, Shared};
use tf_net::cheat;

/// The `N` rows that one round of a layer produced.
struct Round<const N: usize>(Arc<Planes>);

impl<const N: usize> Round<N> {
    /// `products(layer, plane, i)` multiplies one plane of the `i`-th 512 gates.
    #[inline(always)]
    fn run(
        party: &mut Party,
        layers: &mut [Layer],
        lanes: usize,
        mut products: impl FnMut(&mut Layer, usize, usize) -> [Vector; N],
    ) -> Result<Self> {
        let add_shares = |sums: &mut [Vector]| {
            for (plane, layer) in layers.iter_mut().enumerate() {
                for (i, sum) in sums.as_chunks_mut().0.iter_mut().enumerate() {
                    *sum = add(*sum, products(layer, plane, i));
                }
            }
        };
        party.reshare(N * lanes.div_ceil(Vector::LANES), add_shares, |_| ()).map(Self)
    }

    #[inline(always)]
    fn get(&self, plane: usize, i: usize) -> [Vector; N] {
        self.0[plane].as_chunks().0[i]
    }

    /// The output of the layer, which `finish` makes from this round's results.
    #[inline(always)]
    fn output(
        &self,
        layers: &mut [Layer],
        lanes: usize,
        finish: impl Fn(&mut Layer, usize, usize, [Vector; N]) -> [Vector; N],
    ) -> Shared {
        let mut output = Shared::zero(layers.len(), N, lanes);
        for (plane, (layer, rows)) in layers.iter_mut().zip(output.planes_mut()).enumerate() {
            for i in 0..lanes.div_ceil(Vector::LANES) {
                Vector::store_rows(rows, 0, i, finish(layer, plane, i, self.get(plane, i)));
            }
            rows.clear_padding();
        }
        output
    }
}

/// See [`Abb::gf256_inverse`](tf_mpc::Abb::gf256_inverse), and [`gates::inverse`] for the names.
pub fn inverse(party: &mut Party, transcripts: &mut [Transcript], bytes: &Shared) -> Result<Shared> {
    use gates::inverse::*;
    assert_eq!(bytes.rows(), 8);
    let lanes = bytes.lanes();
    let layers =
        &mut transcripts.iter_mut().map(|transcript| transcript.add(&GATE, lanes)).collect::<Vec<_>>();
    let outer_pair = |layer: &mut Layer, i| {
        let ([a0, a1, a2, a3], [b0, b1, b2, b3]) = (*layer.wire(i, A), *layer.wire(i, B));
        [a0, a1, a2, a3, b0, b1, b2, b3]
    };

    let ab = Round::<4>::run(party, layers, lanes, |layer, plane, i| {
        let pair: [_; 8] = linear(CONJUGATE_BYTE, Vector::load_rows(&bytes.planes()[plane], 0, i));
        let (a, b) = (part(pair, 0), part(pair, 4));
        *layer.wire::<4>(i, A) = a;
        *layer.wire(i, B) = b;
        mul(a, b)
    })?;
    let cd = Round::<2>::run(party, layers, lanes, |layer, plane, i| {
        *layer.wire(i, AB) = ab.get(plane, i);
        let norm = add(ab.get(plane, i), linear(OUTER_SQUARES, outer_pair(layer, i)));
        let pair: Sliced = linear(CONJUGATE_NORM, norm);
        let (c, d) = (part(pair, 0), part(pair, 2));
        *layer.wire::<2>(i, C) = c;
        *layer.wire(i, D) = d;
        mul(c, d)
    })?;
    let t = Round::run(party, layers, lanes, |layer, plane, i| {
        *layer.wire(i, CD) = cd.get(plane, i);
        let ([c0, c1], [d0, d1]) = (*layer.wire(i, C), *layer.wire(i, D));
        let s = linear(INVERT, add(cd.get(plane, i), linear(INNER_SQUARES, [c0, c1, d0, d1])));
        *layer.wire::<2>(i, S) = s;
        mul(s, [c0, c1, d0, d1])
    })?;
    let last = Round::run(party, layers, lanes, |layer, plane, i| {
        *layer.wire(i, T) = t.get(plane, i);
        mul(t.get(plane, i), outer_pair(layer, i))
    })?;
    Ok(last.output(layers, lanes, |layer, _, i, pair| {
        *layer.wire::<4>(i, TA) = part(pair, 0);
        *layer.wire::<4>(i, TB) = part(pair, 4);
        linear(TO_BYTE, pair)
    }))
}

/// See [`Abb::chi`](tf_mpc::Abb::chi).
pub fn chi(party: &mut Party, transcripts: &mut [Transcript], rows: &Shared) -> Result<Shared> {
    use gates::chi::*;
    assert_eq!(rows.rows(), 5);
    let lanes = rows.lanes();
    let layers =
        &mut transcripts.iter_mut().map(|transcript| transcript.add(&GATE, lanes)).collect::<Vec<_>>();
    let ands = Round::<5>::run(party, layers, lanes, |layer, plane, i| {
        let x = Vector::load_rows::<5>(&rows.planes()[plane], 0, i);
        (0..5).for_each(|j| layer.wire::<2>(i, GATE.operands[j])[0] = x[j]);
        std::array::from_fn(|j| x[j] & x[(j + 1) % 5])
    })?;
    Ok(ands.output(layers, lanes, |layer, plane, i, ands| {
        *layer.wire::<4>(i, FOUR) = part(ands, 0);
        *layer.wire::<2>(i, FIFTH) = part(ands, 4);
        let x = Vector::load_rows::<5>(&rows.planes()[plane], 0, i);
        std::array::from_fn(|j| x[j] ^ x[(j + 2) % 5] ^ ands[(j + 1) % 5])
    }))
}

/// See [`Abb::mul`](tf_mpc::Abb::mul).
pub fn products(
    party: &mut Party,
    transcripts: &mut [Transcript],
    products: &[Product],
) -> Result<Vec<Shared>> {
    let results = reshare_matrices(party, &products.iter().map(additive_share).collect::<Vec<_>>())?;
    products.iter().zip(&results).for_each(|(product, result)| record(transcripts, product, result));
    Ok(results)
}

/// See [`Abb::mul_masked`](tf_mpc::Abb::mul_masked).
pub fn masked_product(
    party: &mut Party,
    transcripts: &mut [Transcript],
    product: &Product,
    mask: &Shared,
) -> Result<BitMatrix> {
    // A bit is its own square, so it is the XOR of all planes of all parties.
    let mut sum = mask.planes().iter().fold(additive_share(product), |sum, plane| sum ^ plane);
    party.masks.dealings.add_zero(&party.code, sum.words_mut());
    cheat::point_words("shamir: masked product share", sum.words_mut());
    party.publish(&mut sum)?;
    let mut result = mask.clone();
    result.add_public(&party.one, &sum);
    record(transcripts, product, &result);
    Ok(sum)
}

/// See [`Abb::gf128_mul`](tf_mpc::Abb::gf128_mul).
pub fn large_products(
    party: &mut Party,
    transcripts: &mut [Transcript],
    x: &Shared,
    y: &Shared,
) -> Result<Shared> {
    assert_eq!(x.rows(), y.rows());
    let factors =
        |plane: usize| x.planes()[plane].to_elements().into_iter().zip(y.planes()[plane].to_elements());
    let mut share = BitMatrix::zero(x.rows(), 128);
    for plane in 0..transcripts.len() {
        share ^= &BitMatrix::from_elements(&factors(plane).map(|(x, y)| x * y).collect::<Vec<_>>());
    }
    let result = reshare_matrices(party, &[share])?.remove(0);
    for (plane, transcript) in transcripts.iter_mut().enumerate() {
        let triples = factors(plane).zip(result.planes()[plane].to_elements());
        transcript.large_products.extend(triples.map(|((x, y), z)| [x, y, z]));
    }
    Ok(result)
}

fn reshare_matrices(party: &mut Party, shares: &[BitMatrix]) -> Result<Vec<Shared>> {
    let words = shares.iter().map(BitMatrix::words).collect::<Vec<_>>().concat();
    let add_shares = |sums: &mut [Vector]| xor_into(&mut Vector::words_mut(sums)[..words.len()], &words);
    let clear_padding = |mut rest: &mut [u64]| {
        for share in shares {
            let rows = rest.split_off_mut(..share.words().len()).expect("there is room for all words");
            if share.lanes() % 64 != 0 {
                let last_words = rows.iter_mut().skip(share.stride() - 1).step_by(share.stride());
                last_words.for_each(|word| *word &= (1 << (share.lanes() % 64)) - 1);
            }
        }
        rest.fill(0);
    };
    let planes = party.reshare(words.len().div_ceil(Vector::WORDS), add_shares, clear_padding)?;
    let mut end = 0;
    let next = |share: &BitMatrix| {
        end += share.words().len();
        shared(&planes, end - share.words().len(), share.rows(), share.lanes())
    };
    Ok(shares.iter().map(next).collect())
}

/// This party's additive share of a product, not yet masked.
fn additive_share(&Product { field, scalar, vector }: &Product) -> BitMatrix {
    let terms =
        scalar.planes().iter().zip(vector.planes()).map(|(scalar, vector)| field.product(scalar, vector));
    terms.reduce(|sum, term| sum ^ &term).expect("there are planes")
}

/// Records the claim that `result` is the product, four rows to a gate.
fn record(transcripts: &mut [Transcript], &Product { field, scalar, vector }: &Product, result: &Shared) {
    use gates::product::*;
    for (plane, transcript) in transcripts.iter_mut().enumerate() {
        for first in (0..vector.rows()).step_by(4) {
            let mut layer = transcript.add(&GATE, vector.lanes());
            for i in 0..vector.lanes().div_ceil(Vector::LANES) {
                for (wire, value, first) in [(X, scalar, 0), (Y, vector, first), (Z, result, first)] {
                    let rows = Vector::load_rows(&value.planes()[plane], first, i);
                    *layer.wire(i, wire) = if field == Field::Gf16 { linear(TO_TOWER, rows) } else { rows };
                }
            }
        }
    }
}
