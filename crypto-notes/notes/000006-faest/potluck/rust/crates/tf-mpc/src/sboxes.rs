//! Circuits whose only non-linear gate is inversion in the AES field, and two ways to run them.
//!
//! [`Direct`] takes four rounds for a layer of S-boxes. [`masked`] takes one, for about twice the
//! traffic, or half a round for about forty times. See `docs/protocols/fewer-rounds.md`.

mod bytes;
mod pair;
mod powers;

use crate::{Abb, Field, Product, Result, Shared};
use pair::{First, Pair};
use powers::Powers;
use tf_core::BitMatrix;
use tf_net::Meter;

/// What such a circuit needs besides linear operations.
pub trait Sboxes {
    /// See [`Abb::one`].
    fn one(&self) -> &[bool];

    /// See [`Abb::gf256_inverse`].
    fn invert(&mut self, bytes: &Shared) -> Result<Shared>;

    /// [`invert`](Self::invert), with the promise that the next call will be `invert(next(result))`.
    /// `next` must be affine and constant-time. Both layers may then be done in one round.
    fn invert_before(&mut self, bytes: &Shared, _next: &dyn Fn(&Shared) -> Shared) -> Result<Shared> {
        self.invert(bytes)
    }

    /// Roughly the most lanes that should be inverted at once, to bound memory.
    fn widest(&self) -> usize {
        usize::MAX
    }

    /// The running costs of this party.
    fn meter(&mut self) -> &mut Meter;
}

/// Hands each layer to [`Abb::gf256_inverse`].
pub struct Direct<'a>(pub &'a mut dyn Abb);

impl Sboxes for Direct<'_> {
    fn one(&self) -> &[bool] {
        self.0.one()
    }

    fn invert(&mut self, bytes: &Shared) -> Result<Shared> {
        self.0.gf256_inverse(bytes)
    }

    /// 64 MiB over all planes. A few layers are alive at a time.
    fn widest(&self) -> usize {
        (1 << 26) / self.one().len()
    }

    fn meter(&mut self) -> &mut Meter {
        self.0.net().meter()
    }
}

/// The working state of a circuit.
pub trait State: Clone {
    /// Every secret in it, in an order that depends only on public values.
    fn secrets(&mut self) -> Vec<&mut Shared>;
}

impl State for Shared {
    fn secrets(&mut self) -> Vec<&mut Shared> {
        vec![self]
    }
}

impl<A: State, B: State> State for (A, B) {
    fn secrets(&mut self) -> Vec<&mut Shared> {
        self.0.secrets().into_iter().chain(self.1.secrets()).collect()
    }
}

/// Applies `circuit` to `state` with one [`Abb::mul_masked`] per layer, after two rounds of preparation.
/// A layer of at most `widest_pair` lanes that [names the next](Sboxes::invert_before) shares its call
/// with that one; preparation then takes three rounds.
///
/// Every wire is split into a secret mask and a public offset. An S-box output gets a fresh mask, so
/// all masks are known in advance: `circuit` runs once on the masks, with no messages, and then once
/// on the offsets. It must make the same calls both times, and use no secret from outside `state`.
pub fn masked<S: State>(
    abb: &mut dyn Abb,
    widest_pair: usize,
    state: &mut S,
    circuit: impl Fn(&mut dyn Sboxes, &mut S) -> Result<()>,
) -> Result<()> {
    // A secret that is already there is its own mask.
    let mut offsets = state.clone();
    offsets.secrets().into_iter().for_each(|secret| *secret = Shared::zero(1, secret.rows(), secret.lanes()));

    let planes = abb.one().len();
    let mut masks =
        Masks { abb, widest_pair, zero: vec![false; planes], layers: Layers::default(), first: None };
    circuit(&mut masks, state)?;
    assert!(masks.first.is_none(), "a promised layer is missing");
    let Layers { inputs, outputs, mut pairs } = masks.layers;

    // The pairs are prepared in the same rounds as the powers, and need one more.
    let (any_pairs, mut round) = (!pairs.is_empty(), 0);
    let mut multiply = |products: &[Product]| {
        let operands: Vec<_> = pairs.iter().flat_map(|pair| pair.operands(round)).collect();
        let more = operands.iter().map(|(field, [scalar, vector])| Product { field: *field, scalar, vector });
        let mut results = abb.mul(&more.chain(products.iter().copied()).collect::<Vec<_>>())?.into_iter();
        pairs.iter_mut().for_each(|pair| pair.absorb(round, &mut results));
        round += 1;
        Ok(results.collect())
    };
    let powers = Powers::new(planes, inputs, &mut multiply)?;
    if any_pairs {
        multiply(&[])?;
        assert_eq!(round, pair::ROUNDS);
    }

    let (outputs, pairs) = (outputs.into_iter(), pairs.into_iter());
    let mut run = Offsets { abb, widest_pair, powers, word: 0, outputs, pairs, second: None };
    circuit(&mut run, &mut offsets)?;
    assert_eq!(run.outputs.len() + run.pairs.len(), 0, "the circuit's two runs differ");

    for (mask, offset) in state.secrets().into_iter().zip(offsets.secrets()) {
        abb.add_public(mask, &offset.planes()[0]);
    }
    Ok(())
}

/// The masks of the inputs and outputs of single layers, and the pairs.
#[derive(Default)]
struct Layers {
    inputs: Vec<Shared>,
    outputs: Vec<Shared>,
    pairs: Vec<Pair>,
}

/// The first run, which records each layer's masks.
struct Masks<'a> {
    abb: &'a mut dyn Abb,
    widest_pair: usize,
    /// Stands in for the share of 1, since constants belong to the offsets.
    zero: Vec<bool>,
    layers: Layers,
    /// Set between the two layers of a pair.
    first: Option<First>,
}

impl Sboxes for Masks<'_> {
    fn one(&self) -> &[bool] {
        &self.zero
    }

    fn invert(&mut self, bytes: &Shared) -> Result<Shared> {
        if let Some(first) = self.first.take() {
            let (pair, output) = Pair::new(self.abb, first, bytes)?;
            self.layers.pairs.push(pair);
            return Ok(output);
        }
        let output = self.abb.random(8, bytes.lanes())?;
        let inverses = output.map(powers::inverse_from_product);
        self.layers.inputs.push(bytes.clone());
        self.layers.outputs.push(output);
        Ok(inverses)
    }

    fn invert_before(&mut self, bytes: &Shared, _: &dyn Fn(&Shared) -> Shared) -> Result<Shared> {
        if bytes.lanes() > self.widest_pair || self.first.is_some() {
            return self.invert(bytes);
        }
        let (first, output) = First::new(self.abb, bytes)?;
        self.first = Some(first);
        Ok(output)
    }

    fn meter(&mut self) -> &mut Meter {
        self.abb.net().meter()
    }
}

/// The second run, on one public plane.
struct Offsets<'a> {
    abb: &'a mut dyn Abb,
    widest_pair: usize,
    powers: Powers,
    /// Where the next layer begins in `powers`.
    word: usize,
    /// The masks that have not been used yet.
    outputs: std::vec::IntoIter<Shared>,
    pairs: std::vec::IntoIter<Pair>,
    /// Between the two layers of a pair, the result of the second.
    second: Option<Shared>,
}

impl Sboxes for Offsets<'_> {
    fn one(&self) -> &[bool] {
        &[true]
    }

    fn invert(&mut self, bytes: &Shared) -> Result<Shared> {
        if let Some(second) = self.second.take() {
            return Ok(second);
        }
        let mask = self.outputs.next().filter(|mask| mask.lanes() == bytes.lanes());
        let mask = mask.expect("the circuit's two runs differ");
        let offset: &BitMatrix = &bytes.planes()[0];
        let [scalar, vector] = &self.powers.factors(self.abb.one(), self.word, offset);
        self.word += offset.stride();
        let revealed = self.abb.mul_masked(Product { field: Field::Gf4, scalar, vector }, &mask)?;
        Ok(Shared::from_planes(vec![powers::inverse_from_product(&revealed)]))
    }

    fn invert_before(&mut self, bytes: &Shared, next: &dyn Fn(&Shared) -> Shared) -> Result<Shared> {
        if bytes.lanes() > self.widest_pair || self.second.is_some() {
            return self.invert(bytes);
        }
        let pair = self.pairs.next().expect("the circuit's two runs differ");
        let one_plane = |plane| Shared::from_planes(vec![plane]);
        let between = |plane: &BitMatrix| next(&one_plane(plane.clone())).into_planes().remove(0);
        let [first, second] = pair.evaluate(self.abb, &bytes.planes()[0], between)?.map(one_plane);
        self.second = Some(second);
        Ok(first)
    }

    fn meter(&mut self) -> &mut Meter {
        self.abb.net().meter()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clear::Clear;

    /// The second of these layers names a next one while it completes a pair, so it starts none.
    #[test]
    fn layers_are_paired_up_to_the_given_width() {
        let circuit = |sboxes: &mut dyn Sboxes, value: &mut Shared| {
            let next = |inverses: &Shared| inverses.select_rows((0..8).rev());
            (0..2).try_for_each(|_| {
                sboxes.invert_before(value, &next).map(|inverses| *value = next(&inverses))
            })?;
            (0..2).try_for_each(|_| sboxes.invert(value).map(|inverses| *value = next(&inverses)))
        };
        let mut abb = Clear::alone([0; 32]);
        let bytes = abb.random(8, 200).unwrap();
        let mut expected = bytes.clone();
        circuit(&mut Direct(&mut abb), &mut expected).unwrap();
        let products = [199, 200, 201].map(|widest_pair| {
            let (mut abb, mut value) = (Clear::alone([1; 32]), bytes.clone());
            masked(&mut abb, widest_pair, &mut value, circuit).unwrap();
            assert!(value.planes() == expected.planes());
            abb.products
        });
        assert!(products[0] != products[1] && products[1] == products[2]);
    }

    #[test]
    fn only_direct_layers_are_bounded() {
        let mut abb = Clear::alone([0; 32]);
        assert_eq!(Direct(&mut abb).widest(), 1 << 26);
        let unbounded = |sboxes: &mut dyn Sboxes, _: &mut Shared| {
            assert_eq!(sboxes.widest(), usize::MAX);
            Ok(())
        };
        masked(&mut abb, 0, &mut Shared::zero(1, 8, 1), unbounded).unwrap();
    }
}
