//! A black box with no secrecy, for testing circuits and counting their gates.

use crate::{Abb, Field, Input, Product, Result, Shared};
use std::collections::BTreeMap;
use tf_core::{BitMatrix, Prg, prg::Seed};
use tf_net::Net;

/// Every party holds every value in the clear.
///
/// **Never give this box a real key share.** It sends every input to every peer, yet claims to tolerate
/// corruptions, so the threshold protocol accepts it.
pub struct Clear {
    net: Net,
    coins: Prg,
    /// The products computed so far, by field and vector length.
    pub products: BTreeMap<(Field, usize), u64>,
}

impl Clear {
    /// All parties must pass the same `seed`.
    pub fn new(net: Net, seed: Seed) -> Self {
        Self { net, coins: Prg::new(seed), products: BTreeMap::new() }
    }

    /// A box with one party.
    pub fn alone(seed: Seed) -> Self {
        Self::new(tf_net::memory::named(vec![None]), seed)
    }
}

impl Abb for Clear {
    fn net(&mut self) -> &mut Net {
        &mut self.net
    }

    /// Untrue, so that protocols can be tested on this box.
    fn corruptions(&self) -> usize {
        self.net.parties() - 1
    }

    fn one(&self) -> &[bool] {
        &[true]
    }

    fn random(&mut self, rows: usize, lanes: usize) -> Result<Shared> {
        Ok(Shared::from_planes(vec![self.coins.matrix(rows, lanes)]))
    }

    fn input(&mut self, inputs: &[Input]) -> Result<Vec<Shared>> {
        let publish = |&Input { owner, shape: (rows, lanes), value }: &Input| {
            let value = match value {
                Some(value) => {
                    self.net.peers().try_for_each(|peer| self.net.send(peer, &value.to_bytes()))?;
                    value.clone()
                }
                None => BitMatrix::from_bytes(rows, lanes, &self.net.recv(owner, rows * lanes.div_ceil(8))?),
            };
            Ok(Shared::from_planes(vec![value]))
        };
        inputs.iter().map(publish).collect()
    }

    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>> {
        let multiply = |&Product { field, scalar, vector }: &Product| {
            *self.products.entry((field, vector.rows() / field.degree())).or_default() +=
                scalar.lanes() as u64;
            Shared::from_planes(vec![field.product(&scalar.planes()[0], &vector.planes()[0])])
        };
        Ok(products.iter().map(multiply).collect())
    }

    fn open(&mut self, values: &[&Shared]) -> Result<Vec<BitMatrix>> {
        Ok(values.iter().map(|value| value.planes()[0].clone()).collect())
    }

    fn open_to(&mut self, receiver: usize, value: &Shared) -> Result<Option<BitMatrix>> {
        Ok((receiver == self.net.me()).then(|| value.planes()[0].clone()))
    }
}

#[cfg(test)]
#[test]
fn it_claims_to_withstand_all_other_parties() {
    assert_eq!(tf_net::memory::run(3, |net| Clear::new(net, [0; 32]).corruptions()), [2; 3]);
}
