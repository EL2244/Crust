//! An engine for tests, which hides nothing: each party sends its shares to the coordinator. It keeps the
//! steps, the hidden slots and the lanes' weights of the lattice engine, so that programs run and are checked
//! as they are there.
use super::openings::weigh;
use super::params::LANES;
use super::sample::Draws;
use super::{Data, Engine, KeyPad, Setting, Step, products_field};
use crate::channel::Landed;
use crate::crs::Crs;
use crate::error::{Abort, check};
use crate::field::Fp;
use crate::hash::Uniform;
use crate::layout::{Layout, SLOTS};
use crate::program::Program;
use crate::secret::Secret;
use crate::toss::Coin;
use crate::wire::{Field, Vector, write_values};

#[cfg(feature = "carries")]
pub mod carried;

/// The insecure engine, at one party.
pub struct Plain {
    setting: Setting,
    /// The value of each slot of each ciphertext, and then of each pair.
    values: Vec<Fp>,
    /// Whether each lane's weighted sum of the values matched its total.
    lanes_hold: bool,
}

impl Engine for Plain {
    fn fields(step: Step, layout: &Layout, parties: usize) -> Vec<Field> {
        match step {
            Step::Upload => vec![Field::values(layout.fresh().len())],
            Step::Multiply => vec![products_field(layout, parties, Vector::values(SLOTS))],
            _ => Vec::new(),
        }
    }

    fn upload(_: &Crs, setting: Setting, draws: Draws) -> (Self, Data, Secret<Vec<Fp>>) {
        let shares: Secret<Vec<Fp>> = draws.stream("upload", 0).uniform(setting.layout.fresh().len());
        let data = write_values(&shares);
        (Self { setting, values: Vec::new(), lanes_hold: false }, vec![data], shares)
    }

    fn joint_key(&mut self, landed: &Landed, at: usize, _: Draws, _: &KeyPad) -> Data {
        self.values = landed.values(at);
        let layout = &self.setting.layout;
        for p in 0..layout.pairs() {
            let [k, other] = layout.pair(p);
            for c in 0..SLOTS {
                let product = self.values[SLOTS * k + c] * self.values[SLOTS * other + c];
                self.values.push(product);
            }
        }
        Vec::new()
    }

    fn multiply(
        &mut self,
        _: &Crs,
        _: &Landed,
        _: usize,
        _: &Coin,
        draws: Draws,
    ) -> Result<(Data, Secret<Vec<Fp>>), Abort> {
        // Place 0 sends each product whole, and each party masks the hidden ones.
        let (layout, least) = (&self.setting.layout, self.setting.place == 0);
        let mut fresh = draws.stream("products", 0);
        let products = layout.products();
        let (mut sent, mut held) =
            (Vec::with_capacity(products.len()), Secret::new(Vec::with_capacity(products.len())));
        for place in products {
            let mask = if layout.shown(place) { Fp::ZERO } else { fresh.value() };
            let value = if least { self.values[place] } else { Fp::ZERO };
            sent.push(value + mask);
            held.push(-mask);
        }
        Ok((vec![write_values(&sent)], held))
    }

    fn slots(_: usize, sums: &[u64]) -> Vec<Fp> {
        let mut out = Vec::with_capacity(sums.len());
        for i in 0..sums.len() {
            out.push(Fp::reduce(sums[i]));
        }
        out
    }

    fn projected(&mut self, _: &Landed, _: usize) -> Result<(), Abort> {
        Ok(())
    }

    fn commit(&mut self, _: &Crs, toss: &Coin, program: &Program, _: Draws) -> Result<Data, Abort> {
        let mut holds = true;
        for lane in 0..LANES {
            let (weights, total) = weigh(toss, program, lane);
            let mut sum = Fp::ZERO;
            for i in 0..weights.len() {
                sum = sum + weights[i] * self.values[i];
            }
            holds &= sum == total;
        }
        self.lanes_hold = holds;
        Ok(Vec::new())
    }

    fn respond(&mut self, _: &Landed, _: usize, _: &Coin) -> Result<Data, Abort> {
        Ok(Vec::new())
    }

    fn check(self, _: &Crs, _: &Landed, _: usize) -> Result<(), Abort> {
        check(Abort::Openings, self.lanes_hold)
    }
}
