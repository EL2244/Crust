//! The trees keep their promise to [`Abb::mul_masked`]: the revealed lanes can be put in an order in
//! which each is hidden by coins of its own that have reached nothing so far. The tracer comes from
//! the tests of note 000006.

use crate::{RoundPrice, forest};
use mqom::{FAST, Params, SHORT};
use std::collections::HashMap;
use tf_core::{BitMatrix, Gf128, Prg};
use tf_mpc::{Abb, Error, Field, Input, Product, Result, Shared};
use tf_net::Net;

const PLANES: usize = 64;

/// A box that follows where coins go. The planes of a bit form a *label*, which is random for a coin
/// that has not hidden anything yet, and zero for a bit that no such coin reaches.
///
/// Products and revealed values are arbitrary, so nothing relies on their being right.
struct Tracer {
    net: Net,
    noise: Prg,
    /// The results of `random`, kept from run to run. The first is the circuit's secret, and has no label.
    coins: Vec<Shared>,
    /// Where each label is in `coins`.
    unspent: HashMap<u64, [usize; 3]>,
    /// For each masked product, the lanes that have no place in the order yet.
    unplaced: Vec<Vec<usize>>,
    run: Run,
}

#[derive(Default)]
struct Run {
    draws: usize,
    masked_products: usize,
    placed_any: bool,
}

fn label(secret: &Shared, row: usize, lane: usize) -> u64 {
    secret.planes().iter().fold(0, |label, plane| label << 1 | u64::from(plane.get(row, lane)))
}

/// The lanes in which an operand has a label.
fn reached(product: &Product) -> BitMatrix {
    let mut lanes = BitMatrix::zero(1, product.scalar.lanes());
    for plane in product.scalar.planes().iter().chain(product.vector.planes()) {
        for row in 0..plane.rows() {
            lanes.words_mut().iter_mut().zip(plane.row(row)).for_each(|(any, word)| *any |= word);
        }
    }
    lanes
}

impl Abb for Tracer {
    fn random(&mut self, rows: usize, lanes: usize) -> Result<Shared> {
        let draw = self.run.draws;
        self.run.draws += 1;
        if draw == self.coins.len() {
            let mut coin = Shared::zero(PLANES, rows, lanes);
            if draw > 0 {
                coin = coin.map(|_| self.noise.matrix(rows, lanes));
                let places = (0..rows).flat_map(|row| (0..lanes).map(move |lane| (row, lane)));
                self.unspent.extend(places.map(|(row, lane)| (label(&coin, row, lane), [draw, row, lane])));
            }
            self.coins.push(coin);
        }
        Ok(self.coins[draw].clone())
    }

    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>> {
        let relabel = |product: &Product| {
            let reached = reached(product);
            product
                .vector
                .map(|plane| Field::Gf2.product(&reached, &self.noise.matrix(plane.rows(), plane.lanes())))
        };
        Ok(products.iter().map(relabel).collect())
    }

    /// Places every lane that unspent coins reach only as its pad, spends those, and ends the run.
    fn mul_masked(&mut self, product: Product, mask: &Shared) -> Result<BitMatrix> {
        let call = self.run.masked_products;
        self.run.masked_products += 1;
        if call == self.unplaced.len() {
            self.unplaced.push((0..mask.lanes()).collect());
        }
        if self.unplaced[call].is_empty() {
            return Ok(self.noise.matrix(mask.rows(), mask.lanes()));
        }
        let reached = reached(&product);
        self.unplaced[call].retain(|&lane| {
            let pad = (0..mask.rows()).map(|row| label(mask, row, lane));
            if reached.get(0, lane) || !pad.clone().all(|label| self.unspent.contains_key(&label)) {
                return true;
            }
            for label in pad {
                let [draw, row, lane] = self.unspent.remove(&label).expect("two rows have the same coin");
                for plane in self.coins[draw].planes_mut() {
                    plane.row_mut(row)[lane / 64] &= !(1 << (lane % 64));
                }
            }
            self.run.placed_any = true;
            false
        });
        Err(Error::Abort("the labels are out of date"))
    }

    fn gf256_inverse(&mut self, _: &Shared) -> Result<Shared> {
        Err(Error::Abort("the masked layers are over"))
    }
    fn net(&mut self) -> &mut Net {
        &mut self.net
    }
    fn corruptions(&self) -> usize {
        0
    }
    fn one(&self) -> &[bool] {
        &[false; PLANES]
    }
    fn input(&mut self, _: &[Input]) -> Result<Vec<Shared>> {
        unreachable!()
    }
    fn open(&mut self, _: &[&Shared]) -> Result<Vec<BitMatrix>> {
        unreachable!()
    }
    fn open_to(&mut self, _: usize, _: &Shared) -> Result<Option<BitMatrix>> {
        unreachable!()
    }
}

/// Runs `circuit` again and again, until no more lanes can be placed.
fn assert_fresh_masks<T>(products: usize, circuit: impl Fn(&mut dyn Abb) -> Result<T>) {
    let (net, noise) = (tf_net::memory::named(vec![None]), Prg::new([1; 32]));
    let mut abb =
        Tracer { net, noise, coins: vec![], unspent: HashMap::new(), unplaced: vec![], run: Run::default() };
    while circuit(&mut abb).is_err() && std::mem::take(&mut abb.run).placed_any {}
    let unplaced: Vec<_> = abb.unplaced.iter().map(Vec::len).collect();
    assert_eq!(unplaced, vec![0; products], "unprotected lanes, by masked product");
}

fn expand(abb: &mut dyn Abb, params: &Params, price: RoundPrice) -> Result<forest::Forest> {
    let secrets = abb.random(params.tau + 1, 128)?;
    let (roots, delta) = (secrets.select_rows(0..params.tau), secrets.select_rows([params.tau]));
    forest::expand(abb, params, price, &[Gf128::new(9)], &roots, &delta)
}

#[test]
fn the_top_two_levels_of_the_fast_set() {
    assert_fresh_masks(20, |abb| expand(abb, &FAST, RoundPrice(1000)));
}

/// Three steps of ten layers each, first singly and then in pairs.
#[test]
fn small_trees_with_their_leaves() {
    let params = Params { tau: 2, depth: 3, ..FAST };
    assert_fresh_masks(30, |abb| expand(abb, &params, RoundPrice(2000)));
    assert_fresh_masks(15, |abb| expand(abb, &params, RoundPrice::MAX));
}

/// The listings of the measurements, at full size.
#[test]
#[ignore = "slow"]
fn the_fast_set_at_the_default() {
    assert_fresh_masks(70, |abb| expand(abb, &FAST, RoundPrice::LOW));
}

#[test]
#[ignore = "slow"]
fn the_short_set_at_the_default() {
    assert_fresh_masks(70, |abb| expand(abb, &SHORT, RoundPrice::LOW));
}

#[test]
#[ignore = "slow"]
fn the_fast_set_with_fewer_rounds() {
    assert_fresh_masks(70, |abb| expand(abb, &FAST, RoundPrice::HIGH));
}
