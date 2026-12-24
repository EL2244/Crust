//! The circuits keep their promise to [`Abb::mul_masked`]: the revealed lanes can be put in an order in
//! which each is hidden by coins of its own that have reached nothing so far. A mask that is zero,
//! reused or part of a cycle gives right results and can reveal the key.

use faest::{EM_128F, EM_128S, FAEST_128F, FAEST_128S, Params};
use std::collections::{HashMap, HashSet};
use tf_circuit::{keccak, owf::Encryption, rounds::RoundPrice, vole::vole_commit};
use tf_core::{BitMatrix, Prg};
use tf_mpc::clear::Clear;
use tf_mpc::sboxes::{self, Sboxes};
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

#[test]
fn the_top_three_levels_of_the_tree_and_the_one_way_function() {
    for params in [&EM_128F, &FAEST_128F] {
        assert_fresh_masks(30, |abb| {
            let mut encryption = Encryption::new(abb, params, &Shared::zero(PLANES, 1, 128), &[7; 16]);
            vole_commit(abb, params, RoundPrice(200), &[[9; 16]], &mut encryption)
        });
    }
}

/// Two pairs, a single layer, two more pairs and another single layer.
#[test]
fn paired_layers_of_the_one_way_function() {
    for params in [&EM_128F, &FAEST_128F] {
        assert_fresh_masks(6, |abb| {
            let key = abb.random(1, 128)?;
            let mut state = (Shared::zero(PLANES, 8, 3), Encryption::new(abb, params, &key, &[7; 16]));
            sboxes::masked(abb, usize::MAX, &mut state, |sboxes, (bytes, encryption)| {
                let mut sboxes = encryption.alongside(sboxes);
                for layer in 0..10 {
                    *bytes = match layer % 5 {
                        4 => sboxes.invert(bytes)?,
                        _ => sboxes.invert_before(bytes, &Shared::clone)?,
                    };
                }
                Ok(())
            })
        });
    }
}

#[test]
fn keccak() {
    assert_fresh_masks(11, |abb| {
        let secret = abb.random(3, 128)?;
        keccak::shake128(abb, RoundPrice::HIGH, &BitMatrix::zero(3, 160), &secret, &[5], 256)
    });
}

/// A box without secrecy that keeps every word that it reveals.
struct Recorder(Clear, Vec<u64>);

impl Abb for Recorder {
    fn open(&mut self, values: &[&Shared]) -> Result<Vec<BitMatrix>> {
        self.0.open(values).inspect(|opened| self.1.extend(opened.iter().flat_map(BitMatrix::words)))
    }
    fn random(&mut self, rows: usize, lanes: usize) -> Result<Shared> {
        self.0.random(rows, lanes)
    }
    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>> {
        self.0.mul(products)
    }
    fn net(&mut self) -> &mut Net {
        self.0.net()
    }
    fn corruptions(&self) -> usize {
        0
    }
    fn one(&self) -> &[bool] {
        self.0.one()
    }
    fn input(&mut self, _: &[Input]) -> Result<Vec<Shared>> {
        unreachable!()
    }
    fn open_to(&mut self, _: usize, _: &Shared) -> Result<Option<BitMatrix>> {
        unreachable!()
    }
}

/// Full widths are too large to trace. But if all lanes have the same input, masks that repeat reveal
/// words that repeat.
#[test]
fn masks_do_not_repeat_in_wide_layers() {
    let abb = &mut Recorder(Clear::alone([1; 32]), Vec::new());
    let assert_no_repeats = |abb: &mut Recorder| {
        let revealed = std::mem::take(&mut abb.1);
        assert!(!revealed.is_empty());
        assert_eq!(revealed.iter().collect::<HashSet<_>>().len(), revealed.len());
    };
    for (lanes, widest_pair) in [(1 << 19, 0), (1 << 11, usize::MAX)] {
        sboxes::masked(abb, widest_pair, &mut Shared::zero(1, 8, lanes), |sboxes, bytes| {
            *bytes = sboxes.invert_before(bytes, &Shared::clone)?;
            *bytes = sboxes.invert(bytes)?;
            Ok(())
        })
        .unwrap();
        assert_no_repeats(abb);
    }

    let labels = 2 * faest::params::N_MULT;
    let (prefix, secret) = (BitMatrix::zero(labels, 160), Shared::zero(1, labels, 128));
    keccak::shake128(abb, RoundPrice::HIGH, &prefix, &secret, &[5], 10).unwrap();
    assert_no_repeats(abb);
}

/// A box without secrecy that lists its calls: `d` for a direct layer of S-boxes, and for masked products
/// `k` in Keccak, `s` in a single layer and `p` in a pair of layers.
struct Counter(Clear, String);

impl Abb for Counter {
    fn gf256_inverse(&mut self, bytes: &Shared) -> Result<Shared> {
        self.1.push('d');
        self.0.gf256_inverse(bytes)
    }
    fn mul_masked(&mut self, product: Product, mask: &Shared) -> Result<BitMatrix> {
        self.1.push(['k', 's', 'p'][product.field.degree().ilog2() as usize]);
        self.0.mul_masked(product, mask)
    }
    fn open(&mut self, values: &[&Shared]) -> Result<Vec<BitMatrix>> {
        self.0.open(values)
    }
    fn random(&mut self, rows: usize, lanes: usize) -> Result<Shared> {
        self.0.random(rows, lanes)
    }
    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>> {
        self.0.mul(products)
    }
    fn net(&mut self) -> &mut Net {
        self.0.net()
    }
    fn corruptions(&self) -> usize {
        0
    }
    fn one(&self) -> &[bool] {
        self.0.one()
    }
    fn input(&mut self, _: &[Input]) -> Result<Vec<Shared>> {
        unreachable!()
    }
    fn open_to(&mut self, _: usize, _: &Shared) -> Result<Option<BitMatrix>> {
        unreachable!()
    }
}

fn calls(params: &Params, price: RoundPrice, ivs: &[[u8; 16]]) -> String {
    let abb = &mut Counter(Clear::alone([1; 32]), String::new());
    let key = abb.random(1, 128).unwrap();
    let mut encryption = Encryption::new(abb, params, &key, &[7; 16]);
    vole_commit(abb, params, price, ivs, &mut encryption).unwrap();
    std::mem::take(&mut abb.1)
}

/// The last column of the table of round prices in `docs/protocols/fewer-rounds.md`. A level has ten
/// layers, and the first two layers of a level can be narrow enough to pair when the others are not.
#[test]
fn what_each_round_price_masks() {
    let prices = [0, 4096, 32 << 10, 200_000, 256 << 10, 1 << 20];
    let levels = |price, batch| {
        let calls = calls(&EM_128F, RoundPrice(price), &vec![[9; 16]; batch]);
        let [direct, keccak, single, pairs] = ['d', 'k', 's', 'p'].map(|call| calls.matches(call).count());
        println!(
            "price {price}: {direct} direct layers, {single} masked, {pairs} pairs; Keccak {keccak} masked"
        );
        assert_eq!(direct + single + 2 * pairs, 130);
        (13 - direct / 10, pairs / 5, keccak > 0)
    };
    // Masked levels, levels in pairs, and whether Keccak is masked.
    assert_eq!(
        prices.map(|price| levels(price, 1)),
        [(0, 0, false), (8, 0, false), (12, 3, false), (12, 5, true), (13, 6, true), (13, 8, true)]
    );
    // The root has 36 S-boxes in a round, and the leaves of two trees are too many for the high price.
    assert_eq!([levels(29, 1).0, levels(30, 1).0, levels(256 << 10, 2).0], [0, 1, 12]);
    assert_eq!(["low", "high", "7"].map(str::parse), [32 << 10, 256 << 10, 7].map(|n| Ok(RoundPrice(n))));
}

/// The condition `Tuning.Fits` under which the Lean development bounds the length of the streams, and the
/// table of `SettingsFit`. A layer below the seventh level has at least 128 * 21 lanes, for one tree whose
/// counter does not carry. Other IVs and batches have wider layers, and a lower price pairs only narrower ones.
#[test]
fn pairs_stay_in_the_top_seven_levels() {
    let sets = [&EM_128F, &FAEST_128F, &EM_128S, &FAEST_128S];
    let plan = |params, price| {
        let calls = calls(params, price, &[[9; 16]]);
        let [pairs, single, direct, keccak] = ["p", "s", "d", "k"].map(|call| calls.matches(call).count());
        assert_eq!(
            calls,
            "p".repeat(pairs) + &"s".repeat(single) + &"d".repeat(direct) + &"k".repeat(keccak)
        );
        (pairs, single, direct, keccak > 0)
    };
    assert_eq!(
        sets.map(|params| {
            [RoundPrice::ZERO, RoundPrice::LOW, RoundPrice::HIGH].map(|price| plan(params, price))
        }),
        [
            [(0, 0, 130, false), (16, 88, 10, false), (31, 68, 0, true)],
            [(0, 0, 140, false), (16, 88, 20, false), (31, 58, 20, true)],
            [(0, 0, 160, false), (16, 78, 50, false), (31, 88, 10, true)],
            [(0, 0, 170, false), (16, 78, 60, false), (31, 88, 20, true)],
        ]
    );
    // The layer at which the last pair ends.
    let end = |params, price, ivs: &[_]| {
        let calls = calls(params, RoundPrice(price), ivs);
        calls.rfind('p').map_or(0, |at| at + 1 + calls.matches('p').count())
    };
    for params in sets {
        let ends =
            [(484_000, 9), (484_000, 255), (485_000, 9)].map(|(price, iv)| end(params, price, &[[iv; 16]]));
        assert_eq!(ends, [70, 70, 72]);
    }
    assert_eq!([32 << 10, 256 << 10].map(|price| end(&EM_128F, price, &[[9; 16]; 4])), [12, 42]);
}
