//! Honest batches, checked against the values in the clear.
mod common;

use common::programs::{Adder, Exact, Products};
use common::{dealt, honest, parties, terms};
use harness::Meter;
use harness::seed::Seeds;
use seed_engine::keys::{Long, Terms};
use seed_engine::program::Parties;

const SEEDS: Seeds = Seeds::Fixed("runs");

fn all(terms: &Terms, parties: Parties) {
    let (keys, mut m) = (dealt(terms, SEEDS), Meter::new(terms.n));
    let products = Products::new(terms, parties, 300, 3).unwrap();
    assert_eq!(products.wrong(&honest(&mut m, &keys, &products, SEEDS, 0).unwrap()), 0);
    let adder = Adder::new(terms, parties, 75).unwrap();
    adder.check(&honest(&mut m, &keys, &adder, SEEDS, 1).unwrap());
    let exact = Exact::new(terms, parties, 44).unwrap();
    let end = honest(&mut m, &keys, &exact, SEEDS, 2).unwrap();
    exact.check(&end);
    assert!(end.ends.iter().all(|g| *g == Ok(end.relay.digest())));
}

#[test]
fn three_holders() {
    all(&terms(3, 1), parties(1, 3, 3));
}

#[test]
fn five_and_seven_holders() {
    all(&terms(5, 2), parties(2, 5, 5));
    all(&Terms { long: Long::Keccak, ..terms(7, 3) }, parties(3, 7, 7));
}

#[test]
fn spare_preparers_outsiders_and_absent_holders() {
    all(&terms(5, 1), parties(1, 4, 5));
    all(&terms(7, 2), parties(2, 6, 7));
    all(&terms(7, 2), parties(2, 5, 5));
}

#[test]
fn seventeen_holders() {
    all(&terms(17, 2), parties(2, 15, 17));
}

#[test]
fn no_folds_among_3f_plus_1() {
    all(&terms(4, 1), Parties { folds: false, ..parties(1, 4, 4) });
    all(&terms(8, 2), Parties { folds: false, ..parties(2, 7, 8) });
    assert!(Products::new(&terms(6, 2), Parties { folds: false, ..parties(2, 6, 6) }, 40, 1).is_err());
}
