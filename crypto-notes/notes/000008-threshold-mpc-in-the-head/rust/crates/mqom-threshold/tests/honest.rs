//! Honest runs give the keys and signatures of a single signer.

mod common;

use common::{Group, REP3, SHAMIR, presign, sign};
use mqom::{FAST, Params, SHORT, SecretKey, hash};
use mqom_threshold::{KeyShare, PartySet, Presignature, Request, RoundPrice, Rule};
use tf_core::{BitMatrix, Gf128};
use tf_mpc::{Abb, Input, Product, Shared, clear::Clear};
use tf_net::{Net, Result, memory};

/// A box without secrecy that keeps its coins.
struct Recorder(Clear, Vec<BitMatrix>);

impl Recorder {
    /// The first draw of this many rows of 128 bits.
    fn coins(&self, rows: usize) -> &BitMatrix {
        self.1.iter().find(|coins| (coins.rows(), coins.lanes()) == (rows, 128)).unwrap()
    }
}

impl Abb for Recorder {
    fn random(&mut self, rows: usize, lanes: usize) -> Result<Shared> {
        self.0.random(rows, lanes).inspect(|coins| self.1.push(coins.planes()[0].clone()))
    }
    fn net(&mut self) -> &mut Net {
        self.0.net()
    }
    fn corruptions(&self) -> usize {
        self.0.corruptions()
    }
    fn one(&self) -> &[bool] {
        self.0.one()
    }
    fn input(&mut self, inputs: &[Input]) -> Result<Vec<Shared>> {
        self.0.input(inputs)
    }
    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>> {
        self.0.mul(products)
    }
    fn open(&mut self, values: &[&Shared]) -> Result<Vec<BitMatrix>> {
        self.0.open(values)
    }
    fn open_to(&mut self, receiver: usize, value: &Shared) -> Result<Option<BitMatrix>> {
        self.0.open_to(receiver, value)
    }
}

fn recorded<T: Send>(protocol: impl Fn(&mut dyn Abb) -> Result<T> + Sync) -> (Vec<T>, Recorder) {
    let coins = tf_core::prg::os_random();
    let party = |net| {
        let mut abb = Recorder(Clear::new(net, coins), Vec::new());
        (protocol(&mut abb).unwrap(), abb)
    };
    let (outputs, mut boxes): (_, Vec<_>) = memory::run(3, party).into_iter().unzip();
    (outputs, boxes.remove(0))
}

fn equals_the_single_signer(params: &'static Params, count: usize, round_price: RoundPrice) {
    let (keys, abb) = recorded(|abb| mqom_threshold::generate(abb, params, 2));
    let solution = abb.coins(3).select_rows(0..2).to_bytes().try_into().unwrap();
    let secret = SecretKey::new(params, solution, keys[0].public_key().seed);
    assert_eq!(secret.public_key(), keys[0].public_key());

    let (prepared, abb) = recorded(|abb| presign(abb, &keys, &REP3.request(count, round_price)));
    for (i, roots) in abb.coins(count * params.tau).to_elements().chunks(params.tau).enumerate() {
        let signature = sign(&keys, &prepared, i, PartySet::new([0, 2]), b"message").unwrap();
        let salt = Gf128::from_bytes(signature[32..48].try_into().unwrap());
        assert_eq!(secret.presign(roots, salt).finish(&hash::message(b"message")), Some(signature));
    }
}

#[test]
fn in_the_clear_the_results_equal_the_single_signers() {
    for price in [RoundPrice::ZERO, RoundPrice::LOW, RoundPrice::HIGH, RoundPrice::MAX] {
        equals_the_single_signer(&FAST, 1, price);
    }
    equals_the_single_signer(&FAST, 3, RoundPrice::LOW);
    equals_the_single_signer(&SHORT, 2, RoundPrice::LOW);
}

/// Every quorum of `threshold` consecutive parties signs, each with a presignature of its own.
fn every_window_signs(group: Group, params: &'static Params, round_price: RoundPrice) {
    let keys = group.generate(params);
    let keys: Vec<_> = keys.iter().map(|key| KeyShare::from_bytes(&key.to_bytes()).unwrap()).collect();
    let prepared = group.presign(&keys, &group.request(group.parties, round_price)).unwrap();
    for first in 0..group.parties {
        let quorum = PartySet::new((first..first + group.threshold).map(|i| (i % group.parties) as u8));
        let signature = sign(&keys, &prepared, first, quorum, b"message").unwrap();
        assert!(keys[0].public_key().verify(b"message", &signature));
        assert!(!keys[0].public_key().verify(b"another", &signature));
        let presignature = &prepared[0].batch[first];
        assert_eq!(
            Presignature::from_bytes(keys[0].public_key(), &presignature.to_bytes()).unwrap(),
            *presignature
        );
    }
}

#[test]
fn two_of_three() {
    for price in [RoundPrice::ZERO, RoundPrice::LOW, RoundPrice::MAX] {
        every_window_signs(REP3, &FAST, price);
    }
    every_window_signs(REP3, &SHORT, RoundPrice::LOW);
}

#[test]
fn three_of_five() {
    every_window_signs(SHAMIR, &FAST, RoundPrice::LOW);
}

#[test]
fn a_smaller_pool_and_a_larger_quorum() {
    let keys = mqom_threshold::split(&SecretKey::generate(&FAST), 3, 5).unwrap();
    let signers = PartySet::new([0, 1, 3, 4]);
    let request = Request { signers, rule: Rule::Overlap, ..SHAMIR.request(1, RoundPrice::HIGH) };
    let prepared = SHAMIR.presign(&keys, &request).unwrap();
    let quorum = mqom_threshold::default_quorum(&keys[0], &prepared[0].store, prepared[0].batch[0].sid());
    assert_eq!(quorum.unwrap(), Some(signers));
    assert!(keys[0].public_key().verify(b"", &sign(&keys, &prepared, 0, signers, b"").unwrap()));
}
