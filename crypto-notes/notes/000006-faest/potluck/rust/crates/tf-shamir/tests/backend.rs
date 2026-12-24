//! The common backend suite, and committees of many sizes.

use tf_core::Prg;
use tf_mpc::Security::{self, Malicious128, SemiHonest};
use tf_mpc::testing::Backend;
use tf_mpc::{Abb, Error, Field, Input, Product, Result};
use tf_net::memory;
use tf_shamir::Randomness::{Dealt, Seeded};
use tf_shamir::{Shamir, Tuning};

/// Every layer and opening takes one round, and nothing is verified until an opening.
const DIRECT: Tuning = Tuning { randomness: Seeded, direct_bytes: usize::MAX, record_bytes: usize::MAX };
/// Every layer goes through kings and, from six parties on, every opening is in parts.
const RELAYED: Tuning = Tuning { randomness: Dealt, direct_bytes: 0, ..DIRECT };
/// Every step is verified at once.
const EAGER: Tuning = Tuning { randomness: Dealt, direct_bytes: 256, record_bytes: 0 };

fn backend(parties: usize, security: Security, tuning: Tuning) -> Backend {
    Backend::new(parties, (parties - 1) / 2, move |net| Shamir::with_tuning(net, security, tuning))
}

#[test]
fn conformance() {
    for (parties, tuning) in [(5, DIRECT), (7, RELAYED), (4, EAGER)] {
        backend(parties, SemiHonest, tuning).conformance();
        backend(parties, Malicious128, tuning).conformance();
    }
}

#[test]
fn privacy() {
    backend(5, Malicious128, DIRECT).privacy();
    backend(7, SemiHonest, RELAYED).privacy();
}

#[test]
fn wire_faults() {
    backend(5, Malicious128, DIRECT).wire_faults();
    backend(7, Malicious128, RELAYED).wire_faults();
}

#[test]
fn insider_faults() {
    backend(5, Malicious128, DIRECT).insider_faults();
    backend(7, Malicious128, RELAYED).insider_faults();
}

#[test]
fn selective_failure() {
    backend(5, Malicious128, DIRECT).selective_failure();
    backend(7, Malicious128, RELAYED).selective_failure();
}

#[test]
fn masked_products() {
    backend(5, Malicious128, DIRECT).masked_products(1);
    // Each masked product, but nothing before it, exceeds this limit.
    backend(4, Malicious128, Tuning { record_bytes: 128 << 10, ..DIRECT }).masked_products(1);
}

/// Multiplies an input by a random value, in a layer that is wide enough for several kings.
fn multiply(parties: usize, tuning: Tuning) -> Vec<Result<()>> {
    let (field, shape) = (Field::Gf4, (6, 30_001));
    let value = Prg::new([1; 32]).matrix(shape.0, shape.1);
    memory::run(parties, |net| {
        let (owner, me) = (parties - 1, net.me());
        let mut abb = Shamir::with_tuning(net, Malicious128, tuning)?;
        assert_eq!(abb.corruptions(), (parties - 1) / 2);
        let vector = &abb.input(&[Input { owner, shape, value: (me == owner).then_some(&value) }])?[0];
        let scalar = &abb.random(field.degree(), shape.1)?;
        let product = abb.mul(&[Product { field, scalar, vector }])?;
        let opened = abb.open(&[scalar, &product[0]])?;
        assert_eq!(field.product(&opened[0], &value), opened[1]);
        Ok(())
    })
}

#[test]
fn committees_of_many_sizes_work() {
    let seeded = Tuning { randomness: Seeded, ..RELAYED };
    for parties in (3..=9).chain([15, 16, 21, 31, 32, 63]) {
        assert!(multiply(parties, RELAYED).iter().all(Result::is_ok));
        assert!(parties > 15 || multiply(parties, seeded).iter().all(Result::is_ok));
    }
    for (parties, tuning) in [(2, RELAYED), (64, RELAYED), (16, seeded)] {
        assert!(multiply(parties, tuning).iter().all(|result| matches!(result, Err(Error::Refused(_)))));
    }
}

/// The mean bits that a party sends for each product bit of a long layer, without and with the masks.
fn bits_per_product(parties: usize, tuning: Tuning) -> [f64; 2] {
    const LANES: usize = 1 << 22;
    let sent = memory::run(parties, |net| {
        let mut abb = Shamir::with_tuning(net, SemiHonest, tuning).unwrap();
        let x = &abb.random(1, LANES).unwrap();
        abb.net().meter().take();
        abb.mul(&[Product { field: Field::Gf2, scalar: x, vector: x }]).unwrap();
        let costs = abb.net().meter().take();
        ["evaluate", "masks"]
            .map(|name| costs.iter().filter(|c| c.activity == name).map(|c| c.sent).sum::<u64>())
    });
    [0, 1].map(|i| sent.iter().map(|party| 8.0 * party[i] as f64).sum::<f64>() / (parties * LANES) as f64)
}

/// The table of traffic in `docs/protocols/shamir.md`.
#[test]
fn traffic_follows_the_formulas() {
    for parties in [5usize, 21] {
        let (n, d, k) = (parties as f64, (parties / 2) as f64, f64::from(parties.ilog2() + 1));
        let [narrow, _] = bits_per_product(parties, Tuning { randomness: Dealt, ..DIRECT });
        let [wide, dealt] = bits_per_product(parties, RELAYED);
        println!("n = {parties}: narrow {narrow:.2}, wide {wide:.2}, dealt mask {dealt:.2}");
        let formulas = [2.0 * d * (d + 1.0) / n, 3.0 * d / n, k * d / (d + 1.0)];
        assert!(
            [narrow, wide, dealt]
                .iter()
                .zip(formulas)
                .all(|(bits, formula)| (bits / formula - 1.0).abs() < 0.05)
        );
    }
}

/// The bytes that each party sends and its rounds, for `layers` products and, if there are none, an opening.
fn costs(parties: usize, direct_bytes: usize, lanes: usize, layers: usize) -> Vec<(u64, u32)> {
    memory::run(parties, |net| {
        let mut abb = Shamir::with_tuning(net, SemiHonest, Tuning { direct_bytes, ..DIRECT }).unwrap();
        let x = &abb.random(1, lanes).unwrap();
        abb.net().meter().take();
        (0..layers)
            .for_each(|_| drop(abb.mul(&[Product { field: Field::Gf2, scalar: x, vector: x }]).unwrap()));
        if layers == 0 {
            abb.open(&[x]).unwrap();
        }
        abb.net().meter().take().iter().fold((0, 0), |(sent, rounds), c| (sent + c.sent, rounds + c.rounds))
    })
}

#[test]
fn rounds_and_load_follow_the_settings() {
    // With seven parties, a layer of 64 bytes costs three times that to send directly.
    let rounds = |direct_bytes| costs(7, direct_bytes, 512, 1).iter().map(|cost| cost.1).max();
    assert_eq!([rounds(192), rounds(191)], [Some(1), Some(2)]);
    // Kings take turns in narrow layers and share a wide one.
    for (lanes, layers) in [(512, 7), (7 << 18, 1)] {
        let costs = costs(7, 0, lanes, layers);
        assert!(costs.iter().all(|cost| cost.0 == costs[0].0), "{costs:?}");
    }
    // An opening in parts costs less than four times its length.
    assert!(costs(7, 0, 8 << 16, 0).iter().all(|&(sent, rounds)| sent < 4 << 16 && rounds == 2));
}

#[test]
fn padding_of_a_masked_product_is_dropped() {
    use tf_net::adversary::{Attack, Damage, Fault, simulate};
    let fault = Fault::Hook("shamir: masked product share", 0, Damage::Invert);
    let run = simulate(3, &Attack { corrupt: vec![0], fault }, |net, _| {
        let mut abb = Shamir::with_tuning(net, SemiHonest, DIRECT).unwrap();
        let x = &abb.random(1, 1).unwrap();
        abb.mul_masked(Product { field: Field::Gf2, scalar: x, vector: x }, x).unwrap()
    });
    assert!(run.honest.iter().all(|(_, opened)| opened.words()[0] < 2));
}
