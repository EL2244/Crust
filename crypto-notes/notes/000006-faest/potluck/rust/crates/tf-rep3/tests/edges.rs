//! Edge cases: partly filled words and tiles, empty and early checks, and the order of messages.

use tf_mpc::{Abb, Error, Field, Input, Product, Result, Security};
use tf_net::{Net, cheat, memory};
use tf_rep3::Rep3;

const FIELDS: [Field; 3] = [Field::Gf2, Field::Gf4, Field::Gf16];

/// Multiplies a random scalar by `elements` random elements twice, and checks both opened results.
fn multiply_and_open(mut abb: Rep3, field: Field, elements: usize, lanes: usize) -> Result<()> {
    let (x, y) = (abb.random(field.degree(), lanes)?, abb.random(field.degree() * elements, lanes)?);
    let product = [Product { field, scalar: &x, vector: &y }];
    let (first, second) = (abb.mul(&product)?, abb.mul(&product)?);
    let opened = abb.open(&[&x, &y, &first[0], &second[0]])?;
    let expected = field.product(&opened[0], &opened[1]);
    assert!(opened[2] == expected && opened[3] == expected, "a wrong product was opened");
    Ok(())
}

/// Calls a function with each cheating point, the number of earlier visits to it, and its value.
struct Alter<F>(F, Vec<&'static str>);

impl<F: Fn(&str, usize, &mut [u8])> cheat::Script for Alter<F> {
    fn point(&mut self, site: &'static str, value: &mut [u8]) {
        self.0(site, self.1.iter().filter(|&&earlier| earlier == site).count(), value);
        self.1.push(site);
    }

    fn verdict(&mut self, _check: &'static str, _passed: bool) -> bool {
        true
    }
}

/// Runs `party` with one cheater, and returns the results of the other two.
fn attack(
    cheater: usize,
    alter: impl Fn(&str, usize, &mut [u8]) + Copy + Sync + 'static,
    party: impl Fn(Net) -> Result<()> + Sync,
) -> Vec<Result<()>> {
    let mut results = memory::run(3, |net| {
        if net.me() == cheater {
            cheat::follow(Alter(alter, Vec::new()));
        }
        party(net)
    });
    drop(results.remove(cheater));
    results
}

fn rejects(result: &Result<()>) -> bool {
    matches!(result, Err(Error::Abort("products")))
}

#[test]
fn the_last_lane_is_checked_and_padding_is_ignored() {
    let mut trial = 0;
    for (field, elements) in FIELDS.into_iter().flat_map(|field| [1, 2, 5].map(|count| (field, count))) {
        for lanes in [1usize, 63, 65, 511, 513, 1100] {
            let width = lanes.next_multiple_of(64);
            let places = |row| [0, lanes - 1, lanes].map(|lane| (row, lane));
            for (row, lane) in (0..field.degree() * elements).flat_map(places) {
                trial += 1;
                let cheater = trial / 3 % 3;
                let flip = move |site: &str, visit, value: &mut [u8]| {
                    if (site, visit) == ("product share", 0) {
                        value[(row * width + lane) / 8] ^= 1 << (lane % 8);
                    }
                };
                let results = attack(cheater, flip, |net| {
                    multiply_and_open(Rep3::new(net, Security::Malicious128)?, field, elements, lanes)
                });
                let as_expected = |result: &Result<()>| result.is_ok() == (lane == lanes);
                assert!(results.iter().all(as_expected), "{field:?}, row {row}, lane {lane} of {lanes}");
            }
        }
    }
}

#[test]
fn other_numbers_of_parties_are_refused() {
    for parties in [1, 2, 4] {
        let net = memory::named(memory::mesh(parties).remove(0));
        assert!(matches!(Rep3::new(net, Security::Malicious128), Err(Error::Refused(_))));
    }
}

#[test]
fn a_check_without_gates_succeeds() {
    let results =
        memory::run(3, |net| multiply_and_open(Rep3::new(net, Security::Malicious128)?, Field::Gf2, 1, 0));
    assert!(results.iter().all(Result::is_ok), "{results:?}");
}

/// With a limit of 0, each layer is followed by an early check, which here has several tiles to cover.
#[test]
fn early_checks_cover_their_whole_layer() {
    const LANES: usize = 130 * 512;
    for (layer, byte) in [(0, 0), (0, LANES / 8 - 1), (1, 0), (1, LANES / 8 - 1)] {
        let flip = move |site: &str, visit, value: &mut [u8]| {
            if (site, visit) == ("product share", layer) {
                value[byte] ^= 0x80;
            }
        };
        let results = attack(0, flip, |net| {
            let mut abb = Rep3::new(net, Security::Malicious128)?;
            abb.set_transcript_limit(0);
            multiply_and_open(abb, Field::Gf2, 1, LANES)
        });
        assert!(results.iter().all(rejects), "layer {layer}, byte {byte}");
    }
}

#[test]
fn a_private_opening_is_preceded_by_the_check() {
    let flip = |site: &str, _, value: &mut [u8]| value[0] ^= u8::from(site == "product share");
    for receiver in 0..3 {
        let results = attack(0, flip, |net| {
            let mut abb = Rep3::new(net, Security::Malicious128)?;
            let x = abb.random(1, 64)?;
            abb.mul(&[Product { field: Field::Gf2, scalar: &x, vector: &x }])?;
            abb.open_to(receiver, &x).map(drop)
        });
        assert!(results.iter().all(rejects), "{results:?}");
    }
}

/// Party 0 withholds its input, which only party 2 waits for. Party 1 must not open meanwhile.
#[test]
fn nothing_is_opened_before_a_corrupt_input_is_fixed() {
    let results = memory::run(3, |net| {
        let me = net.me();
        let mut abb = Rep3::new(net, Security::Malicious128)?;
        let secret = abb.random(1, 128)?;
        if me == 0 {
            let mut net = abb.into_net();
            net.send(1, &[])?;
            // A message of the wrong length makes party 2 give up.
            net.send(2, &[])?;
            let first = net.recv(1, 16);
            return first.or_else(|_| net.recv(1, 16)).map(drop);
        }
        abb.input(&[Input { owner: 0, shape: (1, 128), value: None }])?;
        abb.open(&[&secret]).map(drop)
    });
    assert!(results.iter().all(Result::is_err));
}

#[test]
fn padding_from_a_peer_is_dropped() {
    memory::run(3, |net| {
        let mut abb = Rep3::new(net, Security::SemiHonest).unwrap();
        let secret = abb.random(1, 1).unwrap();
        if abb.net().me() == 0 {
            return abb.net().send(2, &[0xff; 8]).and(abb.net().send(1, &[0xff; 16])).unwrap();
        }
        let input = abb.input(&[Input { owner: 0, shape: (1, 1), value: None }]).unwrap();
        let opened = abb.open_to(1, &secret).unwrap();
        assert!(input[0].planes().iter().chain(&opened).all(|matrix| matrix.words()[0] < 2));
    });
}

#[test]
fn the_settings_are_part_of_the_channels_name() {
    let names = [Security::SemiHonest, Security::Malicious128].map(|security| {
        memory::run(3, |net| {
            let mut abb = Rep3::new(net, security).unwrap();
            let before = abb.net().name();
            abb.set_transcript_limit(1);
            [before, abb.net().name()]
        })[0]
    });
    assert_eq!(std::collections::HashSet::<_>::from_iter(names.as_flattened()).len(), 4);
    assert_eq!(tf_rep3::DEFAULT_TRANSCRIPT_LIMIT, 256 << 20);
}
