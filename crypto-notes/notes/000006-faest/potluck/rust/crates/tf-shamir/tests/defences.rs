//! Defences whose absence changes no result, and that a cheater who flips bits at random never meets.

use std::collections::HashSet;
use std::sync::mpsc::{Sender, channel};
use tf_core::{BitMatrix, Gf128};
use tf_mpc::{Abb, Error, Field, Input, Product, Result, Security};
use tf_net::adversary::{Attack, Damage, Fault, Message, Run, simulate};
use tf_net::{cheat, memory};
use tf_shamir::{Randomness, Shamir, Tuning};

const LANES: usize = 512;
const DIRECT: Tuning =
    Tuning { randomness: Randomness::Dealt, direct_bytes: usize::MAX, record_bytes: usize::MAX };

/// The lengths that identify some messages among five parties.
const DIGEST: usize = 32;
const CERTIFICATE: usize = 3 * 16;
const DEALING: usize = 3 * 3 * 136 * 8;

type Program = fn(&mut Shamir) -> Result<()>;

fn random(abb: &mut Shamir) -> Result<()> {
    abb.random(1, LANES).and_then(|_| abb.open(&[])).map(drop)
}

fn input(abb: &mut Shamir) -> Result<()> {
    let zero = BitMatrix::zero(1, LANES);
    let input = Input { owner: 0, shape: (1, LANES), value: (abb.net().me() == 0).then_some(&zero) };
    abb.input(&[input]).and_then(|_| abb.open(&[])).map(drop)
}

fn product(abb: &mut Shamir) -> Result<()> {
    products::<LANES>(abb)
}

fn products<const COUNT: usize>(abb: &mut Shamir) -> Result<()> {
    let zero = &abb.constant(&BitMatrix::zero(1, COUNT));
    abb.mul(&[Product { field: Field::Gf2, scalar: zero, vector: zero }])?;
    abb.open(&[]).map(drop)
}

/// Setup is step 0 and `program` step 1.
fn run(parties: usize, tuning: Tuning, attack: &Attack, program: Program) -> Run<Result<()>> {
    simulate(parties, attack, |net, probe| {
        let mut abb = Shamir::with_tuning(net, Security::Malicious128, tuning)?;
        probe.step(1);
        program(&mut abb)
    })
}

fn flip(message: &Message, bit: usize) -> Attack {
    Attack { corrupt: vec![message.from], fault: Fault::Wire(vec![message.slot], Damage::Flip(bit)) }
}

/// What party 0 sends party 1 between setup and the first barrier.
fn before_the_barrier(tuning: Tuning, program: Program) -> Vec<Message> {
    let messages = run(5, tuning, &Attack::default(), program).log.messages.into_iter();
    let link = messages.filter(|sent| (sent.from, sent.slot.0, sent.step) == (0, 1, 1));
    link.take_while(|sent| sent.length != DIGEST).collect()
}

fn last_length<T>(run: &Run<T>, party: usize) -> usize {
    run.log.messages.iter().rfind(|sent| sent.from == party).unwrap().length
}

/// One honest share of a coin gives it to the coalition, which could then still choose the shares of
/// the party that it has kept waiting.
#[test]
fn no_coin_is_revealed_while_an_honest_party_is_behind() {
    let withheld = before_the_barrier(DIRECT, random).pop().unwrap();
    let run = run(5, DIRECT, &Attack { corrupt: vec![0], fault: Fault::Truncate(withheld.slot) }, random);
    assert!((2..5).all(|party| last_length(&run, party) == DIGEST));
}

/// An input leaves no masks over, so certifying it has to deal some.
#[test]
fn the_coins_of_a_certificate_are_dealt_before_its_barrier() {
    assert_eq!(before_the_barrier(DIRECT, input).pop().unwrap().length, DEALING);
}

/// Bit 0 of a dealing by party 0 spoils exactly one sharing. Those of the later dealings in
/// [`product`] go into the stock of the product check.
#[test]
fn every_kind_of_sharing_is_certified_even_if_it_is_never_used() {
    let after_a_whole_batch: Program = |abb| abb.random(9, 64 * 136).and_then(|_| random(abb));
    for (tuning, program, lies) in [
        (DIRECT, random as Program, 1),
        (DIRECT, after_a_whole_batch, 2),
        (DIRECT, input, 1),
        (Tuning { record_bytes: 0, ..DIRECT }, input, 1),
        (DIRECT, product, 5),
        // This layer has three kings.
        (Tuning { direct_bytes: 0, ..DIRECT }, products::<{ 1 << 18 }>, 4),
    ] {
        for lie in &before_the_barrier(tuning, program)[..lies] {
            let run = run(5, tuning, &flip(lie, 0), program);
            for (party, result) in &run.honest {
                assert!(result.is_err() && last_length(&run, *party) == CERTIFICATE, "{lie:?}");
            }
        }
    }
}

#[test]
fn private_openings_and_early_checks_catch_a_wrong_product() {
    let to_one: Program = |abb| {
        let zero = &abb.constant(&BitMatrix::zero(1, LANES));
        abb.mul(&[Product { field: Field::Gf2, scalar: zero, vector: zero }])?;
        abb.open_to(0, zero).map(drop)
    };
    let attack = Attack { corrupt: vec![0], fault: Fault::Hook("shamir: product share", 0, Damage::Flip(0)) };
    for (tuning, program) in [(DIRECT, to_one), (Tuning { record_bytes: 0, ..DIRECT }, product)] {
        let run = run(5, tuning, &attack, program);
        assert!(run.honest.iter().all(|(_, result)| matches!(result, Err(Error::Abort("products")))));
    }
}

#[test]
fn a_last_odd_lane_and_a_lone_large_product_are_checked() {
    let large: Program = |abb| {
        let zero = &abb.constant(&BitMatrix::zero(1, 128));
        abb.gf128_mul(zero, zero).and_then(|_| abb.open(&[])).map(drop)
    };
    for (program, lane) in [(large, 0), (products::<{ LANES + 1 }>, LANES)] {
        let fault = Fault::Hook("shamir: product share", 0, Damage::Flip(lane));
        let run = run(5, DIRECT, &Attack { corrupt: vec![0], fault }, program);
        assert!(run.honest.iter().all(|(_, result)| matches!(result, Err(Error::Abort("products")))));
    }
}

/// The last party's share does not go into the opened value, so only the degree can give it away.
#[test]
fn every_opening_inside_verification_checks_its_degree() {
    let mut log = run(5, DIRECT, &Attack::default(), product).log;
    let lengths = &log.visits[&(4, "shamir: opening share")];
    log.messages.retain(|sent| {
        (sent.from, sent.slot.0) == (4, 1) && sent.length > 0 && lengths.contains(&sent.length)
    });
    // The certificate and its coins, then three tosses and the last opening.
    assert_eq!(log.messages.len(), 6);
    for share in &log.messages {
        let (_, result) = run(5, DIRECT, &flip(share, 0), product).honest.remove(1);
        assert!(matches!(result, Err(Error::Abort("shamir: degree of an opening"))), "{share:?}");
    }
}

/// If a receiver ignored even one share, `t` cheaters together could change the value.
#[test]
fn every_share_of_every_opening_is_checked() {
    let to_all: Program = |abb| abb.open(&[&abb.constant(&BitMatrix::zero(9, LANES))]).map(drop);
    let to_one: Program = |abb| abb.open_to(1, &abb.constant(&BitMatrix::zero(9, LANES))).map(drop);
    let in_parts = Tuning { direct_bytes: 0, ..DIRECT };
    for (parties, tuning, program, rounds) in
        [(7, DIRECT, to_all, 1), (7, in_parts, to_all, 2), (7, DIRECT, to_one, 1), (21, DIRECT, to_one, 1)]
    {
        let mut shares = run(parties, tuning, &Attack::default(), program).log.messages;
        shares.retain(|sent| (sent.slot.0, sent.step) == (1, 1));
        assert_eq!(shares.len(), (parties - 1) * rounds);
        for attack in shares.iter().flat_map(|share| [0, 8 * share.length - 1].map(|bit| flip(share, bit))) {
            let run = run(parties, tuning, &attack, program);
            assert!(run.honest.iter().any(|(party, result)| *party == 1 && result.is_err()), "{attack:?}");
        }
    }
}

/// A party that passes every marked value through a function, and heeds its own checks.
struct Hook<F>(F);

impl<F: FnMut(&str, &mut [u8])> cheat::Script for Hook<F> {
    fn point(&mut self, site: &'static str, value: &mut [u8]) {
        self.0(site, value);
    }

    fn verdict(&mut self, _: &'static str, passed: bool) -> bool {
        passed
    }
}

/// `t` cheaters can complete any `t + 1` honest shares to a polynomial of degree `t`, so only its value
/// gives them away. Here everybody adds `x^power` to its share of the certificate.
#[test]
fn a_certificate_of_the_right_degree_must_hold_bits() {
    let cases = |planes| (0..planes).flat_map(move |power| [(planes, power, 0), (planes, power, 127)]);
    for (planes, power, lane) in (4..=6).flat_map(cases) {
        let results = memory::run((1 << (planes - 1)) + 1, |net| {
            cheat::follow(Hook(move |site: &str, share: &mut [u8]| {
                if (site, share.len()) == ("shamir: opening share", planes * 16) {
                    Damage::Flip(128 * power + lane).apply(share);
                }
            }));
            random(&mut Shamir::with_tuning(net, Security::Malicious128, DIRECT)?)
        });
        let caught = |result: &Result<()>| matches!(result, Err(Error::Abort("shamir: sharings of bits")));
        assert!(results.iter().all(|result| caught(result) == (power > 0)), "{power} {lane}");
    }
}

/// The sum of the three parties' shares in each opening, which is its value. Elements alternate between the
/// two halves of a share; an odd number of them is followed by a zero. If `lie` names a site, party 0 flips
/// bit 0 of its first value there.
fn openings(lie: Option<&'static str>, program: Program) -> Vec<Vec<Gf128>> {
    let spy = |mut lie: Option<&'static str>, shares: Sender<Vec<Gf128>>| {
        move |site: &str, value: &mut [u8]| {
            if lie.take_if(|lie| *lie == site).is_some() {
                value[0] ^= 1;
            } else if site == "shamir: opening share" {
                shares.send(value.as_chunks().0.iter().copied().map(Gf128::from_bytes).collect()).unwrap();
            }
        }
    };
    let shares = memory::run(3, |net| {
        let (sender, shares) = channel();
        cheat::follow(Hook(spy(lie.filter(|_| net.me() == 0), sender)));
        let result = program(&mut Shamir::with_tuning(net, Security::Malicious128, DIRECT).unwrap());
        assert_eq!(result.is_ok(), lie.is_none());
        shares.try_iter().collect::<Vec<_>>()
    });
    let sum = |at: usize, i: usize| shares[0][at][i] ^ shares[1][at][i] ^ shares[2][at][i];
    let opening = |at: usize, half: usize| (0..2 * half).map(|i| sum(at, i % 2 * half + i / 2)).collect();
    (0..shares[0].len()).map(|at| opening(at, shares[0][at].len() / 2)).collect()
}

/// With nothing but zeros to verify, masks are revealed bare. None may double as a coin or return.
#[test]
fn verification_never_reveals_an_element_twice() {
    let openings =
        openings(None, |abb| [input, product, input, product].iter().try_for_each(|step| step(abb)));
    let mut seen = HashSet::new();
    assert!(
        openings.concat().iter().all(|&element| element == Gf128::ZERO || seen.insert(element.to_u128()))
    );
}

/// The second half of a certificate is zero for bits, so it shows the weight of a single error.
#[test]
fn certification_weighs_errors_by_its_coins() {
    let [coins, certificate] = &openings(Some("shamir: dealt share"), input)[..] else { panic!() };
    assert!(coins[8..] == [certificate[1], Gf128::ZERO]);
}

#[test]
fn the_product_check_weighs_errors_differently_each_time() {
    let [first, second] = [(); 2].map(|()| {
        let last = openings(Some("shamir: product share"), product).pop().unwrap();
        let length = last.len() / 2 - 1;
        (0..length).fold(last[2 * length], |defect, i| defect ^ (last[i] * last[length + i]))
    });
    assert!(first != second);
}

/// In the bits that hold no product, honest parties send zeros and ignore what others send there.
#[test]
fn padding_carries_nothing() {
    let run = |tuning, attack: &Attack| {
        simulate(5, attack, |net, probe| {
            probe.record();
            let mut abb = Shamir::with_tuning(net, Security::Malicious128, tuning)?;
            let [one_row, three_rows, word] =
                [(1, 70), (3, 70), (1, 64)].map(|(rows, lanes)| abb.constant(&BitMatrix::zero(rows, lanes)));
            let product = |scalar, vector| Product { field: Field::Gf2, scalar, vector };
            let mask = abb.random(1, 70)?;
            abb.mul(&[product(&one_row, &three_rows), product(&word, &word)])?;
            abb.mul_masked(product(&one_row, &one_row), &mask)?;
            abb.open(&[]).map(drop)
        })
    };
    let is_padding = |bit: usize| bit / 64 == 7 || (bit / 64 % 2 == 1 && bit % 64 >= 6);
    for direct_bytes in [0, usize::MAX] {
        let tuning = Tuning { randomness: Randomness::Seeded, direct_bytes, ..DIRECT };
        let honest = run(tuning, &Attack::default());
        for (from, to) in [(0, 1), (1, 0)] {
            // The setup comes first, then the products.
            for (index, length) in [(1, 64), (2, 16)] {
                assert_eq!(honest.log.wire[&(from, to)][index].len(), length);
                for bit in [0, 69, 70, 127, 197, 198, 325, 383, 384, 447, 448, 511] {
                    let fault = Fault::Wire(vec![(to, index)], Damage::Flip(bit));
                    let run = run(tuning, &Attack { corrupt: vec![from], fault });
                    let bit = bit % (8 * length);
                    assert_eq!(run.honest.iter().all(|(_, result)| result.is_ok()), is_padding(bit));
                    let others = run.log.wire.iter().filter(|(link, _)| link.0 != from);
                    let products =
                        others.flat_map(|(_, sent)| sent.iter().skip(1).take_while(|m| m.len() != DIGEST));
                    let clear = |m: &Vec<u8>| {
                        (0..8 * m.len()).all(|i| !is_padding(i) || m[i / 8] >> (i % 8) & 1 == 0)
                    };
                    assert!(products.into_iter().all(clear));
                }
            }
        }
    }
}
