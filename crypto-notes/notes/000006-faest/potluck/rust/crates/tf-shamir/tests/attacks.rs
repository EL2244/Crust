//! Attacks on particular steps. The common suite accepts any abort; these ask for an early one.

use tf_core::{BitMatrix, Prg};
use tf_mpc::{Abb, Error, Field, Input, Product, Result, Security};
use tf_net::adversary::{Attack, Damage, Fault, Log, Message, draw, simulate};
use tf_net::{cheat, memory};
use tf_shamir::Randomness::{Dealt, Seeded};
use tf_shamir::{Shamir, Tuning};

const PARTIES: usize = 5;
const LANES: usize = 512;

const DIRECT: Tuning = Tuning { randomness: Seeded, direct_bytes: usize::MAX, record_bytes: usize::MAX };
const RELAYED: Tuning = Tuning { randomness: Dealt, direct_bytes: 0, ..DIRECT };

/// The lengths that identify some of the messages of [`square`].
const DIGEST: usize = 32;
const CERTIFICATE: usize = 3 * 16;
const GRID: usize = 161 * 16;
const QUADRATIC_FORM: usize = 560 * 16;
const LAST_OPENING: usize = 33 * 16;

/// Party 0 gives an input, which is squared in step 1 and verified in step 2. If `lie` is one of
/// party 0's messages from an honest run, that copy alone is altered.
fn square(tuning: Tuning, lie: Option<&Message>) -> Log {
    let fault = lie.map_or(Fault::None, |message| Fault::Wire(vec![message.slot], Damage::Flip(0)));
    let run = simulate(PARTIES, &Attack { corrupt: vec![0], fault }, |net, probe| {
        let (zero, me) = (BitMatrix::zero(1, LANES), net.me());
        let mut abb = Shamir::with_tuning(net, Security::Malicious128, tuning)?;
        probe.step(1);
        let x = &abb.input(&[Input { owner: 0, shape: (1, LANES), value: (me == 0).then_some(&zero) }])?[0];
        let product = Product { field: Field::Gf2, scalar: x, vector: x };
        abb.mul(&[product])?;
        let mask = abb.random(1, LANES)?;
        abb.mul_masked(product, &mask)?;
        probe.step(2);
        abb.open(&[])
    });
    assert!(run.honest.iter().all(|(_, result)| result.is_ok() == lie.is_none()), "{lie:?}");
    run.log
}

fn honest_parties_sent(log: &Log, length: usize) -> bool {
    log.messages.iter().any(|message| message.from != 0 && message.length == length)
}

fn from_0_to(peer: usize, log: &Log) -> impl Iterator<Item = &Message> {
    log.messages.iter().filter(move |message| (message.from, message.slot.0) == (0, peer))
}

/// A wrong seed, dealt share, sum or published value at one party makes a sharing of something other
/// than a bit, on which the product check would leak.
#[test]
fn improper_sharings_stop_everyone_before_the_product_check() {
    for tuning in [DIRECT, RELAYED] {
        let honest = square(tuning, None);
        assert!(honest_parties_sent(&honest, GRID));
        // Party 1 is in party 0's court, so the seed of its shares is not used, whereas party 4's is.
        let mut lies: Vec<_> = from_0_to(1, &honest).skip(1).filter(|message| message.step < 2).collect();
        lies.extend(from_0_to(4, &honest).next());
        assert_eq!(lies.len(), 4 + usize::from(tuning.randomness == Dealt));
        assert!(lies.into_iter().all(|lie| !honest_parties_sent(&square(tuning, Some(lie)), GRID)));
    }
}

/// A cheater learns each coin from the first honest party that it answers. If it could then tell
/// the others something else, it could repair a false claim and still open a sharing of degree `t`.
#[test]
fn equivocation_inside_the_check_stops_everyone_before_its_last_opening() {
    let honest = square(RELAYED, None);
    for length in [GRID, QUADRATIC_FORM] {
        let lie = from_0_to(1, &honest).find(|message| message.length == length).unwrap();
        let log = square(RELAYED, Some(lie));
        let last = |party| log.messages.iter().rfind(|message| message.from == party).unwrap();
        assert!((1..PARTIES).all(|party| last(party).length == DIGEST));
    }
}

/// A dealer that has seen a coin could choose its last shares to fit, so all of them must be in
/// before the barrier, which is the first exchange of digests.
#[test]
fn nothing_but_dealings_precedes_the_barrier_and_none_follows_it() {
    const DEALING: usize = 3 * 3 * 136 * 8;
    let honest = square(RELAYED, None);
    let lengths: Vec<_> =
        from_0_to(1, &honest).filter(|message| message.step == 2).map(|message| message.length).collect();
    let (before, after) = lengths.split_at(lengths.iter().position(|&length| length == DIGEST).unwrap());
    assert!(
        !before.is_empty() && before.iter().all(|&length| length == DEALING) && !after.contains(&DEALING)
    );
}

/// Every share here is zero, so whatever is sent about them unmasked is zero.
#[test]
fn verification_masks_what_it_sends() {
    let run = simulate(PARTIES, &Attack::default(), |net, _| {
        let mut abb = Shamir::with_tuning(net, Security::Malicious128, RELAYED).unwrap();
        abb.random(0, 0).and_then(|_| abb.open(&[])).unwrap();
        let zero = &abb.constant(&BitMatrix::zero(1, LANES));
        abb.mul_masked(Product { field: Field::Gf2, scalar: zero, vector: zero }, zero).unwrap();
        abb.open(&[]).unwrap();
    });
    assert!(
        [CERTIFICATE, GRID, QUADRATIC_FORM, LAST_OPENING]
            .iter()
            .all(|&length| honest_parties_sent(&run.log, length))
    );
    assert!(
        run.log
            .messages
            .iter()
            .flat_map(|message| message.prefix.chunks(16))
            .all(|element| element != [0; 16])
    );
}

/// Flips one bit of its product share in one round, stays consistent with that, and never aborts.
struct FlipProduct {
    rounds_to_wait: usize,
    bit: usize,
}

impl cheat::Script for FlipProduct {
    fn point(&mut self, site: &'static str, value: &mut [u8]) {
        if site == "shamir: product share" {
            value[self.bit / 8 % value.len()] ^= u8::from(self.rounds_to_wait == 0) << (self.bit % 8);
            self.rounds_to_wait = self.rounds_to_wait.wrapping_sub(1);
        }
    }

    fn verdict(&mut self, _: &'static str, _: bool) -> bool {
        true
    }
}

/// Seven rounds of products, of every kind and longer than one tile of the check.
fn all_gates(abb: &mut Shamir) -> Result<()> {
    let (x, elements) = (abb.random(8, 70 * LANES)?, abb.random(600, 128)?);
    abb.gf256_inverse(&x)?;
    abb.chi(&x.select_rows(0..5))?;
    abb.mul(&[Product { field: Field::Gf4, scalar: &x.select_rows(0..2), vector: &x }])?;
    abb.gf128_mul(&elements, &elements)?;
    abb.open(&[]).map(drop)
}

#[test]
fn an_error_in_any_row_of_any_gate_is_caught() {
    let coins = &mut Prg::new([6; 32]);
    for (round, rows) in [4, 2, 4, 8, 5, 3, 3].into_iter().enumerate() {
        for row in 0..rows {
            let parties = if row == 1 { 21 } else { PARTIES };
            let (cheater, bit) =
                (draw(coins) % parties, LANES * (draw(coins) % 1000 * rows + row) + draw(coins) % LANES);
            let mut results = memory::run(parties, |net| {
                if net.me() == cheater {
                    cheat::follow(FlipProduct { rounds_to_wait: round, bit });
                }
                all_gates(&mut Shamir::new(net, Security::Malicious128)?)
            });
            drop(results.remove(cheater));
            assert!(
                results.iter().all(|result| matches!(result, Err(Error::Abort("products")))),
                "{round} {row}"
            );
        }
    }
}
