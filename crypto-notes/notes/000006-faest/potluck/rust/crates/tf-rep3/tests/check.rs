//! Attacks aimed at the joint check. Party 0 cheats and stays consistent with its lies.

use std::sync::{Arc, Mutex};
use tf_core::{Prg, prg::Seed};
use tf_mpc::{Abb, Error, Field, Product, Result, Security, Shared};
use tf_net::{Link, Net, cheat, memory};
use tf_rep3::Rep3;

/// Whole words, so that every bit at a cheating point is a real lane, but not whole tiles.
const LANES: usize = 64 * 1100;
/// The visits to "product share" in [`program`]: three plain products, an inversion, chi and GF(2^128).
const MESSAGES: usize = 3 + 4 + 1 + 1;

/// Flips the listed bits at the listed visits to one cheating point, and ignores failed checks.
struct Flips {
    site: &'static str,
    /// Visits and bits. A bit index wraps around the length of the value.
    flips: Vec<(usize, isize)>,
    /// The length in bits at each visit so far.
    visits: Arc<Mutex<Vec<isize>>>,
}

impl cheat::Script for Flips {
    fn point(&mut self, site: &'static str, value: &mut [u8]) {
        if site == self.site {
            let (mut visits, length) = (self.visits.lock().unwrap(), 8 * value.len() as isize);
            for &(_, bit) in self.flips.iter().filter(|(visit, _)| *visit == visits.len()) {
                value[bit.rem_euclid(length) as usize / 8] ^= 1 << bit.rem_euclid(8);
            }
            visits.push(length);
        }
    }

    fn verdict(&mut self, _check: &'static str, _passed: bool) -> bool {
        true
    }
}

type Operand = fn(&mut Rep3, usize, usize) -> Result<Shared>;
const RANDOM: Operand = |abb, rows, lanes| abb.random(rows, lanes);
const ZERO: Operand = |_, rows, lanes| Ok(Shared::zero(2, rows, lanes));

/// One layer of each kind, and then an empty opening.
fn program(net: Net, lanes: usize, operand: Operand) -> Result<()> {
    let abb = &mut Rep3::new(net, Security::Malicious128)?;
    for field in [Field::Gf2, Field::Gf4, Field::Gf16] {
        let (scalar, vector) = (operand(abb, field.degree(), lanes)?, operand(abb, 8, lanes)?);
        abb.mul(&[Product { field, scalar: &scalar, vector: &vector }])?;
    }
    let (bytes, rows, large) =
        (operand(abb, 8, lanes)?, operand(abb, 5, lanes)?, operand(abb, lanes.div_ceil(64), 128)?);
    abb.gf256_inverse(&bytes)?;
    abb.chi(&rows)?;
    abb.gf128_mul(&large, &large)?;
    abb.open(&[]).map(drop)
}

/// Returns the honest parties' results and the length of each value at `site`.
fn attack(
    lanes: usize,
    operand: Operand,
    site: &'static str,
    flips: &[(usize, isize)],
) -> (Vec<Result<()>>, Vec<isize>) {
    let visits = Arc::new(Mutex::new(Vec::new()));
    let mut results = memory::run(3, |net| {
        if net.me() == 0 {
            cheat::follow(Flips { site, flips: flips.to_vec(), visits: visits.clone() });
        }
        program(net, lanes, operand)
    });
    (results.split_off(1), visits.lock().unwrap().clone())
}

fn assert_caught(lanes: usize, operand: Operand, site: &'static str, flips: &[(usize, isize)]) {
    let expected = if site == "check opening" { "shares of the check" } else { "products" };
    for result in attack(lanes, operand, site, flips).0 {
        assert!(
            matches!(result, Err(Error::Abort(check)) if check == expected),
            "{site} {flips:?}: {result:?}"
        );
    }
}

fn lengths(lanes: usize, site: &'static str) -> Vec<isize> {
    let (results, lengths) = attack(lanes, RANDOM, site, &[]);
    assert!(results.iter().all(Result::is_ok));
    lengths
}

#[test]
fn one_wrong_product_is_caught_anywhere() {
    let mut prg = Prg::new([1; 32]);
    assert_eq!(lengths(LANES, "product share").len(), MESSAGES);
    for message in 0..MESSAGES {
        for bit in [0, -1].into_iter().chain((0..10).map(|_| isize::from_le_bytes(prg.bytes()))) {
            assert_caught(LANES, RANDOM, "product share", &[(message, bit)]);
        }
    }
}

/// On zero, errors in the first three rounds of an inversion leave its output right. With three
/// lanes, most bits of each byte are padding, which the fused gates check like any other lane.
#[test]
fn every_bit_of_the_fused_gates_is_checked() {
    for (message, length) in lengths(3, "product share").into_iter().enumerate().skip(3) {
        (0..length).for_each(|bit| assert_caught(3, ZERO, "product share", &[(message, bit)]));
    }
}

/// Two errors would cancel if their lanes, runs, gates, tiles, relations or kinds had equal weights.
#[test]
fn two_wrong_products_do_not_cancel() {
    for (message, length) in lengths(LANES, "product share").into_iter().enumerate() {
        let distances = (0..length.ilog2()).map(|power| 1 << power).chain([5 << 9, 5 << 15]);
        for distance in distances {
            assert_caught(LANES, RANDOM, "product share", &[(message, 0), (message, distance)]);
        }
        for other in 0..message {
            assert_caught(512, RANDOM, "product share", &[(message, 0), (other, 0)]);
        }
    }
    // Gates 1 and 8 mirror each other in the grid, so they would cancel at a point on its diagonal.
    assert_caught(LANES, RANDOM, "product share", &[(0, 512), (0, 8 * 512)]);
}

/// Slack in any part of any message would let a cheater move an error there.
#[test]
fn every_message_of_the_check_is_checked() {
    let mut prg = Prg::new([3; 32]);
    for (site, messages) in [("check share", 4), ("check opening", 1)] {
        assert_eq!(lengths(10 * LANES, site).len(), messages);
        for message in 0..messages {
            for bit in [0, -1, isize::from_le_bytes(prg.bytes())] {
                assert_caught(10 * LANES, RANDOM, site, &[(message, bit)]);
            }
        }
        for (message, length) in lengths(1, site).into_iter().enumerate() {
            (0..length)
                .step_by(3 * 128 + 1)
                .for_each(|bit| assert_caught(1, RANDOM, site, &[(message, bit)]));
        }
    }
}

/// Logs what is sent, and closes instead of sending more than `limit` messages. Its owner carries on.
struct Tap {
    link: Option<Box<dyn Link>>,
    limit: usize,
    sent: Arc<Mutex<Vec<Vec<u8>>>>,
}

impl Link for Tap {
    fn send(&mut self, depth: u32, message: &[u8]) -> Result<()> {
        let mut sent = self.sent.lock().unwrap();
        self.link.take_if(|_| sent.len() == self.limit);
        sent.push(message.to_vec());
        self.link.as_mut().map(|link| link.send(depth, message));
        Ok(())
    }

    fn recv(&mut self, message: &mut [u8]) -> Result<u32> {
        self.link.as_mut().map_or(Ok(0), |link| link.recv(message))
    }
}

/// The messages by sender and receiver, if party 0 sends `victim` no more than `limit`.
fn traffic(lanes: usize, operand: Operand, victim: usize, limit: usize) -> [[Vec<Vec<u8>>; 3]; 3] {
    let logs: [[Arc<Mutex<_>>; 3]; 3] = Default::default();
    std::thread::scope(|scope| {
        for (from, links) in memory::mesh(3).into_iter().enumerate() {
            let tap = |(to, link): (usize, Option<_>)| {
                let limit = if (from, to) == (0, victim) { limit } else { usize::MAX };
                Some(Box::new(Tap { link: Some(link?), limit, sent: logs[from][to].clone() }) as Box<dyn Link>)
            };
            let net = memory::named(links.into_iter().enumerate().map(tap).collect());
            scope.spawn(move || program(net, lanes, operand));
        }
    });
    logs.map(|row| row.map(|log| log.lock().unwrap().clone()))
}

/// If every share is zero, so is any message that lacks its mask, pad or random part.
#[test]
fn every_message_is_masked() {
    for message in traffic(2 * LANES, ZERO, 2, usize::MAX).iter().flatten().flatten() {
        assert!(!message.windows(8).any(|window| window == [0; 8]), "an unmasked value was sent");
    }
}

/// While party 0 holds back the message before a toss, it gets no share of those coins from party 2,
/// and from party 1 only the tag, although party 1 has all three shares.
#[test]
fn coins_stay_hidden_until_the_message_before_them_has_arrived() {
    for toss in 0..3 {
        // The seed and the products come first; then tags and shares of the check alternate.
        let withheld = MESSAGES + 2 * toss;
        let sent = traffic(1, RANDOM, 2, withheld);
        // A successor gets part of a seed and an empty message before any coins.
        assert_eq!((sent[0][1].len(), sent[2][0].len()), (2 + toss + 1, 2 + toss));
        assert_eq!(sent[1][0].len(), withheld + 2);
    }
}

/// The seed that party 0 shares with party 1 affects both the coins and its errors. Party 2 needs no
/// product from party 1, so it has to wait for it on purpose.
#[test]
fn coins_stay_hidden_until_every_seed_is_fixed() {
    let sent = traffic(1, RANDOM, 1, 0);
    assert_eq!(sent[2][0].concat().len(), size_of::<Seed>());
}
