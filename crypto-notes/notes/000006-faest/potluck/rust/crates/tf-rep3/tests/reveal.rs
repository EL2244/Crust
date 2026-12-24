//! Attacks on reveals and masked products, and tests that no pad or key is used twice.
//! Party 0 cheats, so party 2 is its predecessor and party 1 its successor.

use std::collections::HashSet;
use std::sync::{Arc, Mutex};
use tf_core::{BitMatrix, Prg};
use tf_mpc::{Abb, Error, Field, Input, Product, Result, Security, Shared};
use tf_net::{Link, cheat, memory};
use tf_rep3::{DEFAULT_TRANSCRIPT_LIMIT, Rep3};

/// Two whole groups of the hash and part of a third.
const BYTES: usize = 2 * 256 + 32;
/// Bytes to flip: single ones, and pairs that cancel if the hash repeats a key within or across groups.
const PATTERNS: [&[usize]; 7] = [&[0], &[256], &[BYTES - 1], &[0, 16], &[0, 128], &[0, 256], &[0, 512]];

/// Logs what is sent, after flipping a bit of each listed message and byte.
struct Tap {
    link: Box<dyn Link>,
    flips: Vec<(usize, usize)>,
    sent: Arc<Mutex<Vec<Vec<u8>>>>,
}

impl Link for Tap {
    fn send(&mut self, depth: u32, message: &[u8]) -> Result<()> {
        let (mut sent, mut message) = (self.sent.lock().unwrap(), message.to_vec());
        self.flips.iter().filter(|(index, _)| *index == sent.len()).for_each(|&(_, byte)| message[byte] ^= 1);
        // A party must not be saved by noticing that a peer has left.
        drop(self.link.send(depth, &message));
        sent.push(message);
        Ok(())
    }

    fn recv(&mut self, message: &mut [u8]) -> Result<u32> {
        self.link.recv(message)
    }
}

struct IgnoreChecks;

impl cheat::Script for IgnoreChecks {
    fn point(&mut self, _site: &'static str, _value: &mut [u8]) {}

    fn verdict(&mut self, _check: &'static str, _passed: bool) -> bool {
        true
    }
}

/// Messages by sender and receiver.
type Traffic = [[Vec<Vec<u8>>; 3]; 3];

/// Runs `program`, with `flips` applied to the messages from party 0 to party 1.
fn run(
    flips: &[(usize, usize)],
    program: impl Fn(&mut Rep3) -> Result<()> + Sync,
) -> (Vec<Result<()>>, Traffic) {
    let logs: [[Arc<Mutex<_>>; 3]; 3] = Default::default();
    let results = std::thread::scope(|scope| {
        let mut threads = Vec::new();
        for (from, links) in memory::mesh(3).into_iter().enumerate() {
            let tap = |(to, link): (usize, Option<_>)| {
                let flips = if (from, to) == (0, 1) { flips.to_vec() } else { Vec::new() };
                Some(Box::new(Tap { link: link?, flips, sent: logs[from][to].clone() }) as Box<dyn Link>)
            };
            let (net, program) = (memory::named(links.into_iter().enumerate().map(tap).collect()), &program);
            threads.push(scope.spawn(move || {
                if from == 0 {
                    cheat::follow(IgnoreChecks);
                }
                program(&mut Rep3::new(net, Security::Malicious128)?)
            }));
        }
        threads.into_iter().map(|thread| thread.join().unwrap()).collect()
    });
    (results, logs.map(|row| row.map(|log| log.lock().unwrap().clone())))
}

fn honest_traffic(program: impl Fn(&mut Rep3) -> Result<()> + Sync) -> Traffic {
    let (results, sent) = run(&[], program);
    assert!(results.iter().all(Result::is_ok), "{results:?}");
    sent
}

fn rejects_tag(result: &Result<()>) -> bool {
    matches!(result, Err(Error::Abort("opened shares")))
}

/// Aborting later is not enough: once the honest parties disagree, the end of the check leaks.
#[test]
fn an_equivocation_stops_both_honest_parties_by_the_second_toss() {
    for (limit, layers) in [(DEFAULT_TRANSCRIPT_LIMIT, 3), (0, 1)] {
        // Message 0 is part of a seed.
        let in_layer = |layer| PATTERNS.map(|bytes| bytes.iter().map(|&byte| (layer, byte)).collect());
        let in_two_layers = (2..=layers).map(|layer| vec![(1, 0), (layer, 0)]);
        for flips in (1..=layers).flat_map(in_layer).chain(in_two_layers) {
            let (results, sent) = run(&flips, |abb| {
                abb.set_transcript_limit(limit);
                let x = &abb.random(1, 8 * BYTES)?;
                for _ in 0..layers {
                    let mask = abb.random(1, 8 * BYTES)?;
                    abb.mul_masked(Product { field: Field::Gf2, scalar: x, vector: x }, &mask)?;
                }
                abb.open(&[]).map(drop)
            });
            assert!(rejects_tag(&results[1]) && results[2].is_err(), "{flips:?}: {results:?}");
            // Besides the setup and the masked products: a tag from party 1, and two tosses from party 2.
            assert!(sent[1][0].len() <= layers + 2 && sent[2][0].len() <= layers + 3, "{flips:?}");
        }
    }
}

#[test]
fn errors_in_a_revealed_share_do_not_cancel() {
    // The pad follows the share. Part of a seed and an empty message come before both.
    for bytes in PATTERNS.into_iter().chain([&[0, BYTES][..]]) {
        let (results, _) = run(&bytes.iter().map(|&byte| (2, byte)).collect::<Vec<_>>(), |abb| {
            let secret = abb.random(1, 8 * BYTES)?;
            abb.open(&[&secret]).map(drop)
        });
        assert!(rejects_tag(&results[1]), "{bytes:?}: {results:?}");
    }
}

/// Party 1 is given one wrong coin and ignores the tag. The check would still pass if a constant, or
/// another coin, had taken that coin's place.
#[test]
fn every_coin_of_the_check_is_used() {
    let program = |abb: &mut Rep3| {
        if abb.net().me() == 1 {
            cheat::follow(IgnoreChecks);
        }
        let (bytes, large) = (abb.random(8, 512)?, abb.random(1, 128)?);
        abb.mul(&[Product { field: Field::Gf2, scalar: &bytes.select_rows([0]), vector: &bytes }])?;
        abb.gf256_inverse(&bytes)?;
        abb.chi(&bytes.select_rows(0..5))?;
        abb.gf128_mul(&large, &large)?;
        abb.open(&[]).map(drop)
    };
    let sent = honest_traffic(program);
    // Theta, the runs, the relations, the tiles and the group; then r; then alpha.
    for (message, coins) in [(2, 1 + 4 + 8 + 3 + 1), (3, 2), (4, 32)] {
        assert_eq!(sent[0][1][message].len(), 16 * (coins + 1));
        for coin in 0..coins {
            let result = run(&[(message, 16 * coin)], program).0.remove(2);
            assert!(
                matches!(result, Err(Error::Abort("shares of the check"))),
                "{message}, {coin}: {result:?}"
            );
        }
    }
}

#[test]
fn each_seed_is_the_sum_of_two_parts_that_are_used_nowhere_else() {
    let shares = Mutex::new(Vec::new());
    let sent = honest_traffic(|abb| {
        let share = abb.random(2, 128)?.into_planes().remove(0);
        shares.lock().unwrap().push((abb.net().me(), share));
        Ok(())
    });
    assert_eq!(sent.iter().flatten().flatten().collect::<HashSet<_>>().len(), 6);
    for (party, share) in shares.into_inner().unwrap() {
        let prev = (party + 2) % 3;
        let seed = std::array::from_fn(|i| sent[party][prev][0][i] ^ sent[prev][party][0][i]);
        assert_eq!(share, Prg::new(seed).matrix(2, 128));
    }
}

/// On zero shares every message consists of pads, coins and random parts. In the last message, an
/// unscaled random part that is used for two entries would show as a repeat.
#[test]
fn no_pad_or_random_part_is_used_twice() {
    for tiles in [1, 9] {
        let sent = honest_traffic(|abb| {
            let zero = |rows| Shared::zero(2, rows, tiles * 64 * 512);
            let product = Product { field: Field::Gf2, scalar: &zero(1), vector: &zero(2) };
            abb.mul(&[product, product])?;
            abb.mul_masked(product, &zero(2))?;
            abb.gf256_inverse(&zero(8))?;
            abb.chi(&zero(5))?;
            abb.gf128_mul(&Shared::zero(2, 600, 128), &Shared::zero(2, 600, 128))?;
            abb.open(&[]).map(drop)
        });
        for messages in sent.iter().flatten() {
            let mut seen = HashSet::new();
            assert!(messages.iter().flat_map(|message| message.chunks(16)).all(|block| seen.insert(block)));
        }
    }
}

#[test]
fn every_input_brings_back_the_wait_before_an_opening() {
    let sent = honest_traffic(|abb| {
        let value = BitMatrix::zero(1, 128);
        let value = (abb.net().me() == 1).then_some(&value);
        for _ in 0..3 {
            abb.input(&[Input { owner: 1, shape: (1, 128), value }])?;
            abb.open(&[])?;
        }
        Ok(())
    });
    assert_eq!(sent[1][2].iter().filter(|message| message.is_empty()).count(), 3);
}

/// A long layer leaves its messages in the buffers, and none of that may reach a shorter one.
#[test]
fn short_and_empty_layers_can_follow_long_ones() {
    for sizes in [&[2000, 1, 513, 0, 504, 505, 9, 1023][..], &[0]] {
        honest_traffic(|abb| {
            for &lanes in sizes {
                let bytes = abb.random(8, lanes)?;
                abb.gf256_inverse(&bytes)?;
                abb.chi(&bytes.select_rows(0..5))?;
            }
            let large = abb.random(1, 128)?;
            abb.gf128_mul(&large, &large)?;
            abb.open(&[]).map(drop)
        });
    }
}
