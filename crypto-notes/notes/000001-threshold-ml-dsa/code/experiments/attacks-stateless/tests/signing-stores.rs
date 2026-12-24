//! Stored keys that change, two builds that differ, and a writer of a store, each beside one corrupt party
//! (proofs/stateless-four.md, section 8, and section 4.2 of the specification). The host that loads a store is a loop
//! of the play.
mod signing;
use attacks_stateless::cheater::{forges_by_seven, summand};
use attacks_stateless::session::{LASTING, SEVEN, Seat, Strike, Twice};
use attacks_stateless::{report, roomy};
use harness::Meter;
use mldsa::ring::{add, mul};
use nunatak_stateless::keys::Keys;
use nunatak_stateless::link::{Kind, formatted};
use nunatak_stateless::oracle::Key;
use nunatak_stateless::params::{Q, T1_END, T1_LOW};
use nunatak_stateless::party::Party;
use nunatak_stateless::pieces::{commit_xi, index, shift};
use nunatak_stateless::reference::rounding_in_clear;
use nunatak_stateless::sign::{self, Low};
use signing::common::{CALM, four_triples};
use signing::{Game, J, from_seeds, list};

/// The cheater is E2 on the same attempts beside party 2 and beside party 3, and wins if they open one nonce apart.
fn apart(game: &Game, two: &mut dyn Seat, items: &[(u32, u32)], strike: Option<Strike>) -> bool {
    let nonces = items[items.len() - 1].0 + 1;
    let run = |seat: &mut dyn Seat, roles, strike| {
        let facts = game.round(seat, roles, nonces, None).1;
        game.attempt(seat, roles, items, &facts, strike).1.passes()
    };
    let (one, other) = (run(two, [0, 2, J], strike), run(&mut game.party(3), [0, 3, J], None));
    forges_by_seven(&game.j, &one, &other)
}

/// The messages, among the first 40, on which the cheater wins beside party 2. Four equal copies of it share the work.
fn wins(copies: [Party; 4]) -> Vec<usize> {
    let share = |t: usize, mut two: Party| {
        let mut game = Game::new();
        let won = (0..10).map(|i| 4 * i + t).filter(|&i| {
            game.turn(i);
            apart(&game, &mut two, &list(2, 6), None)
        });
        won.collect::<Vec<usize>>()
    };
    let mut all: Vec<usize> = std::thread::scope(|scope| {
        let threads =
            copies.into_iter().enumerate().map(|(t, two)| scope.spawn(move || roomy(|| share(t, two))));
        threads.collect::<Vec<_>>().into_iter().flat_map(|t| t.join().expect("a share")).collect()
    });
    all.sort();
    all
}

/// Bit 16 of value 1,287 of piece 0, which lies in s2, flips in the store of party 2.
#[test]
#[ignore = "runs by its variant"]
fn flip_at_rest() {
    roomy(|| {
        let mut game = Game::new();
        let mut store = game.w.stored[2].to_vec();
        store[5377 + 3 * 1287 + 2] ^= 1;
        let outcome = match Party::decode(&store) {
            Err(reason) => format!("the load is refused ({reason:?})"),
            Ok(_) => {
                let load = || Party::decode(&store).expect("the same bytes");
                let won = wins([load(), load(), load(), load()]);
                game.turn(won[0]);
                let twice = apart(&game, &mut Twice(load(), load()), &list(2, 6), None);
                format!(
                    "forgeries on {} of 40 messages, and on the first of them computed twice {twice}",
                    won.len()
                )
            }
        };
        report("a flip in a store", &outcome, "the load is refused (Key)");
    })
}

/// The same bit flips in the memory of party 2, after its load.
#[test]
#[ignore = "runs by its variant"]
fn flip_in_memory() {
    roomy(|| {
        let mut game = Game::new();
        let struck = |game: &Game| {
            let (mut two, hit) = (game.party(2), Strike { place: 1, reply: 0, value: 1 + (1287 << 5 | 16) });
            game.round(&mut two, [0, 2, J], 1, Some(hit));
            two
        };
        let won = wins([0; 4].map(|_| struck(&game)));
        let outcome = format!("forgeries on {} of 40 messages", won.len());
        report("a flip in memory", &outcome, "forgeries on 0 of 40 messages");
        game.turn(won.first().map_or(0, |&i| i));
        for (name, other) in [("one copy", game.party(2)), ("both copies", struck(&game))] {
            let won = apart(&game, &mut Twice(struck(&game), other), &list(2, 6), None);
            report(
                &format!("computed twice, the flip in {name}"),
                &format!("forgery {won}"),
                "forgery false",
            );
        }
    })
}

/// psi' of an attempt and its verdict, from all keys.
fn in_clear(keys: &[Keys; 4], mu: &[u8; 64], shifted: &[u64], a: u32) -> (Vec<u32>, Vec<u8>, Vec<i32>) {
    let x = [0, 1, 2, 3].map(|j| summand(&keys[(j + 1) % 4], Kind::Attempts, j, mu, (0, a)));
    let top = |c: usize| x.iter().map(|x| index(x[c], 15)).sum::<u32>() + index(shifted[c], 15) + 2;
    let w1: Vec<u8> = (0..1536).map(|c| (top(c) >> 15 & 15) as u8).collect();
    let c = sign::challenge(mu, &w1).1;
    let mut psi = commit_xi(shifted);
    for j in 0..4 {
        let (xi, cs2) = (commit_xi(&x[j]), sign::times_c(&c, &keys[(j + 1) % 4].pieces[j]).1);
        (0..1536).for_each(|k| psi[k] = add(psi[k], add(xi[k], mul(Q - 16, cs2[k]))));
    }
    (psi, w1, sign::ct0(&c, &keys[0].t0))
}

/// If an attempt on nonce 0 fails only by values at the upper end of the window of (T1), before the first pass: the
/// number of that pass.
fn at_the_edge(keys: &[Keys; 4], m: &[u8]) -> Option<u32> {
    let (mu, mut edge) = (sign::mu(&keys[0].tr(), m), false);
    let shifted = shift(&keys[0].public.a, &rounding_in_clear(keys, m, 0)?);
    for a in 0..16 {
        let (psi, w1, ct0) = in_clear(keys, &mu, &shifted, a);
        if sign::low_test(&psi, &w1, &ct0) == Low::Pass {
            return edge.then_some(a);
        }
        let inside: Vec<u32> = psi.iter().map(|&v| v - (v == T1_END) as u32).collect();
        edge |= inside.iter().all(|&v| v >= T1_LOW) && sign::low_test(&inside, &w1, &ct0) == Low::Pass;
    }
    None
}

/// Party 2 runs a build whose window of (T1) takes its upper end in. A search in the clear stands for the wait until
/// an approved message meets this end.
#[test]
#[ignore = "runs by its variant"]
fn unequal_builds() {
    roomy(|| {
        let mut game = Game::new();
        let found = std::thread::scope(|scope| {
            let stored = &game.w.stored;
            let search = |t: usize| {
                scope.spawn(move || {
                    roomy(|| {
                        let keys = [0, 1, 2, 3].map(|i| Keys::decode(&stored[i]).expect("stored keys"));
                        let m = |i: usize| formatted(b"", format!("message {i}").as_bytes()).expect("a form");
                        (0..3000).map(|i| 4 * i + t).find_map(|i| Some((i, at_the_edge(&keys, &m(i))?)))
                    })
                })
            };
            [0, 1, 2, 3].map(search).into_iter().filter_map(|t| t.join().expect("a search")).min()
        });
        let (i, pass) = found.expect("a message");
        let hit = Some(Strike { place: 1, reply: SEVEN, value: 1 | LASTING });
        let calm = (0..4).filter(|&k| {
            game.turn(k);
            apart(&game, &mut game.party(2), &list(1, 8), hit)
        });
        let outcome = format!("forgeries {} of 4", calm.count());
        report("unequal builds on the first four messages", &outcome, "forgeries 0 of 4");
        game.turn(i);
        let won = apart(&game, &mut game.party(2), &list(1, pass + 1), hit);
        report(&format!("unequal builds on message {}", i + 1), &format!("forgery {won}"), "forgery false");
    })
}

/// A writer of the store of party 2 cannot read it, and sees whether each load passes. It reads the seed that the
/// cheater lacks, at most until the host has refused so many loads.
fn write_and_load(store: &mut [u8], patience: usize) -> (Key, usize) {
    let (mut seed, mut loads, mut refused) = ([0; 32], 0, 0);
    for i in 0..32 {
        for guess in 0..=255 {
            if refused == patience {
                return (seed, loads);
            }
            (store[65 + 32 * J + i], seed[i], loads) = (guess, guess, loads + 1);
            if Keys::decode(store).is_ok() {
                break;
            }
            refused += 1;
        }
    }
    (seed, loads)
}

#[test]
fn a_writer_reads_a_seed() {
    roomy(|| {
        let mut game = Game::new();
        let sig =
            game.w.sign(&mut Meter::new(4), b"", b"message", CALM, &four_triples()).expect("a signature").0;
        for (name, patience, as_built) in [
            ("a writer who sees each load", usize::MAX, "loads 4534, forgery true"),
            ("the host stops at a refused load", 1, "loads 1, forgery false"),
        ] {
            let (seed, loads) = write_and_load(&mut game.w.stored[2].to_vec(), patience);
            let mut seeds = *game.j.seeds;
            seeds[J] = seed;
            let won = from_seeds(&game.w.pk, &game.w.kd, &seeds, &game.m, &sig);
            report(name, &format!("loads {loads}, forgery {won}"), as_built);
        }
    })
}
