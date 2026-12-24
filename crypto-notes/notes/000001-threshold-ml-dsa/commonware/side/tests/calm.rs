//! All members are honest.

mod common;

use chain_side::wire::Form;
use chain_side::{Config, Rooting, card};
use common::World;
use harness::stock::{assert_refused, assert_verifies};
use std::collections::BTreeSet;

fn small() -> Config {
    Config { slots: 8, window: 10, ..Config::default() }
}

#[test]
fn each_final_header_is_signed() {
    for (n, direct, lag) in [(4, true, 100), (4, false, 200), (10, true, 150), (25, true, 150)] {
        let mut world = <World>::plain(n, Config { direct, ..Config::default() }, 1);
        world.wait(500);
        world.run(3 * n as u64);
        world.wait(500);
        let first = world.first();
        assert_eq!(first.len(), 3 * n);
        let mut lags: Vec<u64> = first.iter().map(|(h, s)| s.at - world.final_at[*h as usize]).collect();
        lags.sort_unstable();
        assert_eq!(lags[lags.len() / 2], lag);
        assert_eq!(world.keys(), n);
        world.assert_true();
        println!("n = {n}: {:?} bytes a block", world.sent.iter().sum::<u64>() / (3 * n * n) as u64);
    }
}

#[test]
fn a_client_takes_a_header_on_each_certificate() {
    let mut world = <World>::rooted(7, Config { endorse: true, ..small() }, 2);
    world.run(30);
    world.wait(1000);
    let signed = world.first()[&25].clone();
    let header = &world.chain[25];
    let (committee, domain) = (world.parties[0].voters().committee(), world.domain());
    let (_, card, vouches) = &world.cards[&(signed.card, Form::Vouched)];
    let (_, _, endorsements) = &world.cards[&(signed.card, Form::Endorsed)];
    let (_, _, path) = &world.cards[&(signed.card, Form::Rooted)];
    let root = world.root_key.as_ref().unwrap();
    assert!(card::vouched(committee, &domain, 3, card, vouches));
    assert!(card::endorsed(committee, &domain, card, endorsements));
    assert!(card::rooted(root, card, path));
    assert!(card::signed(8, card, header, &signed.signature));
    let key = card::Card::decode(card).unwrap().key;
    let message = card::on_header(&signed.header);
    assert_verifies(&key, b"", &message, &signed.signature);
    assert_refused(&key, b"", &card::on_header(&[0; 48]), &signed.signature);

    // The same signature serves no other header, and certificates serve no other card or use.
    assert!(!card::signed(8, card, &world.chain[24], &signed.signature));
    assert!(!card::signed(2, card, header, &signed.signature));
    let mut other = card.clone();
    *other.last_mut().unwrap() ^= 1;
    assert!(!card::vouched(committee, &domain, 3, &other, vouches));
    assert!(!card::endorsed(committee, &domain, &other, endorsements));
    assert!(!card::rooted(root, &other, path));
    assert!(!card::endorsed(committee, &domain, card, vouches));
    assert!(!card::vouched(committee, &[0; 48], 3, card, vouches));
}

#[test]
fn keys_are_made_ahead_and_the_root_signs_once_a_generation() {
    let mut world = <World>::rooted(4, small(), 3);
    world.run(4 * 32);
    world.wait(500);
    assert_eq!(world.first().len(), 4 * 32);
    assert_eq!(world.keys(), 4 * 5);
    let roots: BTreeSet<&[u8]> = world
        .cards
        .iter()
        .filter(|((_, form), _)| *form == Form::Rooted)
        .map(|(_, (_, _, certificate))| &certificate[certificate.len() - 3309..])
        .collect();
    assert!(roots.len() <= 5, "{} signatures of the root", roots.len());
    // From the second generation on, the certificate stands before the key's first signature.
    for (height, signed) in world.first().range(32..4 * 32) {
        assert!(world.cards[&(signed.card, Form::Rooted)].0 <= signed.at, "height {height}");
    }
    assert!(world.nodes.iter().flatten().all(|node| node.load().0 <= 8 && node.load().1 <= 12));
}

/// Keys are made ahead and renewed by age. With fewer than five runs, they would push out the serving key.
#[test]
fn new_keys_leave_the_serving_one_if_the_settings_fit() {
    let run = |runs: usize, ahead: u64, life: u64| {
        let mut world = <World>::plain(4, Config { runs, ahead, life, ..small() }, 3);
        world.wait(500);
        world.run(4 * 32);
        world.wait(500);
        let lags =
            world.first().into_iter().map(|(height, signed)| signed.at - world.final_at[height as usize]);
        (lags.len(), lags.max(), world.keys())
    };
    let all = |runs: usize| {
        [run(runs, 0, 3_600_000), run(runs, 2, 3_600_000), run(runs, 2, 5600), run(runs, 2, 6000)]
    };
    let wide = all(8);
    assert_eq!((wide[1].0, wide[1].2), (4 * 32, 4 * 5));
    for runs in 0..8 {
        let fits = Config { runs, ..small() }.fits(4);
        assert_eq!(all(runs), if fits { wide } else { [(0, None, 0); 4] }, "{runs} runs");
    }
    assert!(Config { runs: 5, ..small() }.fits(4));
}

/// Members lag by less than a wait. In rows 2 and 3 Reveals on two keys of member 0 wait at once.
#[test]
fn a_lag_under_the_wait_makes_nobody_late() {
    for (block, lag, burst) in [(60, 200, false), (60, 350, false), (130, 100, true)] {
        let mut world = <World>::plain(4, Config { slots: 8, ..Config::default() }, 1);
        (world.delay, world.lag) = (20, vec![0, lag, lag, lag]);
        world.wait(1000);
        for height in 1..=100 {
            world.block = if burst && matches!(height % 32, 29..=31 | 0) { 0 } else { block };
            world.run(1);
        }
        world.wait(2000);
        world.assert_true();
        let cards = world.cards.values().map(|(_, card, _)| card::Card::decode(card).unwrap());
        let sets: BTreeSet<_> =
            cards.filter(|card| card.terms.coordinator == 0).map(|card| card.signers).collect();
        assert_eq!((world.first().len(), sets.len()), (100, 1), "blocks of {block} ms, lag {lag} ms");
    }
}

#[test]
fn a_turn_ends_all_keys_and_signing_goes_on() {
    let mut world = <World>::rooted(4, Config { rooting: Rooting::Turns, ..small() }, 4);
    world.run(10);
    let old = world.domain();
    world.turn(&[0, 1, 2, 3]);
    world.run(20);
    world.wait(500);
    world.assert_true();
    let root = world.root_key.clone().unwrap();
    let (_, header, signature) = world.turns.last().unwrap();
    assert_eq!(*header, world.domain());
    assert!(card::turned(&root, &world.chain[11], signature));
    assert!(!card::turned(&root, &world.chain[0], signature));
    for (height, signed) in world.first().range(12..) {
        let card = card::Card::decode(&world.cards[&(signed.card, Form::Vouched)].1).unwrap();
        assert_ne!(card.terms.domain, old, "height {height}");
    }
    assert!(world.covered(11, 31).iter().all(|lag| lag.is_some_and(|lag| lag <= 800)));
}
