//! Messages that are changed at random cause no panic, no false signature and no false certificate.

mod common;

use chain_side::Config;
use chain_side::wire::{Form, Message};
use common::{World, identities};

fn config() -> Config {
    Config { slots: 4, window: 5, endorse: true, root_wait: 300, ..Config::default() }
}

#[test]
fn signing_goes_on_beside_a_garbled_member() {
    for seed in 0..6 {
        let mut world = <World>::rooted(4, config(), seed);
        world.garbled = Some(seed as usize % 4);
        world.run(120);
        world.wait(500);
        world.assert_true();
        assert!(world.covered(20, 110).into_iter().all(|lag| lag.is_some_and(|lag| lag <= 2000)));
    }
}

#[test]
fn the_root_bears_a_garbled_holder_across_a_turn() {
    let ids: Vec<_> = identities(5).iter().map(|id| chain_core::hash::identity(id.as_ref())).collect();
    for garbled in [0, 3, 4] {
        let parts = chain_side::mocks::launch(&ids, 4, false).into_iter().map(Some).collect();
        let config = Config { slots: 448, window: 40, ..config() };
        let mut world: World<_> = World::new(4, config, garbled as u64, parts);
        world.garbled = Some(garbled);
        world.run(80);
        world.turn(&[0, 1, 2, 4]);
        let since = world.now;
        world.run(160);
        world.assert_true();
        assert!(world.cards.iter().any(|((_, form), (at, ..))| *form == Form::Rooted && *at > since));
    }
}

#[test]
fn spoiled_signatures_are_not_reported() {
    let mut world = <World>::rooted(4, config(), 1);
    let spoil = |_, _, message| match message {
        Message::Signed { height, header, card, mut signature } => {
            signature[100] ^= 1;
            Some(Message::Signed { height, header, card, signature })
        }
        message => Some(message),
    };
    world.faults.insert(1, Box::new(spoil));
    world.run(40);
    world.assert_true();
}
