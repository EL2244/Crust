//! Requests of a coordinator that deviates, under range keys.

mod common;

use chain_side::mocks::IdealRoot;
use chain_side::range::{Range, kind::*};
use chain_side::wire::Message;
use chain_side::{Config, Ranges};
use std::{cell::RefCell, rc::Rc};

type World = common::World<IdealRoot, Range>;

fn world(seed: u64) -> World {
    let ranges = Ranges { shift: 12, keys: 3, spares: (6, 3), pace: 100_000 };
    let config = Config { slots: 32, window: 10, wait: 300, root_wait: 300, ranges, ..Config::default() };
    World::plain(4, config, seed)
}

/// Member 0 names members 1 and 2 to give shares, or member 1 twice.
#[test]
fn a_request_names_no_member_twice() {
    for (named, passes) in [([1, 2], true), ([1, 1], false)] {
        let mut world = world(1);
        let fault = move |_, _, mut message| {
            if let Message::Piece { coordinator: 0, kind: READY, body, .. } = &mut message {
                body[..2].copy_from_slice(&named);
            }
            Some(message)
        };
        world.faults.insert(0, Box::new(fault));
        world.run(60);
        assert_eq!(world.seen.iter().any(|(_, from, kind)| *from != 0 && *kind == TAG), passes);
    }
}

/// Member 0 gives member 3 the request to vouch and a false one ahead of the step before.
#[test]
fn the_first_request_of_a_coming_step_stands() {
    for true_first in [true, false] {
        let mut world = world(22);
        let held = Rc::new(RefCell::new(Vec::new()));
        let (keep, mut first) = (held.clone(), None);
        let fault = move |_, to, message: Message| {
            let Message::Piece { coordinator: 0, serial, kind, .. } = message else { return Some(message) };
            if to == 3 && *first.get_or_insert(serial) != serial {
                return None;
            }
            if to == 3 && (kind == OPEN || kind == VOUCH) {
                keep.borrow_mut().push(message);
                return None;
            }
            Some(message)
        };
        world.faults.insert(0, Box::new(fault));
        world.wait(3_000);
        let [open, vouch] = &held.take()[..] else { panic!("two requests") };
        let mut spoiled = vouch.clone();
        if let Message::Piece { body, .. } = &mut spoiled {
            body.fill(0xff);
        }
        let order = if true_first { [vouch, &spoiled, open] } else { [&spoiled, vouch, open] };
        order.into_iter().for_each(|message| world.inject(0, 3, message));
        world.wait(500);
        let vouched = world.seen.iter().any(|(_, from, kind)| *from == 3 && *kind == REPLY + VOUCH);
        assert_eq!(vouched, true_first);
    }
}
