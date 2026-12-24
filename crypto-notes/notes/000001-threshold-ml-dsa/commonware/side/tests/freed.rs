//! The blocks of a set-up, of a node and of an actor hold no copy of the lasting secret, before or after their end.
//! The tests read these blocks through /proc/self/mem.
#![cfg(target_os = "linux")]

mod common;

use chain_scheme::Plain;
use chain_side::actor::Actor;
use chain_side::mocks::IdealRoot;
use chain_side::nilas::{Nilas, Setup};
use chain_side::{Config, Node, Out, Scheme, range::Range};
use common::{World, identities};
use commonware_actor::Feedback;
use commonware_consensus::Reporter;
use commonware_runtime::{Runner as _, deterministic};
use commonware_utils::NZUsize;
use std::{fs::File, hint::black_box, os::unix::fs::FileExt};

static LASTING: [u8; 64] = *b"These sixty-four bytes stand for the secret that lasts all terms";

/// Whether the block at this place holds eight bytes of the secret.
fn holds<T>(at: *const T) -> bool {
    let mut block = vec![0; size_of::<T>()];
    File::open("/proc/self/mem").unwrap().read_exact_at(&mut block, at as u64).unwrap();
    block.windows(8).any(|bytes| LASTING.chunks(8).any(|part| part == bytes))
}

fn closes<S: Scheme<Setup = Setup>>() {
    let mut world = World::<IdealRoot, S>::plain(4, Config::default(), 1);
    let setup = Setup::new([1; 32], &LASTING);
    let (config, party, me) = (world.config.clone(), world.parties[0].clone(), world.ids[0]);
    let node = Node::<S, _, IdealRoot>::new(config, &setup, party, me, 0, 0, None, None, &mut world.rng);
    let node = black_box(Box::new(node.ok().unwrap()));
    let at = &raw const *node;
    assert!(!holds(at), "in the node of {}", std::any::type_name::<S>());
    drop(node.close());
    assert!(!holds(at), "in the freed block");
}

#[test]
fn the_lasting_secret_lies_outside_the_node() {
    closes::<Nilas>();
    closes::<Range>();
}

#[derive(Clone)]
struct Nobody;

impl Reporter for Nobody {
    type Activity = Out;

    fn report(&mut self, _: Out) -> Feedback {
        Feedback::Ok
    }
}

#[test]
fn the_lasting_secret_lies_outside_the_actor() {
    deterministic::Runner::default().start(|context| async move {
        let setup = black_box(Setup::new([1; 32], &LASTING));
        let secret = &raw const *setup.lasting;
        assert!(holds(secret), "the search sees the secret");
        assert!(!holds(&setup), "in the set-up");
        let (config, me) = (Config::default(), &identities(1)[0]);
        let (actor, _mailbox) = Actor::<_, _, Plain, Nilas, IdealRoot, _>::new(
            context,
            config,
            setup,
            me,
            None,
            None,
            Nobody,
            NZUsize!(1),
        );
        let actor = black_box(Box::new(actor));
        assert!(!holds(&*actor), "in the actor");
        drop(actor);
        assert!(!holds(secret), "in the freed box");
    });
}
