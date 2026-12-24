//! End to end: three parties take a stock key or make one, prepare batches and sign, one attempt at a time and several
//! in parallel, under all six orders of the roles; the world checks every signature with the stock verifiers.
mod common;

use common::World;
use harness::seed::Seeds;
use harness::{Meter, Phase, Setting, bench};
use nunatak::Roles;

#[test]
fn signatures_verify_one_attempt_at_a_time_and_in_parallel_under_all_roles() {
    let mut world = World::import(Seeds::Fixed("protocol"));
    let mut meter = Meter::new(3);
    for (d, e1, e2) in [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)] {
        let roles = Roles::new(d, e1, e2).unwrap();
        for width in [1, 3] {
            for i in 0..2 {
                let message = format!("message {d}{e1}{e2} {width} {i}");
                world.sign(&mut meter, roles, b"ctx", message.as_bytes(), width, 8).unwrap();
            }
        }
    }
}

/// A key made with no trusted party signs under all six orders of the roles, with an empty context (which all three
/// stock verifiers check) and with one, one attempt at a time and two in parallel.
#[test]
fn a_generated_key_signs_under_every_order_of_the_roles() {
    let mut meter = Meter::new(3);
    let mut world = World::generate(&mut meter, Seeds::Fixed("protocol/generated")).unwrap();
    for (d, e1, e2) in [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)] {
        let roles = Roles::new(d, e1, e2).unwrap();
        for (ctx, width) in [(&b""[..], 1), (&b"ctx"[..], 2)] {
            let message = format!("message {d}{e1}{e2} {width}");
            world.sign(&mut meter, roles, ctx, message.as_bytes(), width, 4).unwrap();
        }
    }
}

/// The same batch decides the same attempts in the same order, so the count up to the release does not depend on the
/// width of a set.
#[test]
fn attempts_count_up_to_the_release_at_any_width() {
    let roles = Roles::new(2, 0, 1).unwrap();
    let counted = |message: u8, width: usize| {
        let mut world = World::import(Seeds::Fixed("accept"));
        let mut meter = Meter::new(3);
        world.sign(&mut meter, roles, b"", &[message], width, 16).unwrap();
        let rows = bench::rows("x", &Setting::default(), &[meter]);
        let accept = rows.iter().find(|row| row.what == "accept").unwrap().runs;
        (accept, world.parties[0].attempts_made(), world.counter)
    };
    let mut cut = 0;
    for message in 0..3 {
        let (one, four) = (counted(message, 1), counted(message, 4));
        if one.2 == 1 && four.2 == 1 {
            assert_eq!((one.0, four.0), (one.1, one.1));
            cut += (four.1 > four.0) as u32;
        }
    }
    assert!(cut > 0, "a set went on past its release");
}

/// A batch before the first set is offline, and each batch that the signature then waits for is online.
#[test]
fn a_batch_that_a_signature_waits_for_counts_as_online() {
    let roles = Roles::new(2, 0, 1).unwrap();
    let mut world = World::import(Seeds::Fixed("waits"));
    let mut waited = 0;
    for message in 0..3 {
        let (mut meter, before) = (Meter::new(3), world.counter);
        world.sign(&mut meter, roles, b"", &[message], 1, 1).unwrap();
        let dealt = |phase| meter.of(phase).sent[roles.dealer];
        assert_eq!(meter.of(Phase::Offline).begun, 1);
        let waits = world.counter - before - 1;
        assert_eq!(dealt(Phase::Online) > dealt(Phase::Offline) / 2, waits > 0);
        waited += waits;
    }
    assert!(waited > 0);
}
