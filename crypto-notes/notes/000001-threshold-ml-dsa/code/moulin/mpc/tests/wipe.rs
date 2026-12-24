//! A party frees no block of the heap with a run of 8 painted bytes of the stack. Each call runs on a painted stack,
//! and an allocator seeks the paint in the blocks that go. The paint lasts only through the first steps of a call.
mod common;
mod paint;

use std::hint::black_box;

use common::{Product, crs, open, party};
use harness::seed::Seeds;
use moulin_core::field::Fp;
use moulin_core::secret::Secret;
use moulin_mpc::channel::{Channel, Wiped};
use moulin_mpc::engine::{Engine, Lattice, Plain};
use moulin_mpc::layout::Layout;
use moulin_mpc::program::{Factor, Input, Opened, Program, Wires};
use moulin_mpc::session::{Party, Step};
use moulin_mpc::task::{Kind, Task};
use paint::{MOST, painted};

/// Two parties on a task with an empty field and with no CRS seed. They stop after this many replies. It gives the
/// longest run in a step or in the drop of a party.
fn stopped<E: Engine>(replies: usize) -> usize {
    let (crs, (mut coordinator, task), mut most) = (crs(2), open::<E>(2), 0);
    let mut parties: Vec<(Party<Product<E>>, Vec<u8>)> = Vec::with_capacity(2);
    for i in 0..2 {
        let (started, longest) = painted(|| party::<E>(i, 2, &task, Seeds::Fixed("wipe")).unwrap());
        most = most.max(longest);
        parties.push(started);
    }
    for _ in 0..replies {
        (0..2).for_each(|i| coordinator.take(i, &parties[i].1).unwrap());
        let turn = coordinator.close(&crs).unwrap();
        for i in 0..2 {
            let reply = turn.replies.to(i);
            let (step, longest) = painted(|| parties[i].0.round(&crs, &reply).unwrap());
            most = most.max(longest);
            if let Step::Send(message) = step {
                parties[i].1 = message;
            }
        }
    }
    most.max(painted(|| drop(parties)).1)
}

#[test]
fn the_search_sees_an_empty_field_in_a_plain_box() {
    fn freed<const BYTES: usize>() {
        let mut empty: Option<[u8; BYTES]> = None;
        black_box(&mut empty);
        drop(black_box(Box::new(empty)));
    }
    assert!(painted(freed::<256>).1 >= 128);
    assert!(painted(freed::<70_000>).1 >= 128);
}

#[test]
fn an_empty_place_for_a_wiped_box_is_one_word() {
    assert_eq!(size_of::<Option<Wiped<[u8; 256]>>>(), size_of::<usize>());
}

/// Padding stays, and no whole word is left unset.
#[test]
fn a_kept_channel_with_a_crs_seed_holds_no_old_word() {
    let (design, kind, committee, signers) = ([1; 8], Kind::Batch, [2; 64], vec![1, 2]);
    let task = Task { design, kind, attempts: 4, committee, signers, name: Some([3; 64]), resharing: None };
    let channel = Channel::party(task, 0, 0, Secret::new(vec![4; 64]), Some([5; 64]));
    assert!(painted(|| drop(black_box(Box::new(channel.kept())))).1 <= MOST);
    assert!(painted(|| drop(black_box(Box::new(channel.branch(&[1], b"message"))))).1 <= MOST);
}

/// Each form of a factor sets all its bytes.
#[test]
fn a_list_of_inputs_holds_no_old_byte() {
    let stored = Program::public(&Layout::new(1, &[], &[], 3, 0)).store(&[Fp::ONE]);
    let (x, at) = (black_box(Fp::ONE), black_box(Opened { first: 1, step: 1 }));
    let freed = |factor: &dyn Fn() -> Factor| {
        painted(|| drop(black_box(vec![Input { wires: Wires::NONE, factor: black_box(factor()) }]))).1
    };
    assert_eq!(freed(&|| Factor::number(x)), 0);
    assert_eq!(freed(&|| Factor::opened(x, at)), 0);
    assert_eq!(freed(&|| Factor::stored(x, stored)), 0);
    assert_eq!(freed(&|| Factor::opened_and_stored(at, stored)), 0);
}

#[test]
fn a_party_that_stops_at_any_round_frees_no_old_bytes() {
    let found = Vec::from_iter((0..=10).map(stopped::<Plain>));
    assert!(found.iter().all(|&longest| longest <= MOST), "{found:?}");
}

#[test]
fn nor_does_one_on_the_lattice_engine() {
    let found = [1, 10].map(stopped::<Lattice>);
    assert!(found.iter().all(|&longest| longest <= MOST), "{found:?}");
}
