//! The demo's stock of committed sessions: what counts after the message, and the memory that a party holds.
#![allow(unsafe_code)]
#[allow(dead_code)]
#[path = "../examples/demo.rs"]
mod demo;

use all_live::Pieces;
use harness::seed::{Seeds, fixed};
use harness::{Meter, Phase};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

thread_local! {
    static HELD: Cell<isize> = const { Cell::new(0) };
}

struct Count;

unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        HELD.set(HELD.get() + layout.size() as isize);
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        HELD.set(HELD.get() - layout.size() as isize);
        unsafe { System.dealloc(p, layout) }
    }
}

#[global_allocator]
static COUNT: Count = Count;

#[test]
fn a_commit_for_which_a_message_waits_counts_as_online() {
    let seeds = Seeds::Fixed("stock");
    let (g, parties) = demo::keygen(&mut Meter::new(5), Pieces::Stock, 3, 5, seeds).unwrap();
    let run = |size: usize, messages: u64| {
        let mut meter = Meter::new(5);
        let fresh = |i, k| seeds.get("fresh", i, k);
        let waits = demo::stocked(&mut meter, &g, &parties, (size, messages), fresh).unwrap();
        let (offline, online) = (meter.of(Phase::Offline), meter.of(Phase::Online));
        (waits, offline.rounds, online.rounds, offline.sent[0], online.sent[0], online.begun)
    };
    let commit = 64 + 64 + 13 * 1920;
    // With one session in stock each repeat waits, and its round and its bytes come after the message.
    let (waits, ahead, rounds, before, after, begun) = run(1, 12);
    assert!(waits > 2 && ahead == 12 && before == 12 * commit && begun == 12 + 2 * waits);
    // A stock of two is filled again to two before each message, and spares all waits but one.
    let (few, ahead, later, ..) = run(2, 12);
    assert_eq!((few, ahead, later), (1, 19, 54));
    // A stock that holds the same sessions from the start meets no wait, and is used up.
    let sessions = 12 + waits;
    assert_eq!(
        run(sessions as usize, 1),
        (0, sessions, rounds - waits, sessions * commit, after - waits * commit, sessions)
    );
}

#[test]
fn the_row_on_the_stock_counts_what_a_state_holds() {
    for (kind, t, n) in [(Pieces::Stock, 3, 5), (Pieces::Narrow, 7, 10)] {
        let (g, parties) = demo::keygen(&mut Meter::new(n), kind, t, n, Seeds::Fixed("held")).unwrap();
        let before = HELD.get();
        let state = parties[0].commit(&[0; 32], &fixed("fresh", 0)).unwrap().0;
        let held = (HELD.get() - before) as usize + size_of_val(&state);
        let counted = demo::held(g.row());
        assert!(counted <= held && 100 * held <= 101 * counted, "{counted} against {held}");
    }
}
