//! The bytes that the bench counts for a group and for a state after Commit are those that lie in memory.
#[allow(dead_code)]
#[path = "../examples/bound.rs"]
mod bound;

use bound::demo;
use harness::Meter;
use harness::seed::Seeds;
use rime_wider::{Group, Row, Session, deal, describe, enrol};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

thread_local! {
    static LIVE: Cell<isize> = const { Cell::new(0) };
}

/// Counts the bytes that this thread holds on the heap.
struct Counts;
#[allow(unsafe_code)]
// SAFETY: calls pass their layout to System.
unsafe impl GlobalAlloc for Counts {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let _ = LIVE.try_with(|x| x.set(x.get() + layout.size() as isize));
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        let _ = LIVE.try_with(|x| x.set(x.get() - layout.size() as isize));
        unsafe { System.dealloc(block, layout) }
    }
}
#[global_allocator]
static COUNTS: Counts = Counts;

/// The bytes of a value: its own, and those that go with it.
fn held<T>(value: T) -> usize {
    let before = LIVE.get();
    drop(value);
    size_of::<T>() + (before - LIVE.get()) as usize
}

#[test]
fn a_group_takes_the_counted_bytes() {
    // Lists that grow by doubling have room to spare: the holder sets, and two rows of each table of steering.
    let rows = [
        (Row::find(7, 10, 0), 256 - 210),
        (Row::find(9, 13, 0), 2048 - 1287),
        (Row::find_form(2, 3, 10, 0, false), 64 - 45),
        (Row::find_form(2, 3, 25, 0, false), 512 - 300),
    ];
    for (row, spare) in rows {
        let row = row.unwrap();
        let keys: Vec<Vec<u8>> = (0..row.parties()).map(|i| enrol(&[i as u8; 64])).collect();
        let record = deal(&row, &keys, &[1; 64]).unwrap().0;
        assert_eq!(held(Group::read(&record).unwrap()), demo::tables(&row) + 8 * spare + 2 * 4864);
    }
    // On the family a record of zeros serves, behind the name and the digest of the row.
    let row = Row::find(17, 25, 30_000).unwrap();
    let keys: Vec<Vec<u8>> = (0..25).map(|i| enrol(&[i; 64])).collect();
    let mut record = describe(&row, &keys).unwrap()[..69].to_vec();
    record.resize(69 + 1952 + 2496 + 3520 + 64 + 64 + 64 * 25, 0);
    assert_eq!(held(Group::read(&record).unwrap()), demo::tables(&row) + 2 * 4864);
}

#[test]
fn a_state_after_commit_takes_the_counted_bytes() {
    // The count leaves out the heads of lists and boxes, under 40 bytes for each attempt and 100 in all.
    let near = |held: usize, counted: usize, k: usize| counted <= held && held < counted + 40 * k + 100;
    let row = Row::find(7, 10, 0).unwrap();
    let (g, parties) = demo::keygen_dealt(&mut Meter::new(10), &row, Seeds::Fixed("held"), 0).unwrap();
    let state = parties[0].on_commit(&Session::ask(&g, &[1; 16]), &[2; 48]).unwrap().0;
    assert!(near(held(state), demo::waiting(&row), row.attempts()));
    let s = demo::signer_set(&row, 0);
    let (g, parties) =
        bound::keygen_dealt(&mut Meter::new(10), &row, Seeds::Fixed("held"), 0, Some(s)).unwrap();
    let ask = rime_wider::bound::Session::ask(&g, &[1; 16]);
    let (mut offers, values): (Vec<_>, Vec<_>) =
        parties[..7].iter().map(|p| p.on_offer(&ask, &[3; 48]).unwrap()).unzip();
    assert!(near(held(offers.pop().unwrap()), 64 + 2 + 64 + 48 + 16, 0));
    let request = rime_wider::bound::Session::offered(&g, s, &[1; 16], &values).unwrap().1;
    let state = demo::ran(parties[0].on_commit(offers.remove(0), &request, &[4; 48])).unwrap().0;
    assert!(near(held(state), bound::waiting(&row), row.attempts()));
}
