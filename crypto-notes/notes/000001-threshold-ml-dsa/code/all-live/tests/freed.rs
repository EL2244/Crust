//! No freed block keeps a copy of a party's accept bits, since its reply may never leave.
#![allow(unsafe_code)]
use all_live::{Pieces, Row, Session, Signer};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

thread_local! {
    /// Up to 16 bytes that this thread seeks, their number, and the count of its freed blocks that they filled.
    static MARK: Cell<([u8; 16], usize, usize)> = const { Cell::new(([0; 16], 0, 0)) };
}

struct Counts;
// SAFETY: calls pass their layout to System, and a block is read only before it is freed.
unsafe impl GlobalAlloc for Counts {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        let (mark, len, count) = MARK.get();
        if len > 0 && unsafe { std::slice::from_raw_parts(at, layout.size()) } == &mark[..len] {
            MARK.set((mark, len, count + 1));
        }
        unsafe { System.dealloc(at, layout) }
    }
}
#[global_allocator]
static COUNTS: Counts = Counts;

/// The blocks of these bytes that a call frees. What the call gives is freed after the count.
fn holding<T>(bytes: &[u8], call: impl FnOnce() -> T) -> usize {
    let mut mark = [0; 16];
    mark[..bytes.len()].copy_from_slice(bytes);
    assert!(mark != [0; 16]);
    MARK.set((mark, bytes.len(), 0));
    let kept = call();
    let count = MARK.replace(([0; 16], 0, 0)).2;
    drop(kept);
    count
}

#[test]
fn flag_and_its_state_free_no_accept_bit() {
    let row = Row::find(Pieces::Stock, 3, 5).unwrap();
    let keys: Vec<Vec<u8>> = (0..5).map(|i| all_live::enrol(&[i; 64])).collect();
    let (record, parcels) = all_live::deal(&row, &keys, &[9; 64]).unwrap();
    let load = |i: u8| Signer::load(&[i; 64], u16::from(i) + 1, &record, &parcels[usize::from(i)]).unwrap();
    let parties: Vec<Signer> = (0..5).map(load).collect();
    let g = parties[0].group();
    let commit = |j: usize| parties[j].commit(&[1; 32], &[2; 48]).unwrap();
    let mut s = Session::committed(g, &[1; 32], &(0..5).map(|j| commit(j).1).collect::<Vec<_>>()).unwrap();
    let to_reveal = s.reveal(g, b"", b"m").unwrap();
    let reveal = |j: usize| parties[j].reveal(commit(j).0, &to_reveal, b"", b"m").unwrap();
    let to_flag = s.revealed(g, &(0..5).map(|j| reveal(j).1).collect::<Vec<_>>()).unwrap();
    // The call drops the state that it makes.
    let flag = || parties[0].flag(reveal(0).0, &to_flag).unwrap().1;
    let packed = flag().split_off(64);
    let spread: Vec<u8> = (0..row.attempts()).map(|k| packed[k / 8] >> (k % 8) & 1).collect();
    for bits in [packed, spread] {
        assert_eq!(holding(&bits, flag), 0);
        assert_eq!(holding(&bits, || drop(bits.clone())), 1, "the control");
    }
}
