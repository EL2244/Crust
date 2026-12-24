//! The count behind the row store-pool, held against the heap that a take leaves at a signer.
#![allow(unsafe_code)]
mod common;
#[path = "support/run.rs"]
mod run;

use common::{Shape, deal, prepare, request, senders, shown_of};
use gyre_helped::hand_off::{collect, shown};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

thread_local! {
    static HELD: Cell<isize> = const { Cell::new(0) };
}

/// An allocator that counts the bytes that each thread has taken, less those that it has freed.
struct Count;

// SAFETY: calls pass their arguments to System.
unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let _ = HELD.try_with(|held| held.set(held.get() + layout.size() as isize));
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        let _ = HELD.try_with(|held| held.set(held.get() - layout.size() as isize));
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static COUNT: Count = Count;

#[test]
fn the_count_of_a_pool_is_what_a_take_leaves() {
    let dealt = deal(Shape::a(3, 7, 2), "pool");
    let (public, mut batch, mut signers) = (&dealt.public, prepare(&dealt, "pool", 3), dealt.signers());
    // Two of six lanes are void.
    batch.groups.iter_mut().for_each(|groups| groups[1].void = vec![true; 2]);
    batch.shown[1] = shown(&batch.groups[0][1]);
    let (groups, all) = ([0, 1, 2], [0, 1, 2, 3, 4, 5, 6]);
    let bytes = request(&dealt, &mut signers, &groups, &[0, 1, 2], &all, "pool", 0).encode();
    let sent: Vec<_> =
        senders(&dealt, &mut batch).iter_mut().map(|a| a.hand_off(public, &bytes).unwrap()).collect();
    let handed = collect(public, &batch.rid, &shown_of(&batch, &groups), &bytes, &sent).unwrap();
    let before = HELD.get();
    assert_eq!(signers[0].take(public, &handed.takes[0]), Ok(4));
    // The list of four attempts has no spare room. Each adds 128 bytes for the heads of five lists and its stage, and
    // the list of nonces gives up its room for three.
    assert_eq!((HELD.get() - before) as usize, run::pool(&handed) + 4 * 128 - 3 * 64);
}
