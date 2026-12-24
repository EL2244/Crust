//! The engine's start frees the planes of the masks wiped.
#![allow(unsafe_code)]
#[allow(dead_code)]
mod engine_support;

use pingo::engine::{Engine, Layout};
use pingo::params::row;
use std::alloc::{GlobalAlloc, Layout as Block, System};
use std::cell::Cell;

thread_local! {
    static SIZE: Cell<usize> = const { Cell::new(0) };
    static FREED: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
}

struct Count;

// SAFETY: each call goes to the system's allocator with the same arguments. A block is read only while it is still
// owned, and blocks start as zeros.
unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, block: Block) -> *mut u8 {
        unsafe { System.alloc_zeroed(block) }
    }

    unsafe fn dealloc(&self, at: *mut u8, block: Block) {
        if block.align() == 8 && SIZE.try_with(Cell::get) == Ok(block.size()) {
            let set = unsafe { std::slice::from_raw_parts(at, block.size()) }.iter().any(|&x| x != 0);
            let _ = FREED.try_with(|x| x.set((x.get().0 + 1, x.get().1 + usize::from(set))));
        }
        unsafe { System.dealloc(at, block) }
    }
}

#[global_allocator]
static COUNT: Count = Count;

/// The blocks of this many words that a call frees, and those among them with a byte that is not zero.
fn freed(words: usize, call: impl FnOnce()) -> (usize, usize) {
    FREED.set((0, 0));
    SIZE.set(8 * words);
    call();
    SIZE.set(0);
    FREED.get()
}

/// Eight planes hold two bytes for each block, attempt and active signer.
#[test]
fn a_start_frees_the_planes_of_the_masks_wiped() {
    let (row, layout) = (row(5, 7, 3).unwrap(), Layout { blocks: 7, attempts: 12 });
    let words = 8 * 7 * 12 * row.active / 4;
    for held in engine_support::group(&row, 1) {
        let mut started = None;
        let start = || started = Engine::start_on(&held.parts(), &[5; 64], layout).ok();
        assert_eq!(freed(words, start), (1, 0), "place {}", held.place);
        assert!(started.is_some());
    }
    assert_eq!(freed(words, || drop(std::hint::black_box(vec![1u64; words]))), (1, 1), "the control");
}
