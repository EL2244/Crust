//! The heap of each party, as a thief reads it. Blocks that a call takes under "within" belong to its party. They start
//! as zeros, a block that grows always moves, and a freed block keeps its bytes until "release". Stacks and registers
//! are not read.
#![allow(unsafe_code, dead_code)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};
use std::sync::atomic::{AtomicU8, Ordering::SeqCst};

const FREE: u8 = 0;
const OWNED: u8 = 1;
const LEFT: u8 = 2;

thread_local! {
    static OWNER: Cell<u16> = const { Cell::new(0) };
    static BLOCKS: RefCell<Vec<(u16, usize, Layout)>> = const { RefCell::new(Vec::new()) };
}

/// Each block has a mark in front of it.
fn wide(layout: Layout) -> (Layout, usize) {
    let room = layout.align().max(16);
    (Layout::from_size_align(layout.size() + room, room).unwrap(), room)
}

/// SAFETY: the block came from alloc below, and is not yet given back.
unsafe fn mark<'a>(block: usize) -> &'a AtomicU8 {
    unsafe { &*((block - 1) as *const AtomicU8) }
}

struct Heap;

// SAFETY: each block lies inside a block of the system's allocator, which goes back once, with its own layout.
unsafe impl GlobalAlloc for Heap {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let (whole, room) = wide(layout);
        let start = unsafe { System.alloc_zeroed(whole) };
        if start.is_null() {
            return start;
        }
        let (owner, block) = (OWNER.try_with(|o| o.replace(0)).unwrap_or(0), unsafe { start.add(room) });
        if owner != 0 {
            unsafe { mark(block as usize) }.store(OWNED, SeqCst);
            BLOCKS.with_borrow_mut(|list| list.push((owner, block as usize, layout)));
            OWNER.set(owner);
        }
        block
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        let (whole, room) = wide(layout);
        if unsafe { mark(block as usize) }.compare_exchange(OWNED, LEFT, SeqCst, SeqCst).is_err() {
            unsafe { System.dealloc(block.sub(room), whole) }
        }
    }
}

#[global_allocator]
static HEAP: Heap = Heap;

/// Runs a call of party i, from 1, on this thread.
pub fn within<T>(i: u16, call: impl FnOnce() -> T) -> T {
    let before = OWNER.replace(i);
    let value = call();
    OWNER.set(before);
    value
}

/// A copy of all blocks of party i, in use or freed.
pub fn read(i: u16) -> Vec<Vec<u8>> {
    let list = BLOCKS.with_borrow(|list| list.clone());
    // SAFETY: a listed block stays allocated until release, and no call of a party is running.
    let copy = |(_, at, layout): (u16, usize, Layout)| unsafe {
        std::slice::from_raw_parts(at as *const u8, layout.size()).to_vec()
    };
    list.into_iter().filter(|block| block.0 == i).map(copy).collect()
}

/// The strings of 32 bytes in blocks that may be keys or lists of up to 128 keys, each once, without the zero string.
pub fn keys(heap: &[Vec<u8>]) -> Vec<[u8; 32]> {
    let lists = heap.iter().filter(|block| block.len() % 32 == 0 && block.len() <= 4096);
    let mut out: Vec<[u8; 32]> =
        lists.flat_map(|b| b.as_chunks().0.to_vec()).filter(|k| *k != [0; 32]).collect();
    out.sort();
    out.dedup();
    out
}

/// Ends a play: freed blocks go back, and the others belong to nobody.
pub fn release() {
    for (_, at, layout) in BLOCKS.take() {
        // SAFETY: a block marked LEFT was freed by its owner and kept here alone.
        if unsafe { mark(at) }.swap(FREE, SeqCst) == LEFT {
            let (whole, room) = wide(layout);
            unsafe { System.dealloc((at - room) as *mut u8, whole) }
        }
    }
}
