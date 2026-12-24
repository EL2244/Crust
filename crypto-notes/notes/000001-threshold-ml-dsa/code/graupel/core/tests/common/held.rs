//! The bytes that a value holds in memory, counted as it is dropped. A program names Counting as its global allocator.
#![allow(unsafe_code, dead_code)]
use graupel_fhe::ATTEMPTS;
use graupel_fhe::opening::{DEGREE, LIMBS};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;

/// The words of the ciphertexts that the attempts of one block keep, in bytes: 16 strands for each attempt, 16 for the
/// cells of the masks and one more ciphertext, each in two halves.
pub const BLOCK: usize = (16 * ATTEMPTS + 17) * 2 * LIMBS * DEGREE * 4;

thread_local! {
    static FREED: Cell<Option<isize>> = const { Cell::new(None) };
}

fn count(freed: usize, taken: usize) {
    if let Ok(Some(so_far)) = FREED.try_with(Cell::get) {
        FREED.set(Some(so_far + freed as isize - taken as isize));
    }
}

/// The allocator of the system. It counts on a thread while [held] runs there.
pub struct Counting;

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count(0, layout.size());
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        count(0, layout.size());
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn realloc(&self, block: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        count(layout.size(), size);
        unsafe { System.realloc(block, layout, size) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        count(layout.size(), 0);
        unsafe { System.dealloc(block, layout) }
    }
}

fn freed<T>(value: T) -> isize {
    FREED.set(Some(0));
    drop(black_box(value));
    FREED.take().expect("the count was on")
}

/// The bytes of the value and of the heap that its drop frees. What it shares with a living value does not count.
pub fn held<T>(value: T) -> usize {
    assert_eq!(freed(Box::new(0u64)), 8, "Counting is the global allocator");
    size_of::<T>() + freed(value) as usize
}

/// The same for the last of these values, once the others are gone, so that what they share counts once.
pub fn held_by_last<T>(mut values: Vec<T>) -> usize {
    let last = values.pop().expect("a value");
    drop(values);
    held(last)
}
