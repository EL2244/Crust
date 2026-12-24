//! A search of the blocks that a drop frees for lists of a given size that are not wiped.
#![allow(unsafe_code)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

thread_local! {
    /// The size that is sought, and the counts of freed blocks of this size that are zero and that are not.
    static SOUGHT: Cell<(usize, usize, usize)> = const { Cell::new((0, 0, 0)) };
}

/// An allocator that reads each freed block of the size that is sought. It reads bytes that may be unset, which lies
/// outside the language's rules.
struct Count;

unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if let Ok((size, zero, other)) = SOUGHT.try_with(Cell::get)
            && size == layout.size()
            && layout.align() == align_of::<usize>()
        {
            let wiped = unsafe { std::slice::from_raw_parts(block, size) }.iter().all(|x| *x == 0);
            SOUGHT.set((size, zero + wiped as usize, other + !wiped as usize));
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static COUNT: Count = Count;

/// The counts of wiped and of other blocks of some words that the drop of a value frees.
pub fn freed<T>(value: T, words: usize) -> (usize, usize) {
    SOUGHT.set((words * size_of::<usize>(), 0, 0));
    drop(std::hint::black_box(value));
    let (_, zero, other) = SOUGHT.replace((0, 0, 0));
    (zero, other)
}

/// The control: a list that is not wiped is told from one that is.
pub fn control() {
    assert_eq!(freed((vec![0usize; 9], vec![1usize; 9], vec![1usize; 8]), 9), (1, 1));
}
