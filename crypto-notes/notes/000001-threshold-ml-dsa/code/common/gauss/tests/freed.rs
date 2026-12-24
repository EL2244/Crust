//! What the freed working memory holds after a draw that fails.
#![allow(unsafe_code)]
use gauss::{Shape, alias_table};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// The size of the working memory of a draw.
const WORK: usize = 8 * (7616 + 4 * (256 + 1024 + 104) + 8);
static SEEN: AtomicU64 = AtomicU64::new(0);
static LEFT: AtomicU64 = AtomicU64::new(0);

struct Look;

unsafe impl GlobalAlloc for Look {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, old: *mut u8, layout: Layout) {
        if (layout.size(), layout.align()) == (WORK, 64) {
            let words = unsafe { std::slice::from_raw_parts(old.cast::<u64>(), WORK / 8) };
            LEFT.fetch_or(words.iter().fold(0, |all, word| all | word), Relaxed);
            SEEN.fetch_add(1, Relaxed);
        }
        unsafe { System.dealloc(old, layout) }
    }
}

#[global_allocator]
static LOOK: Look = Look;

#[test]
fn a_failed_draw_leaves_nothing_on_the_heap() {
    let (shape, entry) = (Shape::new((400, 1), (100, 1), 5, 6), alias_table(400, 1)[0]);
    let mut blocks = vec![[0xffu8; 136]; shape.blocks()];
    // Lanes 0 to 3 of string 37 have index 0 and tie with its threshold on the high 36 bits.
    let mut set = |p: usize, v: bool| {
        let byte = &mut blocks[5 * 37 + p / 1088][p % 1088 / 8];
        *byte = (*byte & !(1 << (p % 8))) | (u8::from(v) << (p % 8));
    };
    for g in 0..4 {
        (0..8).for_each(|t| set(44 * t + g, false));
        (0..36).for_each(|t| set(44 * (9 + t) + g, entry >> (60 + t) & 1 == 1));
    }
    let (mut one, mut two) = (vec![[0; 256]; 5], vec![[0; 256]; 6]);
    assert!(!shape.sample(&blocks, &mut one, &mut two));
    assert_eq!((SEEN.load(Relaxed), LEFT.load(Relaxed)), (1, 0));
}
