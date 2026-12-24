//! A search of freed blocks for empty places of picks. Such a place has room for kappa c, which its unset bytes can
//! take from a dead frame.
#![allow(unsafe_code)]
use glaze::steer::Pick;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::mem::offset_of;
use std::sync::Mutex;

const PICK: usize = size_of::<Option<Pick>>();
static FREED: Mutex<Vec<Vec<i64>>> = Mutex::new(Vec::new());

thread_local! {
    static BUSY: Cell<bool> = const { Cell::new(false) };
}

/// An allocator that keeps a copy of each freed block whose size is that of a whole number of picks. A block that
/// grows moves. It reads bytes that may be unset, which lies outside the language's rules.
struct Keep;

unsafe impl GlobalAlloc for Keep {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        let fits = layout.size().is_multiple_of(PICK) && layout.align() == 8;
        if fits && BUSY.try_with(|busy| busy.replace(true)) == Ok(false) {
            let words = unsafe { std::slice::from_raw_parts(block as *const i64, layout.size() / 8) };
            let copy = words.to_vec();
            FREED.lock().unwrap().push(copy);
            BUSY.set(false);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static KEEP: Keep = Keep;

/// The count of freed boxes of one pick, and of freed blocks that have or can have an empty place: those of several
/// picks, and those of no pick in the room of one. It empties the record.
pub fn found() -> (usize, usize) {
    BUSY.set(true);
    let freed = std::mem::take(&mut *FREED.lock().unwrap());
    let sparse = |w: &[i64]| w.iter().all(|x| x.abs() <= 1) && w.iter().filter(|x| **x != 0).count() >= 39;
    let at = offset_of!(Pick, c) / 8;
    let holds = |b: &&Vec<i64>| b.chunks(PICK / 8).any(|p| sparse(&p[at..at + 256]));
    let empty = |b: &&Vec<i64>| unsafe { &*b.as_ptr().cast::<Option<Pick>>() }.is_none();
    let open = |b: &&Vec<i64>| if b.len() > PICK / 8 { holds(b) } else { empty(b) };
    let out = (freed.iter().filter(|b| holds(b) && !open(b)).count(), freed.iter().filter(open).count());
    drop(freed);
    BUSY.set(false);
    out
}

/// The control: a list with an empty place and a pick is found, and so is a box with no pick, while a list of boxes
/// is not. A pick has no unset byte: its fields fill it, and its first polynomial is one pointer.
pub fn control() {
    assert_eq!(size_of::<Pick>(), (2 + 1 + 3) * size_of::<usize>() + 64 + 8 * 256);
    let c = std::array::from_fn(|i| [1, 0, 0, -1, 0][i % 5]);
    let pick = || Pick { offset: (7, 9), first: None, w1: Vec::new(), c_tilde: [5; 64], c };
    found();
    drop(std::hint::black_box(vec![None, Some(pick())]));
    assert_eq!(found(), (0, 1));
    drop(std::hint::black_box(vec![Box::new(None), Box::new(Some(pick()))]));
    assert_eq!(found(), (1, 1));
    drop(std::hint::black_box(vec![None, Some(Box::new(pick()))]));
    assert_eq!(found(), (1, 0));
}
