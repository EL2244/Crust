//! A search for secrets in heap blocks that are still in use. A test names Live as its global allocator.
#![allow(unsafe_code, dead_code)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::Mutex;

/// The most values of one search.
const MOST: usize = 16;

struct Noted {
    /// The address and size of each noted block that is still in use.
    count: usize,
    blocks: [(usize, usize); 1 << 14],
    /// The first bytes of each value sought, and the count of noted blocks that held it when they were freed.
    values: usize,
    sought: [[u8; 16]; MOST],
    freed: [u32; MOST],
}

static NOTED: Mutex<Noted> = Mutex::new(Noted {
    count: 0,
    blocks: [(0, 0); 1 << 14],
    values: 0,
    sought: [[0; 16]; MOST],
    freed: [0; MOST],
});
/// One search runs at a time.
static TURN: Mutex<()> = Mutex::new(());

thread_local! {
    static NOTING: Cell<bool> = const { Cell::new(false) };
}

/// Ends the noting, also when the work panics.
struct Noting;

impl Drop for Noting {
    fn drop(&mut self) {
        NOTING.set(false);
    }
}

/// Whether a block that is in use holds the value.
unsafe fn holds(address: usize, size: usize, value: &[u8; 16]) -> bool {
    let start = std::ptr::with_exposed_provenance::<u8>(address);
    unsafe { std::slice::from_raw_parts(start, size) }.windows(16).any(|w| w == value)
}

/// An allocator that notes the blocks that a thread takes during a search. A block that grows always moves.
pub struct Live;

unsafe impl GlobalAlloc for Live {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let block = unsafe { System.alloc_zeroed(layout) };
        if NOTING.try_with(Cell::get) == Ok(true) && !std::thread::panicking() && !block.is_null() {
            let mut noted = NOTED.lock().unwrap();
            let at = noted.count;
            if at == noted.blocks.len() {
                std::process::abort();
            }
            noted.blocks[at] = (block.expose_provenance(), layout.size());
            noted.count = at + 1;
        }
        block
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        let mut noted = NOTED.lock().unwrap();
        let count = noted.count;
        if let Some(at) = noted.blocks[..count].iter().rposition(|b| b.0 == block.addr()) {
            noted.blocks[at] = noted.blocks[count - 1];
            noted.count = count - 1;
            for k in 0..noted.values {
                noted.freed[k] += unsafe { holds(block.addr(), layout.size(), &noted.sought[k]) } as u32;
            }
        }
        drop(noted);
        unsafe { System.dealloc(block, layout) }
    }
}

/// Among the blocks that this thread takes during the work, counts those that hold the first 16 bytes of each value:
/// the blocks that are still in use beside the result, and, if freed is set, the blocks that were freed.
fn search<T, const N: usize>(values: [&[u8]; N], freed: bool, work: impl FnOnce() -> T) -> ([u32; N], T) {
    let _turn = TURN.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    let sought: [[u8; 16]; N] = values.map(|value| value[..16].try_into().unwrap());
    let mut noted = NOTED.lock().unwrap();
    (noted.count, noted.values, noted.freed) = (0, if freed { N } else { 0 }, [0; MOST]);
    noted.sought[..N].copy_from_slice(&sought);
    drop(noted);
    let noting = Noting;
    NOTING.set(true);
    let result = work();
    drop(noting);
    let mut noted = NOTED.lock().unwrap();
    let mut found: [u32; N] = std::array::from_fn(|k| noted.freed[k]);
    for &(address, size) in &noted.blocks[..noted.count] {
        for k in 0..N {
            found[k] += unsafe { holds(address, size, &sought[k]) } as u32;
        }
    }
    noted.count = 0;
    (found, result)
}

/// For each value, the count of blocks that this thread took during the work, that are still in use beside the result
/// of the work, and that hold the first 16 bytes of the value.
pub fn in_live_heap<T, const N: usize>(values: [&[u8]; N], work: impl FnOnce() -> T) -> ([u32; N], T) {
    search(values, false, work)
}

/// The same count, with the blocks that held the value when they were freed.
pub fn in_live_or_freed_heap<T, const N: usize>(
    values: [&[u8]; N],
    work: impl FnOnce() -> T,
) -> ([u32; N], T) {
    search(values, true, work)
}
