//! An allocator that moves each block that grows and searches each block that is freed for marks, 32 bytes of a secret
//! each, and for words that look drawn at random. A test file that takes it holds one test, since the marks are shared.
#![allow(dead_code)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicUsize, Ordering::SeqCst};

const MARK: usize = 32;
const MOST: usize = 4096;
static ON: AtomicBool = AtomicBool::new(false);
pub static FREED: AtomicUsize = AtomicUsize::new(0);
static MARKS: [[AtomicU8; MARK]; MOST] = [const { [const { AtomicU8::new(0) }; MARK] }; MOST];
/// The last mark with these two first bytes, and for each mark the one before it, counted from 1.
static STARTS: [AtomicUsize; 1 << 16] = [const { AtomicUsize::new(0) }; 1 << 16];
static BEFORE: [AtomicUsize; MOST] = [const { AtomicUsize::new(0) }; MOST];
static DRAWN: AtomicUsize = AtomicUsize::new(0);
static FOUND: [AtomicUsize; MOST] = [const { AtomicUsize::new(0) }; MOST];

/// Counts each mark that a block holds.
fn search(block: &[u8]) {
    for at in 0..(block.len() + 1).saturating_sub(MARK) {
        let mut next = STARTS[block[at] as usize | (block[at + 1] as usize) << 8].load(SeqCst);
        while next > 0 {
            if (0..MARK).all(|i| MARKS[next - 1][i].load(SeqCst) == block[at + i]) {
                FOUND[next - 1].fetch_add(1, SeqCst);
            }
            next = BEFORE[next - 1].load(SeqCst);
        }
    }
    // The two top bytes of a pointer, a count or a word of ones are equal, and are 0 or 255.
    let drawn = |w: &[u8]| w.len() == 8 && w[6..] != [0, 0] && w[6..] != [255, 255];
    if block.chunks(32).any(|four| four.len() == 32 && four.chunks(8).all(drawn)) {
        DRAWN.fetch_add(1, SeqCst);
    }
}

/// Blocks start as zeros and are cleared once searched, so that a mark is found only in the block that held it. The
/// trait's own realloc takes a new block and frees the old one.
struct Search;

#[allow(unsafe_code)]
// SAFETY: a block is live when read. Rust's rules leave its padding uninitialised, and it is read regardless.
unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        unsafe {
            if ON.load(SeqCst) {
                FREED.fetch_add(1, SeqCst);
                search(std::slice::from_raw_parts(block, layout.size()));
            }
            std::ptr::write_bytes(block, 0, layout.size());
            System.dealloc(block, layout)
        }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

/// The marks of one search, by name.
pub struct Marks(Vec<String>);

impl Marks {
    pub fn new() -> Marks {
        for start in STARTS.iter() {
            start.store(0, SeqCst);
        }
        Marks(Vec::new())
    }

    pub fn bytes(&mut self, name: String, secret: &[u8]) {
        let k = self.0.len();
        for i in 0..MARK {
            MARKS[k][i].store(secret[i], SeqCst);
        }
        BEFORE[k].store(STARTS[secret[0] as usize | (secret[1] as usize) << 8].swap(k + 1, SeqCst), SeqCst);
        FOUND[k].store(0, SeqCst);
        self.0.push(name);
    }

    pub fn u32s(&mut self, name: String, secret: &[u32]) {
        self.bytes(name, &secret[..8].iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>());
    }

    pub fn u64s(&mut self, name: String, secret: &[u64]) {
        self.bytes(name, &secret[..4].iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>());
    }

    /// Runs a step, and gives its value and the names of the marks in the blocks that it freed.
    pub fn during<T>(&self, step: impl FnOnce() -> T) -> (T, Vec<&str>) {
        ON.store(true, SeqCst);
        let value = step();
        ON.store(false, SeqCst);
        let found = (0..self.0.len()).filter(|&k| FOUND[k].swap(0, SeqCst) > 0);
        (value, found.map(|k| self.0[k].as_str()).collect())
    }

    /// Runs a step, and gives the number of blocks that it freed with four words in a row that look drawn at random.
    pub fn drawn(&self, step: impl FnOnce()) -> usize {
        DRAWN.store(0, SeqCst);
        self.during(step);
        DRAWN.load(SeqCst)
    }
}
