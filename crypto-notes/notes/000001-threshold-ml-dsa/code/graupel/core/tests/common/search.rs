//! A search for copies of secrets in freed heap and in dead stack. A test names Search as its global allocator.
#![allow(unsafe_code, dead_code)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

/// The first 16 bytes of each value sought, under a mask, so that the list itself is no copy.
pub type Sought = [[u8; 16]; 5];
const MASK: u8 = 0x5a;

thread_local! {
    static SOUGHT: Cell<Option<Sought>> = const { Cell::new(None) };
    static FOUND: Cell<u32> = const { Cell::new(0) };
    static SMALL: Cell<Option<[i64; RUN]>> = const { Cell::new(None) };
}

/// The length of a run of small integers that names a vector.
const RUN: usize = 24;

fn holds_run(bytes: &[u8], run: &[i64; RUN]) -> bool {
    let word = |at: usize| i64::from_le_bytes(bytes[8 * at..8 * at + 8].try_into().unwrap());
    (0..(bytes.len() / 8).saturating_sub(RUN - 1)).any(|at| (0..RUN).all(|i| word(at + i) == run[i]))
}

/// The count of blocks that this thread frees during the work with the first values of a vector of small integers.
pub fn small_in_freed_heap(values: &[i64], work: impl FnOnce()) -> u32 {
    FOUND.set(0);
    SMALL.set(Some(values[..RUN].try_into().unwrap()));
    work();
    SMALL.set(None);
    FOUND.get()
}

/// The list for up to five values.
pub fn sought(values: &[&[u8]]) -> Sought {
    std::array::from_fn(|k| std::array::from_fn(|i| values[k % values.len()][i] ^ MASK))
}

fn holds(bytes: &[u8], sought: &Sought) -> bool {
    bytes.windows(16).any(|w| sought.iter().any(|s| (0..16).all(|i| w[i] ^ MASK == s[i])))
}

/// An allocator that searches each block before it frees it. A block that grows always moves.
pub struct Search;

unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if let Ok(Some(sought)) = SOUGHT.try_with(Cell::get) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            FOUND.set(FOUND.get() + holds(bytes, &sought) as u32);
        }
        if let Ok(Some(run)) = SMALL.try_with(Cell::get) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            FOUND.set(FOUND.get() + holds_run(bytes, &run) as u32);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

/// The count of blocks that this thread frees during the work with a sought value in them.
pub fn in_freed_heap(sought: Sought, work: impl FnOnce()) -> u32 {
    FOUND.set(0);
    SOUGHT.set(Some(sought));
    work();
    SOUGHT.set(None);
    FOUND.get()
}

/// Keeps each state in a box of its own, as a host does between rounds.
pub fn boxed<S>(states: Vec<S>) -> Vec<Box<S>> {
    states.into_iter().map(Box::new).collect()
}

/// The bytes of this thread's stack below the caller's frame, read through the file of the process's memory.
#[cfg(target_os = "linux")]
#[inline(never)]
fn dead_stack() -> Vec<u8> {
    use std::os::unix::fs::FileExt;
    let mut bytes = vec![0; 4 << 20];
    let here = std::ptr::from_ref(&bytes) as u64;
    let memory = std::fs::File::open("/proc/self/mem").unwrap();
    memory.read_exact_at(&mut bytes, here - (4 << 20)).unwrap();
    bytes
}

/// Whether a sought value lies in dead stack after the work, which runs on a new thread.
#[cfg(target_os = "linux")]
pub fn in_dead_stack(sought: Sought, work: impl FnOnce() + Send) -> bool {
    let search = || {
        work();
        holds(&dead_stack(), &sought)
    };
    let thread = std::thread::Builder::new().stack_size(16 << 20);
    std::thread::scope(|scope| thread.spawn_scoped(scope, search).unwrap().join().unwrap())
}

/// Whether a sought value lies in this thread's dead stack now. The thread has 4 MB of stack or more.
#[cfg(target_os = "linux")]
pub fn on_this_stack(sought: Sought) -> bool {
    holds(&dead_stack(), &sought)
}

/// Leaves a copy some way down the stack, for a control.
#[inline(never)]
pub fn leave(bytes: &[u8]) {
    let mut room = [0u8; 1 << 16];
    room[..bytes.len()].copy_from_slice(bytes);
    std::hint::black_box(&mut room);
}
