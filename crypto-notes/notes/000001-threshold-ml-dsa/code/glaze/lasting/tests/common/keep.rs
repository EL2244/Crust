//! A watch on the blocks of the heap that a thread frees.
#![allow(unsafe_code)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static FREED: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
}

/// The least and the greatest address of all blocks so far.
static SPAN: [AtomicUsize; 2] = [AtomicUsize::new(usize::MAX), AtomicUsize::new(0)];

/// An allocator that keeps a copy of each block up to 1 MB that it frees, unless it is zero. A block that grows moves.
/// It reads bytes that may be unset, which lies outside the language's rules.
struct Keep;

unsafe impl GlobalAlloc for Keep {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let block = unsafe { System.alloc_zeroed(layout) };
        SPAN[0].fetch_min(block.addr(), Relaxed);
        SPAN[1].fetch_max(block.addr() + layout.size(), Relaxed);
        block
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if layout.size() <= 1 << 20 && ON.try_with(|on| on.replace(false)) == Ok(true) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            if bytes.iter().any(|&b| b != 0) {
                let _ = FREED.try_with(|freed| freed.borrow_mut().push(bytes.to_vec()));
            }
            ON.set(true);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static KEEP: Keep = Keep;

/// Runs work of a signer with the watch on.
pub fn watched<T>(work: impl FnOnce() -> T) -> T {
    ON.set(true);
    let out = work();
    ON.set(false);
    out
}

/// The count of freed blocks that hold a secret. Each secret has two bytes or more.
pub fn left(secrets: &[Vec<u8>]) -> usize {
    // A place is compared with the secrets that begin with its first two bytes.
    let (first, mut under) =
        (|x: &[u8]| usize::from(x[0]) << 8 | usize::from(x[1]), vec![Vec::new(); 1 << 16]);
    secrets.iter().for_each(|s| under[first(s)].push(s));
    let at = |x: &[u8]| under[first(x)].iter().any(|s| x.starts_with(s));
    FREED.take().iter().filter(|block| (1..block.len()).any(|i| at(&block[i - 1..]))).count()
}

/// The first bytes of values as they lie in memory.
pub fn raw<T>(x: &[T], bytes: usize) -> Vec<u8> {
    unsafe { std::slice::from_raw_parts(x.as_ptr().cast(), bytes) }.to_vec()
}

/// The blocks that some work frees with a content.
pub fn freed<T>(work: impl FnOnce() -> T) -> Vec<Vec<u8>> {
    FREED.take();
    watched(|| drop(work()));
    FREED.take()
}

/// Whether some work frees a block that meets a test. The blocks stay for left.
pub fn frees(work: impl FnOnce(), test: impl Fn(&[u8]) -> bool) -> bool {
    let from = FREED.with_borrow(Vec::len);
    watched(work);
    FREED.with_borrow(|all| all[from..].iter().any(|x| test(x)))
}

/// The words of these blocks, but for those that can be addresses of the heap, which differ from run to run.
pub fn words(blocks: &[Vec<u8>]) -> Vec<&[u8]> {
    let heap = SPAN[0].load(Relaxed)..=SPAN[1].load(Relaxed);
    let inside = |w: &[u8]| w.try_into().is_ok_and(|w| heap.contains(&usize::from_ne_bytes(w)));
    blocks.iter().flat_map(|x| x.chunks(size_of::<usize>())).filter(|w| !inside(w)).collect()
}
