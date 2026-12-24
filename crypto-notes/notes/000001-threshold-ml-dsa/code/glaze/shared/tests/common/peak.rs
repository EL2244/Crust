//! An allocator that counts, for each thread, the bytes asked for less the bytes freed, and the most of these.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::Mutex;
use std::sync::atomic::{AtomicIsize, Ordering::Relaxed};
use std::time::Instant;

thread_local! {
    static HELD: Cell<(isize, isize)> = const { Cell::new((0, 0)) };
}

/// Blocks of at least this size are listed when they are taken or freed, while the list has room.
static LARGE: AtomicIsize = AtomicIsize::new(isize::MAX);
static LIST: Mutex<Vec<(isize, Instant)>> = Mutex::new(Vec::new());

fn add(bytes: isize) {
    if bytes.abs() >= LARGE.load(Relaxed)
        && let Ok(mut list) = LIST.try_lock()
        && list.len() < list.capacity()
    {
        list.push((bytes, Instant::now()));
    }
    let _ = HELD.try_with(|h| h.set((h.get().0 + bytes, h.get().1.max(h.get().0 + bytes))));
}

struct Count;

#[allow(unsafe_code)]
// SAFETY: each call goes to the system's allocator with the same arguments.
unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, block: Layout) -> *mut u8 {
        add(block.size() as isize);
        unsafe { System.alloc(block) }
    }

    unsafe fn alloc_zeroed(&self, block: Layout) -> *mut u8 {
        add(block.size() as isize);
        unsafe { System.alloc_zeroed(block) }
    }

    /// A block that grows counts beside its old place, as if it always moved.
    unsafe fn realloc(&self, at: *mut u8, block: Layout, size: usize) -> *mut u8 {
        add(size as isize);
        add(-(block.size() as isize));
        unsafe { System.realloc(at, block, size) }
    }

    unsafe fn dealloc(&self, at: *mut u8, block: Layout) {
        add(-(block.size() as isize));
        unsafe { System.dealloc(at, block) }
    }
}

#[global_allocator]
static COUNT: Count = Count;

/// Runs a call on this thread. It gives the result, the bytes that are left and the most bytes held at one time, both
/// above the start. The result counts in both.
pub fn watch<T>(call: impl FnOnce() -> T) -> (T, isize, isize) {
    let before = HELD.get().0;
    HELD.set((before, before));
    let out = call();
    let (after, most) = HELD.get();
    (out, after - before, most - before)
}

/// Runs a call, and lists its first 256 blocks from a size on, with their times. A freed block has a minus sign.
pub fn large<T>(from: usize, call: impl FnOnce() -> T) -> (T, Vec<(isize, Instant)>) {
    *LIST.lock().unwrap() = Vec::with_capacity(256);
    LARGE.store(from as isize, Relaxed);
    let out = call();
    LARGE.store(isize::MAX, Relaxed);
    (out, std::mem::take(&mut *LIST.lock().unwrap()))
}

/// The control: lists of known sizes give their bytes, and a list that is freed counts in the peak alone.
pub fn control() {
    let (kept, left, most) = watch(|| {
        drop(std::hint::black_box(vec![1u8; 5000]));
        let mut kept = Vec::<u8>::with_capacity(1000);
        kept.reserve_exact(3000);
        std::hint::black_box(kept)
    });
    assert_eq!((left, most), (3000, 5000));
    let ((_, left, _), list) = large(3000, || watch(|| drop(kept)));
    assert_eq!((left, list.len(), list[0].0), (-3000, 1, -3000));
}
