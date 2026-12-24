//! A global allocator for programs whose heap is full of secret shares.

use std::alloc::{GlobalAlloc, Layout, System};
use std::ffi::c_int;
use std::ptr;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Mutex, MutexGuard, PoisonError};

/// Blocks of at least this many bytes come from the pool.
const LARGE: usize = 4 << 10;
const CACHE_LINE: usize = 64;
/// The pool grows by multiples of this much address space. Pages cost nothing until a block uses them.
const GROWTH: usize = 256 << 20;

unsafe extern "C" {
    fn mmap(hint: *mut u8, size: usize, access: c_int, flags: c_int, file: c_int, offset: i64) -> *mut u8;
    fn madvise(start: *mut u8, length: usize, advice: c_int) -> c_int;
}

/// Zeroes memory when it is freed or moved.
///
/// Large blocks are aligned to a cache line and come from a pool that all threads share and that
/// never shrinks. Since its free memory is always zero, a new zero matrix costs no second pass.
/// Small blocks come from the system's allocator, with unused bytes at both ends.
///
/// The pool reserves address space 256 MiB at a time. It has a lock, so a child forked from a process
/// with several threads must not allocate before it calls `exec`.
///
/// Copies on the stack and in registers are left to [`guard`](crate::guard); nothing here keeps live
/// secrets out of swap space or core dumps.
///
/// ```
/// #[global_allocator]
/// static ALLOCATOR: tf_core::alloc::WipingAllocator = tf_core::alloc::WipingAllocator;
/// ```
pub struct WipingAllocator;

/// The bytes that a block takes from the pool, unless it comes from the system's allocator.
#[inline]
fn pooled_size(layout: Layout) -> Option<usize> {
    (layout.size() >= LARGE && layout.align() <= CACHE_LINE)
        .then(|| layout.size().next_multiple_of(CACHE_LINE))
}

/// The unused bytes before a block from the system's allocator, and the layout that is asked of it,
/// with eight more at the end. That allocator keeps its links at the ends of free blocks. On Zen 3
/// and Zen 4 its time follows these words in a neighbour that is in use.
#[inline]
fn padded(layout: Layout) -> Option<(usize, Layout)> {
    let head = layout.align().max(32);
    Some((head, Layout::from_size_align(layout.size().checked_add(head + 8)?, layout.align()).ok()?))
}

#[inline]
fn from_system(layout: Layout, allocate: impl FnOnce(Layout) -> *mut u8) -> *mut u8 {
    let Some((head, padded)) = padded(layout) else { return ptr::null_mut() };
    let block = allocate(padded);
    if block.is_null() { block } else { block.wrapping_add(head) }
}

// SAFETY: the layout alone decides where a block comes from, so it returns to the same place. The pool
// hands out disjoint, mapped ranges whose ends are multiples of a cache line, and is given only zeroed
// memory. A padded block begins at a multiple of its alignment. The default `realloc` allocates, copies and frees.
unsafe impl GlobalAlloc for WipingAllocator {
    #[inline]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: the caller guarantees a non-zero size.
        let system = || from_system(layout, |padded| unsafe { System.alloc(padded) });
        pooled_size(layout).map_or_else(system, from_pool)
    }

    #[inline]
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        // SAFETY: the caller guarantees a non-zero size.
        let system = || from_system(layout, |padded| unsafe { System.alloc_zeroed(padded) });
        pooled_size(layout).map_or_else(system, from_pool)
    }

    #[inline]
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        // SAFETY: the caller guarantees that `block` was allocated here with this layout. The assembly
        // is empty; it only stops the compiler from removing stores to memory that is about to die.
        unsafe {
            block.write_bytes(0, layout.size());
            std::arch::asm!("/* {0} */", in(reg) block, options(nostack, preserves_flags));
            match pooled_size(layout) {
                Some(size) => pool().give(block.addr(), size),
                None => {
                    let (head, padded) = padded(layout).unwrap_unchecked();
                    System.dealloc(block.sub(head), padded)
                }
            }
        }
    }
}

fn pool() -> MutexGuard<'static, Holes<{ 1 << 18 }>> {
    static POOL: Mutex<Holes<{ 1 << 18 }>> = Mutex::new(Holes::new());
    POOL.lock().unwrap_or_else(PoisonError::into_inner)
}

/// A zeroed block, or null if the kernel has no more memory.
fn from_pool(size: usize) -> *mut u8 {
    let mut pool = pool();
    let address = pool.take(size).or_else(|| {
        let growth = size.next_multiple_of(GROWTH);
        pool.give(map_zeroed(growth)?, growth);
        pool.take(size)
    });
    drop(pool);
    let Some(block) = address.map(ptr::with_exposed_provenance_mut) else { return ptr::null_mut() };
    fetch_new_pages(block, size);
    block
}

/// Asks for the pages of `block` that lie below every earlier block, which is cheaper than a fault for each.
fn fetch_new_pages(block: *mut u8, size: usize) {
    const PAGE: usize = 4 << 10;
    const POPULATE_WRITE: c_int = 23;
    static LOWEST: AtomicUsize = AtomicUsize::new(usize::MAX);
    let start = block.addr() / PAGE * PAGE;
    let end = LOWEST.fetch_min(start, Ordering::Relaxed).min(block.addr() + size);
    if start < end {
        // SAFETY: the pages are mapped, and this advice does not change their contents.
        unsafe { madvise(block.with_addr(start), end - start, POPULATE_WRITE) };
    }
}

fn map_zeroed(size: usize) -> Option<usize> {
    const READ_WRITE: c_int = 0x3;
    const PRIVATE_ANONYMOUS: c_int = 0x22;
    const HUGE_PAGES: c_int = 14;
    static GROWN: AtomicBool = AtomicBool::new(false);
    // SAFETY: a new mapping at an address of the kernel's choice affects no existing memory.
    let start = unsafe { mmap(ptr::null_mut(), size, READ_WRITE, PRIVATE_ANONYMOUS, -1, 0) };
    if start.addr() == usize::MAX {
        return None;
    }
    // Huge pages are a little faster to use, but on a virtual machine they can be far slower to
    // obtain, so only a process that needs a second mapping asks for them.
    if GROWN.swap(true, Ordering::Relaxed) {
        // SAFETY: the pages are mapped, and this advice does not change their contents.
        unsafe { madvise(start, size, HUGE_PAGES) };
    }
    Some(start.expose_provenance())
}

#[derive(Clone, Copy)]
struct Hole {
    start: usize,
    end: usize,
}

/// Up to `N` free ranges of addresses, from the highest down, no two of which touch.
struct Holes<const N: usize> {
    count: usize,
    holes: [Hole; N],
}

impl<const N: usize> Holes<N> {
    const fn new() -> Self {
        Self { count: 0, holes: [Hole { start: 0, end: 0 }; N] }
    }

    /// Takes the highest range that fits. The kernel maps new memory below the old, so this prefers
    /// memory that has been used before.
    fn take(&mut self, size: usize) -> Option<usize> {
        let index = self.holes[..self.count].iter().position(|hole| hole.end - hole.start >= size)?;
        self.holes[index].end -= size;
        let Hole { start, end } = self.holes[index];
        if start == end {
            self.remove(index);
        }
        Some(end)
    }

    /// Adds a range that overlaps no hole. If the list is full, the range is lost.
    fn give(&mut self, start: usize, size: usize) {
        let (holes, end) = (&mut self.holes[..self.count], start + size);
        let index = holes.partition_point(|hole| hole.start > start);
        let touches_above = index > 0 && holes[index - 1].start == end;
        let touches_below = index < holes.len() && holes[index].end == start;
        match (touches_above, touches_below) {
            (true, true) => {
                holes[index - 1].start = holes[index].start;
                self.remove(index);
            }
            (true, false) => holes[index - 1].start = start,
            (false, true) => holes[index].end = end,
            (false, false) if self.count < N => {
                self.holes.copy_within(index..self.count, index + 1);
                self.holes[index] = Hole { start, end };
                self.count += 1;
            }
            (false, false) => {}
        }
    }

    fn remove(&mut self, index: usize) {
        self.holes.copy_within(index + 1..self.count, index);
        self.count -= 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Prg;

    #[test]
    fn holes_match_a_map_of_free_bytes() {
        let (mut holes, mut free, mut live) = (Holes::<128>::new(), [true; 256], Vec::new());
        holes.give(0, free.len());
        let mut coins = Prg::new([4; 32]);
        for _ in 0..20_000 {
            let [action, choice] = coins.bytes().map(usize::from);
            if action < 140 || live.is_empty() {
                let size = 1 + choice % 12;
                let expected = free.windows(size).rposition(|range| !range.contains(&false));
                assert_eq!(holes.take(size), expected);
                if let Some(start) = expected {
                    free[start..][..size].fill(false);
                    live.push((start, size));
                }
            } else {
                let (start, size) = live.swap_remove(choice % live.len());
                free[start..][..size].fill(true);
                holes.give(start, size);
            }
        }
    }

    #[test]
    fn a_full_list_loses_the_range() {
        let mut holes = Holes::<1>::new();
        holes.give(0, 4);
        holes.give(8, 4);
        assert_eq!([holes.take(4), holes.take(4)], [Some(0), None]);
    }

    #[test]
    fn a_used_up_hole_frees_its_place_in_the_list() {
        let mut holes = Holes::<1>::new();
        for start in [0, 8] {
            holes.give(start, 4);
            assert_eq!(holes.take(4), Some(start));
        }
    }
}
