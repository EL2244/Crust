//! A list of the live blocks of the heap up to 64 KiB. It reads bytes that may be unset, which lies outside the
//! language's rules.
#![allow(unsafe_code)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicPtr, Ordering::SeqCst};

struct Node {
    prev: *mut Node,
    next: *mut Node,
    size: usize,
}
static LOCK: AtomicBool = AtomicBool::new(false);
static HEAD: AtomicPtr<Node> = AtomicPtr::new(std::ptr::null_mut());
fn locked<T>(f: impl FnOnce() -> T) -> T {
    while LOCK.swap(true, SeqCst) {
        std::hint::spin_loop();
    }
    let out = f();
    LOCK.store(false, SeqCst);
    out
}
fn tracked(l: Layout) -> bool {
    l.align() <= 32 && l.size() <= 1 << 16
}
struct Live;
unsafe impl GlobalAlloc for Live {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        if !tracked(l) {
            return unsafe { System.alloc(l) };
        }
        let p = unsafe { System.alloc_zeroed(Layout::from_size_align_unchecked(l.size() + 32, 32)) };
        let n = p.cast::<Node>();
        locked(|| unsafe {
            let head = HEAD.load(SeqCst);
            n.write(Node { prev: std::ptr::null_mut(), next: head, size: l.size() });
            if !head.is_null() {
                (*head).prev = n;
            }
            HEAD.store(n, SeqCst);
        });
        unsafe { p.add(32) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        if !tracked(l) {
            return unsafe { System.dealloc(p, l) };
        }
        let n = unsafe { p.sub(32) }.cast::<Node>();
        locked(|| unsafe {
            let (prev, next) = ((*n).prev, (*n).next);
            if prev.is_null() {
                HEAD.store(next, SeqCst);
            } else {
                (*prev).next = next;
            }
            if !next.is_null() {
                (*next).prev = prev;
            }
        });
        unsafe { System.dealloc(n.cast(), Layout::from_size_align_unchecked(l.size() + 32, 32)) }
    }
}
#[global_allocator]
static LIVE: Live = Live;

/// Copies of all live blocks of this size, one after the other.
pub fn live(size: usize) -> Vec<u8> {
    let mut out = Vec::<u8>::with_capacity((1 << 27) + 1);
    locked(|| unsafe {
        let mut n = HEAD.load(SeqCst);
        while !n.is_null() {
            if (*n).size == size && out.len() + size <= out.capacity() {
                out.extend_from_slice(std::slice::from_raw_parts(n.cast::<u8>().add(32), size));
            }
            n = (*n).next;
        }
    });
    out
}

/// The count of live blocks that hold these bytes, while no other thread runs.
pub fn holding(bytes: &[u8]) -> usize {
    locked(|| unsafe {
        let (mut n, mut count) = (HEAD.load(SeqCst), 0);
        while !n.is_null() {
            let block = std::slice::from_raw_parts(n.cast::<u8>().add(32), (*n).size);
            count += block.windows(bytes.len()).any(|x| x == bytes) as usize;
            n = (*n).next;
        }
        count
    })
}

/// The address of these bytes in a live block.
pub fn place(bytes: &[u8]) -> Option<usize> {
    locked(|| unsafe {
        let (mut n, mut found) = (HEAD.load(SeqCst), None);
        while !n.is_null() {
            let block = std::slice::from_raw_parts(n.cast::<u8>().add(32), (*n).size);
            found = found.or(block.windows(bytes.len()).find(|x| *x == bytes).map(|x| x.as_ptr().addr()));
            n = (*n).next;
        }
        found
    })
}

/// The word at this address, if a live block holds it.
pub fn word(at: usize) -> Option<usize> {
    locked(|| unsafe {
        let (mut n, mut found) = (HEAD.load(SeqCst), None);
        while !n.is_null() {
            let block = std::slice::from_raw_parts(n.cast::<u8>().add(32), (*n).size);
            let inside = at.checked_sub(block.as_ptr().addr()).and_then(|x| block.get(x..)?.first_chunk());
            found = found.or(inside.map(|x| usize::from_ne_bytes(*x)));
            n = (*n).next;
        }
        found
    })
}
