//! A dealing that is sealed and then held back leaves no copy of its signature in a freed block.
#![allow(unsafe_code)]
mod common;
mod support;
use common::*;
use freshet::prepare::coordinator::{Checking, lives};
use freshet::prepare::party::hello;
use freshet::prepare::shape::{ONCE_LEN, SEAL_LEN};
use harness::seed::Seeds;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
use support::*;
use zeroize::Zeroizing;

static SOUGHT: OnceLock<[[u8; 16]; 3]> = OnceLock::new();
static FOUND: AtomicU32 = AtomicU32::new(0);

/// An allocator that searches each block before it frees it. A block that grows always moves.
struct Search;

unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if let Some(sought) = SOUGHT.get() {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            for (k, secret) in sought.iter().enumerate() {
                FOUND.fetch_or(u32::from(bytes.windows(16).any(|w| w == secret)) << k, Relaxed);
            }
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

#[test]
fn a_signature_that_does_not_leave_leaves_no_copy() {
    let c = committee(4, Seeds::Fixed("wipe"));
    let (g, shape) = (group(&c), shape(2, 1, 1, 1));
    let seed = |round, i| c.seeds.get::<64>("prepare", i, round);
    let lasting = |i| c.seeds.get::<32>("lasting", i, 0);
    let greet = |i| hello(&g, i, &seed(1, i), &lasting(i)).unwrap();
    let listed = lives(&g, &Vec::from_iter(c.all().into_iter().map(|i| greet(i).1)));
    let join = |i| greet(i).0.join(&g, &shape, &listed, &seed(2, i), &lasting(i)).unwrap();
    let joins = Vec::from_iter(c.all().into_iter().map(|i| [join(i).1, c.sign(i, &join(i).2)].concat()));
    let requests = Checking::new(&g, &shape, &listed, &joins).unwrap().1;
    let front = || join(1).0.deal(&g, &requests[0], &seed(3, 1), &lasting(1)).unwrap().1.front;
    let first = front();
    let part = |at: usize| first[g.header_len() + at..][..16].try_into().unwrap();
    SOUGHT.set([part(ONCE_LEN), part(ONCE_LEN + 2000), part(SEAL_LEN - 100)]).unwrap();
    assert!(*Zeroizing::new(front()) == first);
    assert_eq!(FOUND.load(Relaxed), 0);

    // The control: the plain front is found.
    drop(first);
    assert_eq!(FOUND.load(Relaxed), 0b111);
}
