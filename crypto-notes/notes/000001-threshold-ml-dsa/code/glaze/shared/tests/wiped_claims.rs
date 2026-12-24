//! The engine frees no block with 8 bytes in a row of stale stack. The test fills the stack with marks before each step,
//! and seeks them in each block that the step frees. What an unset byte holds depends on the build, so wiped_boxes.rs
//! finds the boxes with such bytes by their sizes.
#[allow(dead_code)]
mod engine_support;
use pingo::engine::{Engine, Layout, Next, Relay, Replies};
use pingo::params;
use std::alloc::{GlobalAlloc, Layout as Block, System};
use std::hint::black_box;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};

/// A run counts from one word on.
const MARKS: [u8; 8] = [0xa7; 8];
static ON: AtomicBool = AtomicBool::new(false);
static FOUND: AtomicUsize = AtomicUsize::new(0);

struct Search;

#[allow(unsafe_code)]
// SAFETY: calls pass their layout to System. Unset bytes of a held block are read too, outside Rust's rules.
unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, block: Block) -> *mut u8 {
        unsafe { System.alloc_zeroed(block) }
    }

    unsafe fn dealloc(&self, at: *mut u8, block: Block) {
        if ON.load(SeqCst) {
            let bytes = unsafe { std::slice::from_raw_parts(at, block.size()) };
            FOUND.fetch_add(bytes.windows(MARKS.len()).any(|w| w == MARKS) as usize, SeqCst);
        }
        unsafe { System.dealloc(at, block) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

/// Fills the stack below the caller, as deep as a step wipes it.
#[inline(never)]
fn fill() {
    black_box(&mut [MARKS[0]; 1 << 16]);
}

fn watched<T>(call: impl FnOnce() -> T) -> T {
    fill();
    ON.store(true, SeqCst);
    let out = call();
    ON.store(false, SeqCst);
    out
}

#[test]
fn a_step_frees_no_word_of_stale_stack() {
    let held = engine_support::group(&params::row(5, 7, 3).unwrap(), 1);
    let (layout, pid, mut passed) = (Layout { blocks: 3, attempts: 2 }, [5; 64], 0);
    let start = |h: &engine_support::Held| watched(|| Engine::start_on(&h.parts(), &pid, layout).unwrap());
    let (mut engines, mut sent): (Vec<_>, Vec<_>) = held.iter().map(start).unzip();
    let mut relay = Relay::new(&held[0].d, &pid, layout);
    while !engines.is_empty() {
        let replies = match relay.round(&std::mem::take(&mut sent)).unwrap() {
            Replies::All(one) => vec![one; held.len()],
            Replies::Last(each, _) => each,
        };
        for (i, e) in std::mem::take(&mut engines).into_iter().enumerate() {
            match watched(|| e.step_on(&held[i].parts(), &replies[i])).unwrap() {
                Next::Send(e, out) => (engines.push(e), sent.push(out)).0,
                Next::Pass(_) => passed += 1,
            }
        }
    }
    assert_eq!((passed, FOUND.swap(0, SeqCst)), (5, 0));
    watched(|| drop(black_box(MARKS.to_vec())));
    assert_eq!(FOUND.load(SeqCst), 1, "the control");
}
