//! The coins for Blind are erased before their memory is freed.
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use sylvanite_core::{error::ApiError, scheme::Plain};
use sylvanite_tokens::engine::{Engine, perform};
use sylvanite_tokens::machine::Action;

const COINS: [u8; 56] = [0xc7; 56];
static SEEN: AtomicBool = AtomicBool::new(false);
struct Looks;

unsafe impl GlobalAlloc for Looks {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(l) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        SEEN.fetch_or(unsafe { std::slice::from_raw_parts(p, l.size()) } == COINS, Relaxed);
        unsafe { System.dealloc(p, l) }
    }
}

#[global_allocator]
static A: Looks = Looks;

#[test]
fn coins() {
    let mut e = Engine { code: 3, secret: [0; 32], key: None, states: vec![], next: 0, drawn: true, error: ApiError::Fault };
    perform::<Plain>(&mut e, Action::Blind(vec![], vec![]), std::hint::black_box(COINS.to_vec()));
    assert!(!SEEN.load(Relaxed));
    drop(std::hint::black_box(COINS.to_vec()));
    assert!(SEEN.load(Relaxed));
}
