//! A share wipes its origin, since the form for a run leaves 64 bytes unset.
mod common;

use common::OWNER;
use common::keys::Record;
use harness::seed::Seeds;
use seed_engine::keys::{Long, Origin};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use yedoma::profile::Profile;

static SOUGHT: OnceLock<[u8; 65]> = OnceLock::new();
static FOUND: AtomicUsize = AtomicUsize::new(0);

struct Scan;

#[global_allocator]
static SCAN: Scan = Scan;

#[allow(unsafe_code)]
// SAFETY: each call goes to the system's allocator. Unset bytes are read as they lie, outside Rust's rules.
unsafe impl GlobalAlloc for Scan {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if let Some(origin) = SOUGHT.get() {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            FOUND.fetch_add(bytes.windows(64).any(|x| x == &origin[1..]) as usize, SeqCst);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[test]
fn a_dropped_share_leaves_no_origin() {
    let (p, record) = (Profile::least(1), Record::dealt(3, Seeds::Run(0)));
    let keys = record.deal(&common::terms(&p, Long::Aes), &[1; 64]);
    let shares = common::deal(&p, (&keys, &record), &[1; 32], &[2; 64]).unwrap();
    let control = Box::new(shares[0].report(&keys[0]).unwrap().shares);
    SOUGHT.set(Origin::of(OWNER).encode()).unwrap();
    drop(shares);
    assert_eq!(FOUND.load(SeqCst), 0);
    drop(control);
    assert_eq!(FOUND.load(SeqCst), 1);
}
