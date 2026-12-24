//! A vote that is formed and then held back leaves no part of it in a freed block.
#![allow(unsafe_code)]
mod common;
mod support;
use common::*;
use harness::Meter;
use harness::seed::Seeds;
use quorum_lock::field::decode;
use range_keys::wire::get_values;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
use support::*;
use zeroize::Zeroizing;

static SOUGHT: OnceLock<[[u8; 10]; 12]> = OnceLock::new();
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
                FOUND.fetch_or(u32::from(bytes.windows(10).any(|w| w == secret)) << k, Relaxed);
            }
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

#[test]
fn votes_that_do_not_leave_leave_no_copy() {
    let c = committee(7, Seeds::Fixed("wipe"));
    let run = Run { shifts: 1, ..Run::new(&c, shape(2, 2, 0, 0)) };
    let (mut s, holders) = prepare(&mut Meter::new(7), &c, &run).unwrap().session(&c);
    let mut again = fresh(&s.table, 1, s.holdings[0].bytes()).unwrap();
    let m = message(FIRST, b"block");
    let opened = open(&c, &m, &notarize(&c, &mut s, &m, &holders, |_, _| ()).unwrap().0);
    let first = s.holdings[0].notarize(&s.table, &m).unwrap();
    let second = s.holdings[0].finalize(&s.table, &m, &opened).unwrap();
    let words = |values: &[u32]| std::array::from_fn(|k| values[k / 4].to_le_bytes()[k % 4]);
    let share = &second[second.len() - c.setting.share_len()..];
    // A vote holds check, 16 bytes of spice, row and tags of 10 bytes.
    let part = |vote: &[u8], at: usize| vote[at..at + 10].try_into().unwrap();
    let tags = c.setting.row_len();
    let sought = [
        part(&first, 48),
        part(&second, 40),
        part(share, 0),
        part(&first, 0),
        part(&first, 32),
        part(&first, 48 + tags),
        part(&second, 0),
        part(&second, 24),
        part(&second, 100 + tags),
        words(&decode(&first, 48, 1).unwrap()[0]),
        words(&decode(&second, 40, 1).unwrap()[0]),
        words(&get_values(share, 256 * c.setting.groups).unwrap()),
    ];
    SOUGHT.set(sought).unwrap();

    let held = Zeroizing::new(again.notarize(&s.table, &m).unwrap());
    assert!(*held == first);
    drop(held);
    let held = Zeroizing::new(again.finalize(&s.table, &m, &opened).unwrap());
    assert!(*held == second);
    drop((held, again));
    assert_eq!(FOUND.load(Relaxed), 0);

    // The control: the plain votes are found.
    drop((first, second));
    assert_eq!(FOUND.load(Relaxed), 0x1ff);
}
