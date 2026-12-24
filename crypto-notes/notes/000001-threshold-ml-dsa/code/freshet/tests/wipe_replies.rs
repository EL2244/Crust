//! The steps of rounds 4, 6 and 8 free no block that holds a seed of their replies, or a share as 32-bit values.
//! Neither round 6 nor a showing frees one with points of spare lots or their salts.
#![allow(unsafe_code)]
mod common;
mod support;
use common::*;
use freshet::prepare::party::{COMPLAINT, Deal};
use harness::Meter;
use harness::seed::Seeds;
use range_keys::wire::get_values;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering::Relaxed};
use support::*;

static SOUGHT: OnceLock<[[u8; 16]; 7]> = OnceLock::new();
static ARMED: AtomicBool = AtomicBool::new(false);
static FOUND: AtomicU32 = AtomicU32::new(0);

/// An allocator that searches each block before it frees it, while it is armed. A block that grows always moves.
struct Search;

unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if let Some(sought) = SOUGHT.get().filter(|_| ARMED.load(Relaxed)) {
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

/// The replies of party 5, which complains of dealers 1 and 7. The search runs from a request to the first reply.
fn replies() -> Vec<Vec<u8>> {
    let c = committee(7, Seeds::Fixed("wipe"));
    let forge = |forge: &Forge, deal: &mut Deal| {
        if forge.i == 1 || forge.i == 7 {
            forge.shift(deal, 5, 0, 1);
            forge.reseal(deal);
        }
    };
    let (mut meter, seen) = (Meter::new(7), Rc::new(RefCell::new(Vec::new())));
    let log = seen.clone();
    meter.tamper(move |hop, message| {
        let watched = [CHECK, SPARES, SHOW, OPEN].contains(&hop.step);
        ARMED.store(watched && !hop.from_party, Relaxed);
        if watched && hop.from_party && hop.party == 4 {
            log.borrow_mut().push(message.clone());
        }
        Some(message)
    });
    let g = group(&c);
    let run = Run { forge: &forge, shifts: 1, slip: Some(("ask", &g)), ..Run::new(&c, shape(4, 2, 1, 1)) };
    assert_eq!(prepare(&mut meter, &c, &run).unwrap().named, [1, 7]);
    seen.take()
}

#[test]
fn replies_leave_no_copy() {
    let first = replies();
    let values = |bytes: &[u8]| get_values(bytes, 8 * bytes.len() / 23).unwrap();
    let words = |values: &[u32]| std::array::from_fn(|k| values[k / 4].to_le_bytes()[k % 4]);
    let (sixth, eighth) = (values(&split(&first[1], 8)[0]), values(&first[3]));
    // A showing holds seven leaves, and then salt and points of each spare.
    let (salt, points) = (&first[2][7 * 48..], values(&first[2][7 * 48 + 32..][..736]));
    assert_eq!(first[0][0], COMPLAINT);
    // The seed follows seven verdicts, and two sums for each of five dealers end the reply of round 6.
    let sought = [
        first[0][7..23].try_into().unwrap(),
        words(&sixth),
        words(&sixth[sixth.len() - 10..]),
        words(&eighth),
        salt[..16].try_into().unwrap(),
        salt[32..48].try_into().unwrap(),
        words(&points),
    ];
    SOUGHT.set(sought).unwrap();
    assert!(replies() == first);
    assert_eq!(FOUND.load(Relaxed), 0);

    // The control: plain copies are found.
    ARMED.store(true, Relaxed);
    drop((first, sixth, eighth, points));
    assert_eq!(FOUND.load(Relaxed), 0x7f);
}
