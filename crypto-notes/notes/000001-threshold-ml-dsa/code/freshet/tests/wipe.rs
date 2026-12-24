//! No freed block of the heap holds a seed, a dealt value, a link or a share.
#![allow(unsafe_code)]
mod common;
mod support;
use common::*;
use freshet::prepare::{label, party::Deal};
use harness::Meter;
use harness::seed::Seeds;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
use std::sync::{Mutex, OnceLock};
use support::*;

static SOUGHT: OnceLock<[[u8; 16]; 11]> = OnceLock::new();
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
fn secrets_leave_no_copy() {
    let c = committee(7, Seeds::Fixed("wipe"));
    let seen = Mutex::new([[0; 16]; 11]);
    let note = |forge: &Forge, deal: &mut Deal| {
        let (g, shape, points) = (forge.g, forge.shape, forge.dealing.points(forge.g, 1, 5));
        let words = |values: &[u32]| std::array::from_fn(|k| values[k / 4].to_le_bytes()[k % 4]);
        let seed = kem_seed(&c, &forge.sid, 5, forge.i);
        let once = label::once_seed(
            &c.seeds.get("prepare", 1, 1),
            &c.seeds.get("lasting", 1, 0),
            g.name()[32..].try_into().unwrap(),
            1,
        );
        if forge.i == 1 {
            let secret = kem::decapsulate(kem::Set::MlKem1024, &seed, &deal.parcels[4][..1568]).unwrap();
            seen.lock().unwrap()[..9].copy_from_slice(&[
                words(&forge.dealing.low[0][shape.locks_at(g)..]),
                words(&forge.dealing.high[0]),
                words(&points.low[shape.locks_at(g)..]),
                words(&points.high),
                seed[..16].try_into().unwrap(),
                secret[..16].try_into().unwrap(),
                label::link(&forge.sid, 1, 5, &secret)[66..82].try_into().unwrap(),
                label::sieve(&forge.sid, 1, 5, &secret)[66..82].try_into().unwrap(),
                once[..16].try_into().unwrap(),
            ]);
        }
    };
    let run = || Run { shifts: 1, ..Run::new(&c, shape(2, 2, 0, 0)) };
    let first = prepare(&mut Meter::new(7), &c, &Run { forge: &note, ..run() }).unwrap();
    let mut sought = seen.into_inner().unwrap();
    sought[9].copy_from_slice(&first.holdings[6].as_ref().unwrap().bytes()[97..113]);
    sought[10].copy_from_slice(&first.holdings[6].as_ref().unwrap().bytes()[65..81]);
    drop(first);
    SOUGHT.set(sought).unwrap();

    let second = prepare(&mut Meter::new(7), &c, &run()).unwrap();
    assert!(second.holdings[6].as_ref().unwrap().bytes()[65..81] == sought[10]);
    let (mut s, mut holders) = second.session(&c);
    // Party 7 votes first, so that it uses its seed.
    holders.reverse();
    let m = message(FIRST, b"block");
    let (notarization, _) = notarize(&c, &mut s, &m, &holders, |_, _| ()).unwrap();
    finalize(&c, &mut s, &m, &open(&c, &m, &notarization), &holders, |_, _| ());
    drop(s);
    assert_eq!(FOUND.load(Relaxed), 0);

    // The control: a plain copy is found.
    drop(sought[3].to_vec());
    assert_eq!(FOUND.load(Relaxed), 8);
}
