//! Two holders of one batch fail on two threads, and one alone gives a finding. An allocator stops one thread at
//! its n-th allocation, so that each order of steps is exact.
#![allow(unsafe_code)]
mod support;

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};

use harness::Meter;
use moulin_majority_full::signer::*;
use support::{Group, Honest};

thread_local!(static STOP_AT: Cell<usize> = const { Cell::new(0) });
static STAGE: AtomicUsize = AtomicUsize::new(0);

fn wait(stage: usize) {
    while STAGE.load(SeqCst) != stage {
        std::hint::spin_loop();
    }
}

struct Stops;

unsafe impl GlobalAlloc for Stops {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let left = STOP_AT.try_with(Cell::get).unwrap_or(0);
        if left > 0 {
            STOP_AT.set(left - 1);
        }
        if left == 1 {
            STAGE.store(1, SeqCst);
            wait(2);
        }
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static STOPS: Stops = Stops;

/// Runs slow up to its n-th allocation or its end, then quick whole, then the rest of slow.
fn between(n: usize, slow: impl FnOnce() -> bool + Send, quick: impl FnOnce() -> bool) -> [bool; 2] {
    STAGE.store(0, SeqCst);
    std::thread::scope(|scope| {
        let held = scope.spawn(|| {
            STOP_AT.set(n);
            let out = slow();
            if STOP_AT.replace(0) > 0 {
                STAGE.store(1, SeqCst);
            }
            out
        });
        wait(1);
        let out = quick();
        STAGE.store(2, SeqCst);
        [held.join().unwrap(), out]
    })
}

fn shows(found: Finding) -> bool {
    found.cheaters.len() + found.pairs.len() + found.silent.len() > 0
}

/// A complaint in the session, or its deadline.
fn fails(session: &mut Session<Vec<Signature>>, complaint: bool) -> bool {
    if complaint {
        _ = session.take_complaint(1, &[2]);
    }
    shows(session.finding(!complaint))
}

#[test]
fn one_holder_alone_gives_a_finding() {
    let (mut group, mut meter) = (Group::replayable(3, 3, "race"), Meter::new(3));
    let key = group.key(&mut meter);
    let message = Message::new(b"test", b"text").unwrap();
    // None stands for a late complaint at the batch.
    let kinds = [None, Some(true), Some(false)];
    for (slow, quick) in kinds.into_iter().flat_map(|slow| kinds.map(|quick| (slow, quick))).skip(1) {
        for n in 1..=3 {
            let mut batch = group.preprocess(&mut meter, &key, &[1, 2, 3], 4, None, &mut Honest).unwrap();
            let [mut a, mut b] = [(); 2].map(|()| batch.signing(1, &message).unwrap().0);
            let mut late = || batch.complaint(2, &[3]).is_ok_and(shows);
            let found = match (slow, quick) {
                (None, Some(quick)) => between(n, late, || fails(&mut b, quick)),
                (Some(slow), None) => between(n, || fails(&mut a, slow), &mut late),
                (Some(slow), Some(quick)) => between(n, || fails(&mut a, slow), || fails(&mut b, quick)),
                (None, None) => unreachable!(),
            };
            assert!(found[0] != found[1], "{slow:?} stopped at {n}, then {quick:?}: {found:?}");
            group.drop_batch();
        }
    }
}
