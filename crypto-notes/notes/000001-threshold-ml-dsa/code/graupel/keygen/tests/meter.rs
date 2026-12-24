//! What the meter holds of a key generation. Each byte that this thread allocates is charged as one second, so the
//! times of a meter tell which allocations fell inside its calls.
#![allow(unsafe_code)]
mod common;

use graupel_keygen::engine::Plain;
use graupel_keygen::{Coordinator, reference_string};
use harness::meter::{Meter, Phase, charge};
use harness::seed::Seeds;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

thread_local! {
    static TAKEN: Cell<f64> = const { Cell::new(0.0) };
}

struct Charging;

unsafe impl GlobalAlloc for Charging {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        TAKEN.set(TAKEN.get() + layout.size() as f64);
        charge((layout.size() as f64, 0.0));
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static CHARGING: Charging = Charging;

/// The bytes that this thread allocates in a call.
fn taken<T>(call: impl FnOnce() -> T) -> f64 {
    let before = TAKEN.get();
    call();
    TAKEN.get() - before
}

#[test]
fn the_meter_holds_the_opening_of_a_run_and_the_copies_of_replies() {
    let seeds = Seeds::Fixed("graupel-keygen/meter");
    let committee = common::committee(seeds, 2, 3);
    let run = |rounds| {
        let mut meter = Meter::new(3).with_threaded_parties();
        let all = taken(|| {
            common::run_part::<Plain>(&mut meter, 0..rounds, (2, 3), seeds, None, &mut |_, _, _| ()).unwrap()
        });
        (meter.of(Phase::Keygen).clone(), all)
    };
    let (opening, _) = run(0);
    let string = taken(|| reference_string(&committee));
    let start = taken(|| Coordinator::<Plain>::start(&committee));
    assert!(string > 1e8 && start > 1e7);
    // The coordinator expands the reference string and opens the run, and each party expands the string too.
    assert!(opening.coordinator_cpu > string + start / 2.0, "{}", opening.coordinator_cpu);
    assert!(opening.cpu.iter().all(|&held| held > string), "{:?}", opening.cpu);
    // Identities, the committee and short lists are left outside, and no copy of a reply is.
    let (tally, all) = run(2);
    let outside = all - tally.coordinator_cpu - tally.cpu.iter().sum::<f64>();
    assert!(tally.coordinator_sent > 10_000_000 && outside < 100_000.0, "{outside}");
}
