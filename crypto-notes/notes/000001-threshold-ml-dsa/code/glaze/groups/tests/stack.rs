//! The dealer leaves no piece of the key on the stack, and the frames of the walk stay inside the wipe of the check.
#![cfg(target_os = "linux")]
#![allow(unsafe_code)]
#[path = "../../../common/ct/tests/support/left.rs"]
mod left;
use glaze_groups::class::Class;
use glaze_groups::deal::Deal;
use glaze_groups::rests::{Job, Table};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;
use std::os::unix::fs::FileExt;

thread_local! {
    static LOWEST: Cell<usize> = const { Cell::new(usize::MAX) };
}

/// An allocator that notes the lowest place of the stack at which a block of the size of a rest is taken. The walk
/// takes one in its last frame before the key check.
struct Low;

unsafe impl GlobalAlloc for Low {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if layout.size() == 15 * 256 * 8 {
            let _ = LOWEST.try_with(|lowest| lowest.set(lowest.get().min(here())));
        }
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static LOW: Low = Low;

#[inline(never)]
fn here() -> usize {
    let x = 0u8;
    black_box(&raw const x) as usize
}

/// The depth to which a call writes on the stack, zeros too.
fn written(call: impl FnOnce() + Send) -> usize {
    const DEPTH: usize = 1 << 20;
    #[inline(never)]
    fn fill() {
        black_box(&mut [0xa5u8; DEPTH + 4096]);
    }
    let read = move || {
        let (memory, mut stack) = (std::fs::File::open("/proc/self/mem").unwrap(), vec![0; DEPTH]);
        fill();
        call();
        memory.read_exact_at(&mut stack, (here() - DEPTH) as u64).unwrap();
        DEPTH - stack.iter().position(|&b| b != 0xa5).unwrap()
    };
    std::thread::scope(|s| {
        std::thread::Builder::new().stack_size(4 << 20).spawn_scoped(s, read).unwrap().join().unwrap()
    })
}

fn class(row: u8, sets: &[u32]) -> Class {
    Class::of(&glaze_joined::keys::List::new(&[row], sets).unwrap()).unwrap()
}

/// The depth of the deepest rest in the job with these first idle parties.
#[inline(never)]
fn depth(table: &Table, first: u32) -> usize {
    LOWEST.set(usize::MAX);
    assert!(table.check(Job::From(first)).is_ok());
    here() - LOWEST.get()
}

/// The depth at 17 of 25 in the job that recurses most, from the sizes of frames at 7 of 10. A job with f free parties
/// and l further idle ones holds l levels, each with up to f - l + 1 frames of steps.
fn projected() -> usize {
    let deal = Deal::new(&class(148, &[]), &[5; 64], &[6; 64]).unwrap();
    let table = deal.table(9).unwrap();
    let [none, one, narrow, wide] = [0b111, 0b11, 1 << 5, 1].map(|first| depth(&table, first));
    let step = (wide - narrow) / 10;
    let level = one - none - 7 * step;
    assert_eq!([narrow, wide], [4, 14].map(|steps| none + 2 * level + steps * step));
    none + 7 * level + 119 * step
}

#[test]
fn a_deal_wipes_its_frames() {
    let class = class(148, &[127]);
    let left = left::left(|| drop(Deal::new(&class, &[5; 64], &[6; 64])));
    assert!(left.wiped() && left.bytes < 256, "{left:?}");
}

#[test]
fn a_rest_wipes_its_frames() {
    let deal = Deal::new(&class(148, &[]), &[5; 64], &[6; 64]).unwrap();
    let table = deal.table(0).unwrap();
    let left = left::left(|| assert!(table.rest(127).is_ok()));
    assert!(left.wiped() && left.bytes < 256, "{left:?}");
    // The rest for all parties draws nothing, so the wipe of the call is the deepest write.
    assert!(written(|| assert!(table.rest(1023).is_ok())) >= 1 << 14);
}

/// Below the walk stand 16 kB for the call of the key check, the 131 kB that this check wipes itself and 4 kB to spare.
#[test]
fn the_frames_of_the_walk_fit_the_wipe() {
    let deal = Deal::new(&class(148, &[]), &[5; 64], &[6; 64]).unwrap();
    let table = deal.table(9).unwrap();
    // In a job that is refused at once, nothing reaches deeper than the wipe.
    let (walk, wipe) = (projected(), written(|| assert!(table.check(Job::From(0)).is_err())));
    println!("the walk takes {walk} bytes, and the wipe {wipe}");
    assert!(walk > 0 && walk + (1 << 14) + (1 << 17) + (1 << 12) < wipe);
}

/// At 13 of 19, where the walk reaches below the smaller wipes that follow it.
#[test]
fn a_job_wipes_its_frames() {
    let deal = Deal::new(&class(146, &[]), &[5; 64], &[6; 64]).unwrap();
    let table = deal.table(18).unwrap();
    let left = left::left(|| assert!(table.check(Job::From(0b111)).is_ok()));
    assert!(left.wiped() && left.bytes < 256, "{left:?}");
}

#[test]
#[ignore = "takes 9 GB and about half an hour"]
fn the_deepest_job_at_17_of_25() {
    let deal = Deal::new(&class(141, &[]), &[5; 64], &harness::seed::fixed("check", 1)).unwrap();
    let (table, mut walk) = (deal.table(24).unwrap(), 0);
    let left = left::left(|| walk = depth(&table, 1));
    println!("the walk took {walk} bytes, and left {left:?}");
    assert!(walk == projected() && left.wiped() && left.bytes < 256);
}
