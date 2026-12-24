//! When a party boxes the first attempt of a batch, 2 KiB of the stack below hold only zeros in an optimized build.
//! The allocator reads the stack of its own thread through /proc/self/mem.
#![cfg(all(feature = "lab", target_os = "linux"))]
#![allow(unsafe_code)]
mod common;

use common::World;
use frazil::profile::{Form, Profile};
use frazil::view::Name;
use harness::{Meter, seed::Seeds};
use seed_engine::keys::Long;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::fs::File;
use std::os::unix::fs::FileExt;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};

/// The depths between which the allocator reads: below its own calls, and inside the 4 KiB of a wipe.
const NEAR: usize = 512;
const FAR: usize = 2560;

static MEMORY: OnceLock<File> = OnceLock::new();
/// For each block of about the size of an attempt: its address, its size and the bytes other than zero.
static SEEN: [[AtomicUsize; 3]; 1 << 17] = [const { [const { AtomicUsize::new(0) }; 3] }; 1 << 17];
static COUNT: AtomicUsize = AtomicUsize::new(0);
thread_local!(static READ: Cell<[u8; FAR - NEAR]> = const { Cell::new([0; FAR - NEAR]) });

struct Reading;
unsafe impl GlobalAlloc for Reading {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let (Some(memory), 256..512) = (MEMORY.get(), layout.size()) else {
            return unsafe { System.alloc(layout) };
        };
        let (here, read) = (0u8, unsafe { &mut *READ.with(Cell::as_ptr) });
        memory.read_exact_at(read, (&raw const here as usize - FAR) as u64).unwrap();
        let at = unsafe { System.alloc(layout) };
        let row = [at as usize, layout.size(), read.iter().filter(|&&b| b != 0).count()];
        SEEN[COUNT.fetch_add(1, SeqCst)].iter().zip(row).for_each(|(to, x)| to.store(x, SeqCst));
        at
    }
    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        unsafe { System.dealloc(at, layout) }
    }
}
#[global_allocator]
static HEAP: Reading = Reading;

#[test]
fn the_first_attempt_is_boxed_above_zeros() {
    let worlds = [Form::Three, Form::Two]
        .map(|form| World::dealt(&Profile::row(form, 3, 4, 1).unwrap(), Long::Aes, Seeds::Run(1)).small(2));
    MEMORY.set(File::open("/proc/self/mem").unwrap()).unwrap();
    for mut w in worlds {
        w.short = true;
        COUNT.store(0, SeqCst);
        w.fill(&mut Meter::new(4)).unwrap();
        let seen = &SEEN[..COUNT.load(SeqCst)];
        let (batch, left) = (w.coordinator.draw(0).batch, |row: &[AtomicUsize; 3]| row[2].load(SeqCst));
        for x in &w.parties {
            let at = &raw const *x.attempt(&Name { batch, index: 0 }).unwrap().2 as usize;
            let holds = |row: &&[AtomicUsize; 3]| at.wrapping_sub(row[0].load(SeqCst)) < row[1].load(SeqCst);
            assert_eq!(left(seen.iter().rfind(holds).unwrap()), 0, "{:?}", w.p.form);
        }
        // At other blocks the same read finds what calls have left.
        assert!(seen.iter().map(left).max().unwrap() > 256);
    }
}
