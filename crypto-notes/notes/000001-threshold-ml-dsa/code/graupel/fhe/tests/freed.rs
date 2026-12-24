//! What the crate leaves in freed heap, under an allocator that aligns a block no further than its layout asks.
#![allow(unsafe_code)]
mod common;
#[path = "common/kernels.rs"]
mod kernels;

use common::Rng;
use graupel_fhe::adjoint::Adjoint;
use graupel_fhe::dealer::lock_row_linear;
use graupel_fhe::lock::Lock;
use graupel_fhe::nonce::NonceReader;
use graupel_fhe::opening::{DEGREE, LOCK_KEY_LEN};
use graupel_fhe::table::{Row, lock_rows};
use graupel_fhe::{Evaluator, certificate_probe};
use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering::SeqCst};

const PAINT: u8 = 0xa5;
static PAINTS: AtomicBool = AtomicBool::new(false);
/// The longest run of paint in a freed block.
static LONGEST: AtomicUsize = AtomicUsize::new(0);
/// Eight bytes that are sought, with all bits flipped, and the count of freed blocks that hold them.
static SOUGHT: AtomicU64 = AtomicU64::new(0);
static FOUND: AtomicUsize = AtomicUsize::new(0);
/// The tests share these counts, so they run one at a time.
static TURN: Mutex<()> = Mutex::new(());

#[inline(never)]
fn paint() {
    black_box(&mut [PAINT; 1 << 14]);
}

/// The layout with room for a shift by eight bytes off a boundary of 16, where the layout allows that shift.
fn shifted(layout: Layout) -> (Layout, usize) {
    let shift = if layout.align() <= 8 { 8 } else { 0 };
    (Layout::from_size_align(layout.size() + shift, layout.align().max(16)).unwrap(), shift)
}

/// It hands out zeros and reads each block before it frees it. When asked, each request also paints the stack below
/// it, so that bytes which later frames leave unset hold paint.
struct Watch;

#[global_allocator]
static WATCH: Watch = Watch;

// SAFETY: each block lies inside one of the system's allocator, keeps the alignment asked for, and is freed once.
unsafe impl GlobalAlloc for Watch {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let (whole, shift) = shifted(layout);
        let block = unsafe { System.alloc_zeroed(whole) };
        if PAINTS.load(SeqCst) {
            paint();
        }
        if block.is_null() { block } else { unsafe { block.add(shift) } }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
        if PAINTS.load(SeqCst) {
            let run = bytes.split(|&x| x != PAINT).map(<[u8]>::len).max().unwrap_or(0);
            LONGEST.fetch_max(run, SeqCst);
        }
        let sought = SOUGHT.load(SeqCst);
        if sought != 0 && bytes.as_chunks().0.iter().any(|w| !u64::from_le_bytes(*w) == sought) {
            FOUND.fetch_add(1, SeqCst);
        }
        let (whole, shift) = shifted(layout);
        unsafe { System.dealloc(block.sub(shift), whole) }
    }
}

fn longest_run(work: impl FnOnce()) -> usize {
    LONGEST.store(0, SeqCst);
    PAINTS.store(true, SeqCst);
    work();
    PAINTS.store(false, SeqCst);
    LONGEST.load(SeqCst)
}

#[test]
fn bounds_on_noise_need_no_more_alignment_than_their_type() {
    let _turn = TURN.lock();
    let block = black_box(vec![0u64; 64]);
    assert_eq!(block.as_ptr() as usize % 16, 8, "control: the allocator shifts blocks");
    certificate_probe();
}

#[test]
fn a_lock_row_with_no_error_is_wiped() {
    let _turn = TURN.lock();
    let (mut r, row) = (Rng(1), &lock_rows()[0]);
    let (opening, key, product, half) =
        (r.small(DEGREE, 1), r.small(LOCK_KEY_LEN, 1), r.small(DEGREE, 9), r.uniform(row));
    let form = || lock_row_linear(row, &opening, &key, &product, &half);
    let copy = form().to_vec();
    FOUND.store(0, SeqCst);
    SOUGHT.store(!(u64::from(copy[0]) | u64::from(copy[1]) << 32), SeqCst);
    drop(form());
    let wiped = FOUND.load(SeqCst) == 0;
    drop(copy);
    SOUGHT.store(0, SeqCst);
    assert!(wiped);
    assert_eq!(FOUND.load(SeqCst), 1, "control: a plain copy is found");
}

/// Key generation makes these tables inside rounds that hold secrets. Their words may hold the byte of the paint by
/// chance.
#[test]
fn kernels_have_no_unset_bytes() {
    let _turn = TURN.lock();
    if !kernels::chosen("kernels_have_no_unset_bytes") {
        return;
    }
    let zeros = |row: &Row| Some([(); 2].map(|()| vec![0; row.primes.len() * row.count]));
    let run = longest_run(|| drop((Adjoint::new(), NonceReader::new(), Lock::load(&mut |row| zeros(row)))));
    assert!(run < 4, "a run of {run} bytes");
}

/// Public work takes no run of 32 old bytes, the length of a key, from a stack to the heap.
#[test]
fn loading_and_evaluation_free_no_long_run_of_unset_bytes() {
    let _turn = TURN.lock();
    let mut r = Rng(2);
    let run = longest_run(|| {
        let engine = Evaluator::load(&mut |row| Some([r.uniform(row), r.uniform(row)])).unwrap();
        drop(engine.evaluate(&r.vectors()));
    });
    println!("the longest run has {run} bytes");
    assert!(run < 32);
    #[inline(never)]
    fn empty() -> Vec<Option<[u64; 128]>> {
        vec![black_box(None)]
    }
    let control = longest_run(|| {
        drop(black_box(Box::new(0)));
        drop(black_box(empty()));
    });
    assert!(control >= 32, "control: an empty place of 1,024 bytes shows a run of {control} alone");
}
