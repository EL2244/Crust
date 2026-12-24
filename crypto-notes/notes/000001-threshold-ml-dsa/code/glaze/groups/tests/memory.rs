//! A refusal of a line of the walk ends the job with Memory, and the table serves again. A plain vector would abort.
use glaze_groups::class::Class;
use glaze_groups::copies::{Seeds, Source};
use glaze_groups::rests::{Fail, Job, Table};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};

/// Bytes of the sum for one set in a line.
const SUM: usize = 4 * 256 * 15;
/// The blocks of three or more sums that pass before one is refused.
static SPARED: AtomicUsize = AtomicUsize::new(usize::MAX);
/// Such blocks that were freed with a byte that is not zero.
static LEFT: AtomicUsize = AtomicUsize::new(0);

/// Whether the block has the form of a line of three or more sums.
fn watched(layout: Layout) -> bool {
    layout.size() >= 3 * SUM && layout.size().is_multiple_of(SUM) && layout.align() == 4
}

struct Capped;

#[allow(unsafe_code)]
// SAFETY: a call goes to the system's allocator with the same arguments, or gives null, which means a refusal.
unsafe impl GlobalAlloc for Capped {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if watched(layout) && SPARED.fetch_sub(1, Ordering::Relaxed) == 0 {
            return std::ptr::null_mut();
        }
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, old: *mut u8, layout: Layout) {
        if watched(layout) {
            // SAFETY: the block is live, and it started as zeros.
            let bytes = unsafe { std::slice::from_raw_parts(old, layout.size()) };
            LEFT.fetch_add(bytes.iter().any(|&b| b != 0) as usize, Ordering::Relaxed);
        }
        unsafe { System.dealloc(old, layout) }
    }
}

#[global_allocator]
static CAPPED: Capped = Capped;

#[test]
fn each_refused_line_ends_the_job() {
    let class = Class::of(&glaze_joined::keys::List::new(&[147], &[]).unwrap()).unwrap();
    let shared = (0..class.seeds()).map(|x| [x as u8 + 1; 32]).collect();
    let (source, seeds) =
        (Source::new(&class, &[1; 64], &[2; 64]), Seeds { own: Box::new([0xff; 32]), shared });
    // At 13 of 19 three of the six idle parties are fixed, and six parties lie above them.
    let (table, job) = (Table::new(&source, 0, &seeds).unwrap(), Job::From(1 << 12 | 0b110));
    SPARED.store(usize::MAX, Ordering::Relaxed);
    let whole = table.check(job).unwrap();
    let lines = usize::MAX - SPARED.load(Ordering::Relaxed);
    // The first lines hold 6, 15 and 20 sums, and nine below them 3 to 10.
    assert_eq!((whole.count(), lines), (20, 12));
    for spared in 0..lines {
        SPARED.store(spared, Ordering::Relaxed);
        assert_eq!(table.check(job), Err(Fail::Memory), "{spared}");
        // Nothing more is asked after a refusal.
        assert_eq!(SPARED.load(Ordering::Relaxed), usize::MAX);
        assert_eq!(table.check(job), Ok(whole));
    }
    assert_eq!(LEFT.load(Ordering::Relaxed), 0);
}
