//! In a run with no complaint, no freed block of the heap holds the seeds, the link secret or the tag key that the test seeks.
#![allow(unsafe_code)]
mod common;
use common::{committee, evil, keygen, sign};
use harness::Meter;
use harness::seed::Seeds;
use range_keys::{Shape, label};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static SOUGHT: OnceLock<[[u8; 16]; 5]> = OnceLock::new();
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
            FOUND.fetch_add(bytes.windows(16).any(|w| sought.iter().any(|s| s == w)) as u32, Relaxed);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

#[test]
fn seeds_and_keys_leave_no_copy() {
    let c = committee(7, Seeds::Fixed("wipe"));
    let shape = Shape { nonces: 4, spare_nonces: 1, spare_keys: 1 };
    let sid = evil::sid(&c, shape, &evil::lives(&c));
    let lasting = |i: usize| c.seeds.get::<32>("lasting", i, 0);
    let once = label::once_seed(&c.seeds.get("hello", 0, 0), &lasting(0), &c.group.list().hash, 1);
    // The link from dealer 1 to party 5.
    let seed = label::kem_seed(&c.seeds.get("join", 4, 0), &lasting(4), &sid, 5, 1);
    let request = &evil::invites(&c, shape, None)[0];
    let (coins, _) = label::dealer(&c.seeds.get("deal", 0, 0), &lasting(0), &sid, 1, request, 7, 1);
    let key = kem::public_key(kem::Set::MlKem1024, &seed);
    let (_, secret) =
        kem::encapsulate(kem::Set::MlKem1024, &key, coins[128..160].try_into().unwrap()).unwrap();
    let tag_key = label::tag_key(&sid, 1, 5, &secret);
    let cut = |bytes: &[u8]| bytes[..16].try_into().unwrap();
    SOUGHT.set([cut(&once), cut(&seed), cut(&coins[128..]), cut(&secret[..]), cut(&tag_key)]).unwrap();

    let mut made = keygen(&mut Meter::new(7), &c, shape, 0).unwrap();
    sign(&mut Meter::new(7), &c, &mut made, b"block").unwrap();
    drop(made);
    assert_eq!(FOUND.load(Relaxed), 0);

    // The control: plain copies are found.
    drop((once, coins));
    assert_eq!(FOUND.load(Relaxed), 2);
}
