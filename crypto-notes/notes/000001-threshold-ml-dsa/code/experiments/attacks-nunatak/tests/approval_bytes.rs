//! An approval that its caller stores, logs or sends. The bytes that it holds on the heap reach a corrupt E1 or
//! dealer, which then reads one signature. In the control the bytes are those of the same block when it is freed.
#![allow(unsafe_code)]
use attacks_nunatak::group::{Host, ROLES, batch, generated, session};
use attacks_nunatak::{judge, pair_keys, report};
use harness::seed::Seeds;
use nunatak::engine::Plan;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::Mutex;
use std::sync::atomic::{AtomicPtr, Ordering::SeqCst};

/// The last block of 96 bytes that was given out.
static BLOCK: AtomicPtr<u8> = AtomicPtr::new(std::ptr::null_mut());
/// The block of the approval, and its bytes when it is freed.
static WATCHED: AtomicPtr<u8> = AtomicPtr::new(std::ptr::null_mut());
static FREED: Mutex<Option<[u8; 96]>> = Mutex::new(None);

struct Watch;

unsafe impl GlobalAlloc for Watch {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let p = unsafe { System.alloc(layout) };
        if layout.size() == 96 {
            BLOCK.store(p, SeqCst);
        }
        p
    }

    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        if WATCHED.compare_exchange(p, std::ptr::null_mut(), SeqCst, SeqCst).is_ok() {
            *FREED.lock().unwrap() = Some(unsafe { p.cast::<[u8; 96]>().read() });
        }
        unsafe { System.dealloc(p, layout) }
    }
}

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn the_bytes_of_an_approval_beside_a_corrupt_party() {
    let seeds = Seeds::Fixed("attacks-nunatak/approval-bytes");
    let shares = generated(seeds);
    let mut hosts = Host::all(&shares, seeds);
    let plan = Plan { roles: ROLES, fresh: 32, old: Vec::new(), attempts: (0..32).collect() };
    let request = batch(&mut hosts, plan).unwrap().remove(2);
    let mut approval = hosts[1].party.approve(ROLES, b"", b"approved").unwrap();
    let block = BLOCK.load(SeqCst);
    WATCHED.store(block, SeqCst);
    // The approval is alive, and it owns this block.
    let held = unsafe { block.cast::<[u8; 96]>().read() };
    let ended = session(&mut hosts, ROLES, &mut approval, b"approved", 1).unwrap();
    drop(approval);
    let freed = FREED.lock().unwrap().expect("the block is freed");
    for (when, bytes, expected) in [("held", held, "key"), ("dropped", freed, "no key")] {
        for corrupt in [ROLES.first, ROLES.dealer] {
            let mut pair = *shares[corrupt].keys();
            pair[corrupt].copy_from_slice(&bytes[32 * corrupt..][..32]);
            let signature = ended.signature.as_ref().unwrap();
            let s1 = pair_keys::from_a_signature(&pair, shares[0].pk(), &request, &ended.sent, signature);
            let play = format!("approval {when}, corrupt party {corrupt}");
            report(&play, judge::key(shares[0].pk(), s1.as_deref()), expected);
        }
    }
}
