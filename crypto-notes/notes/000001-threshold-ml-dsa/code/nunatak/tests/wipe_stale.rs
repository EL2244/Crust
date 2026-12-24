//! No freed block of the heap holds 16 bytes in a row of dead frames. A value that is built on the stack and moved
//! to the heap takes along what lay under its unused parts, such as the payload of an empty Option, and a wipe on
//! drop misses those bytes, which may be a key that an earlier call left there. Each call of a party here but plan
//! and discard starts on a stack filled with a mark, and no freed block may hold 16 bytes of the mark in a row. Shorter
//! runs, such as padding, and bytes that an earlier call of the same step wrote over the mark are not seen. A new party,
//! and a state of key generation before and after round 0, move to the heap under the same search.
#![allow(unsafe_code)]
mod common;

use common::World;
use harness::Meter;
use harness::seed::Seeds;
use nunatak::keygen::{self, Listed};
use nunatak::party::{Party, Signed};
use nunatak::{Plan, Roles};
use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

/// The mark, and the bytes of it in a row that count as found.
const MARK: u8 = 0xA5;
const RUN: usize = 16;

/// The blocks found, by size and the place of the mark in them.
static COUNT: AtomicUsize = AtomicUsize::new(0);
static FOUND: [(AtomicUsize, AtomicUsize); 64] = [const { (AtomicUsize::new(0), AtomicUsize::new(0)) }; 64];

/// The most bytes of the mark in one freed block.
static MOST: AtomicUsize = AtomicUsize::new(0);

/// An allocator that searches each block for the mark before it frees it. A block that grows always moves.
struct Search;

unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
        if let Some(at) = bytes.windows(RUN).position(|w| w == [MARK; RUN]) {
            MOST.fetch_max(bytes.iter().filter(|&&b| b == MARK).count(), Relaxed);
            let n = COUNT.load(Relaxed);
            let known =
                (0..n).any(|i| (FOUND[i].0.load(Relaxed), FOUND[i].1.load(Relaxed)) == (layout.size(), at));
            if !known && n < FOUND.len() {
                FOUND[n].0.store(layout.size(), Relaxed);
                FOUND[n].1.store(at, Relaxed);
                COUNT.store(n + 1, Relaxed);
            }
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

/// The size of each block found so far, with the place of the mark.
fn found() -> Vec<(usize, usize)> {
    (0..COUNT.load(Relaxed)).map(|i| (FOUND[i].0.load(Relaxed), FOUND[i].1.load(Relaxed))).collect()
}

/// Fills the stack below the caller with the mark.
#[inline(never)]
fn fill() {
    black_box(&mut [MARK; 1 << 20]);
}

/// Runs a call in frames that lie on the mark.
#[inline(never)]
fn below<T>(call: impl FnOnce() -> T) -> T {
    call()
}

fn marked<T>(call: impl FnOnce() -> T) -> T {
    fill();
    below(call)
}

/// A batch under a plan, up to the given count of E1's bodies, after which both signers give up.
fn batch(p: &mut [Party], plan: Plan, n: u8, bodies: usize) {
    let r = plan.roles;
    let m0 = marked(|| p[r.first].begin(plan, &[n; 32], n as u64)).unwrap();
    let n2 = marked(|| p[r.second].join(r, &m0, &[n + 1; 32], n as u64)).unwrap();
    let rq = marked(|| p[r.first].ask(&n2)).unwrap();
    let reply = marked(|| p[r.dealer].deal(r, &rq)).unwrap();
    let mut m = marked(|| p[r.first].dealt(&reply)).unwrap();
    for _ in 0..bodies {
        let back = marked(|| p[r.second].exchange(&m)).unwrap();
        match back.and_then(|back| marked(|| p[r.first].exchange(&back)).unwrap()) {
            Some(next) => m = next,
            None => return,
        }
    }
    marked(|| p[r.first].abandon());
    marked(|| p[r.second].abandon());
}

/// Signs in sets of two attempts until the signers have none left, and gives the count of signatures.
fn sign(p: &mut [Party], r: Roles) -> usize {
    let mut signatures = 0;
    loop {
        let mut approval = marked(|| p[r.second].approve(r, b"", b"stale")).unwrap();
        let Ok(mut m) = marked(|| p[r.first].sign(r, b"", b"stale", 2)) else { return signatures };
        loop {
            let reply = marked(|| p[r.second].cosign(&mut approval, &m)).unwrap();
            match marked(|| p[r.first].signing(&reply)) {
                Ok(Signed::Send(next)) => m = next,
                Ok(Signed::Signature(_)) => break signatures += 1,
                Err(_) => return signatures,
            }
        }
    }
}

fn run() {
    let r = Roles::new(2, 0, 1).unwrap();
    let mut world = World::import(Seeds::Fixed("wipe-stale"));
    let p = &mut world.parties;
    let (mut n, mut signatures, mut old) = (0, 0, 0);
    // Batches with fresh nonces and with old nonces alone, and signing on them.
    while signatures == 0 || old == 0 {
        n += 2;
        let mut plan = p[r.first].plan(r, 4);
        if plan.old.len() >= 2 {
            plan = p[r.first].plan(r, plan.old.len());
            old += 1;
        }
        batch(p, plan, n, usize::MAX);
        signatures += sign(p, r);
    }
    // Batches that stop before the commitment side, and within the proofs.
    for bodies in [2, 18] {
        n += 2;
        let plan = p[r.first].plan(r, 4);
        batch(p, plan, n, bodies);
    }
    drop(world);
    assert_eq!(found(), Vec::new(), "blocks by size and place");

    // The control: an empty Option that moves from the stack to the heap takes the mark along.
    drop(marked(|| Box::new(black_box(None::<[u64; 32]>))));
    assert_eq!(found().len(), 1);
    assert!(MOST.load(Relaxed) >= 128, "{} bytes of the mark", MOST.load(Relaxed));

    // A new party that moves to the heap has no unset room for a session or for a batch in work.
    let shares = common::imported(&mut Meter::new(3), Seeds::Fixed("wipe-stale")).1.unwrap();
    MOST.store(0, Relaxed);
    drop(marked(|| Box::new(Party::from_share(&shares[0]).unwrap())));
    assert_eq!(MOST.load(Relaxed), 0, "bytes of the mark in a party");

    // Nor has a new state of key generation for the roles that an import lacks, before round 0 or after it.
    let (mut pk, mut sk) = (vec![0; 1952], vec![0; 4032]);
    assert!(mldsa::sign::keygen(mldsa::Set::MlDsa65, &[1; 32], &mut pk, &mut sk));
    let list = [vec![0], vec![1], vec![2]];
    let dealt = keygen::split(&sk, &[2; 32], &list).unwrap();
    MOST.store(0, Relaxed);
    for rounds in 0..2 {
        let import = marked(|| Box::new(Listed::import(0, &dealt[0], &list, &[3; 32], &[4; 32], 0).unwrap()));
        let generate = marked(|| Box::new(Listed::new(0, r, &list, &[3; 32], &[4; 32], 0).unwrap()));
        for state in [import, generate] {
            if rounds == 1 {
                drop(marked(|| Box::new(state.round(&[]).unwrap())));
            }
        }
    }
    assert_eq!(MOST.load(Relaxed), 0, "bytes of the mark in a state of key generation");
}

#[test]
fn no_freed_block_holds_bytes_of_dead_frames() {
    std::thread::Builder::new().stack_size(64 << 20).spawn(run).unwrap().join().unwrap();
}
