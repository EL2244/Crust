//! Attest withholds a signature that a fault struck, so no freed block may keep it.
#![allow(unsafe_code)]
#[allow(dead_code)]
mod common;

use harness::Meter;
use harness::seed::Seeds;
use rime::{Abort, ClearCoordinator, ClearGroup, Suite};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

/// Bytes of a signature and of a secret key of ML-DSA-87.
const SIGNATURE: usize = 4627;
const SECRET: usize = 4896;
thread_local! {
    /// Whether the next signature is struck, and the newest live block of a signature's size.
    static STRIKE: Cell<(bool, usize)> = const { Cell::new((false, 0)) };
    /// The blocks of a signature's size that this thread freed unwiped.
    static LEFT: Cell<usize> = const { Cell::new(0) };
}

/// An allocator that counts freed signatures, and flips a bit of a signature when the key that made it is freed.
struct Striking;
unsafe impl GlobalAlloc for Striking {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let at = unsafe { System.alloc_zeroed(layout) };
        if layout.size() == SIGNATURE {
            STRIKE.set((STRIKE.get().0, at.expose_provenance()));
        }
        at
    }
    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        let (armed, live) = STRIKE.get();
        if layout.size() == SECRET && armed && live != 0 {
            let sig = std::ptr::with_exposed_provenance_mut::<u8>(live);
            unsafe { sig.write_volatile(sig.read_volatile() ^ 1) };
            STRIKE.set((false, live));
        }
        if layout.size() == SIGNATURE {
            let block = unsafe { std::slice::from_raw_parts(at, SIGNATURE) };
            LEFT.set(LEFT.get() + usize::from(block.iter().any(|&b| b != 0)));
            STRIKE.set((armed, 0));
        }
        unsafe { System.dealloc(at, layout) }
    }
}
#[global_allocator]
static HEAP: Striking = Striking;

#[test]
fn a_withheld_signature_is_wiped() {
    let seeds = Seeds::Fixed("freed attest");
    let (data, p) = common::keygen(&mut Meter::new(3), Suite::Clear65, false, 2, 3, seeds).unwrap();
    let c = ClearGroup::new(&p[0].description, &data).unwrap();
    let (one, two, gid) = (p[0].clear.as_ref().unwrap(), p[1].clear.as_ref().unwrap(), c.group().gid());
    for fault in [true, false] {
        let mut s = ClearCoordinator::new(&c, &[1, 2, 3]).unwrap();
        let q = s.offer(&c, 0, &[[7; 32], [8; 32]]).unwrap();
        let ((o1, h1), (o2, h2)) = (one.offer(&q[0], &[1; 48]).unwrap(), two.offer(&q[1], &[2; 48]).unwrap());
        let (hd, q) = (h1[64..].to_vec(), s.begin(&c, &[h1, h2], &[[1; 32], [2; 32]], 0).unwrap());
        let (a, b) = (one.commit(o1, &q[0], &[3; 48]).unwrap(), two.commit(o2, &q[1], &[4; 48]).unwrap());
        s.committed(&c, &[a.2, b.2]).unwrap();
        let q = s.reveal(&c, b"", b"m", &[5; 32]).unwrap();
        let state = one.reveal(one.read_reveal(a.0, &q[0]).unwrap(), gid, 3, b"", b"m").unwrap().0;
        let request = [&hd[..], &[2, 0, 4]].concat();
        STRIKE.set((fault, 0));
        LEFT.set(0);
        let end = one.attest(state.close(), &request, &[6; 32]).err();
        assert_eq!((end, STRIKE.get().0), (fault.then_some(Abort::Nobody), false));
        assert_eq!(LEFT.get(), 0, "signatures in freed blocks");
    }
    // The allocator sees such a block.
    drop(one.acknowledge(&[6; 32]).unwrap());
    assert_eq!(LEFT.get(), 1);
}
