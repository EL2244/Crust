//! Key pairs that are computed but not returned are zero when they are freed, also after a fault.
extern crate alloc;

#[path = "../../core/src/lib.rs"]
#[allow(unused)]
mod copy;
use sylvanite_core::params::{DIGEST_BYTES, REF_LEN, SK_BYTES};
use copy::*;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

thread_local!(static CALLS: Cell<u64> = const { Cell::new(0) });
thread_local!(static FLIP: Cell<u64> = const { Cell::new(u64::MAX) });
thread_local!(static NEEDLE: Cell<Option<(&'static [u8], &'static [u8])>> = const { Cell::new(None) });
thread_local!(static SEEN: Cell<usize> = const { Cell::new(0) });

/// Takes the place of the core's module in the copy.
mod keccak {
    use crate::copy::keccak as real;
    use crate::{CALLS, FLIP};
    pub use real::*;

    pub fn f1600(a: &mut [u64; 25]) {
        real::f1600(a);
        a[0] ^= (CALLS.replace(CALLS.get() + 1) == FLIP.get()) as u64;
    }
}

struct Spy;
unsafe impl GlobalAlloc for Spy {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(l) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        let block = unsafe { std::slice::from_raw_parts(p, l.size()) };
        // The faults below change sk in its last digest. Buffers that sk outgrew are shorter than sk.
        if let Some((pk, sk)) = NEEDLE.get() {
            SEEN.set(SEEN.get() + (block.starts_with(pk) || block.len() >= sk.len() && block.starts_with(&sk[..SK_BYTES - DIGEST_BYTES])) as usize);
        }
        unsafe { System.dealloc(p, l) }
    }
}
#[global_allocator]
static A: Spy = Spy;

/// The number of blocks that begin with pk or sk when `f` frees them, with a fault in hash call `at`.
fn freed(at: u64, f: impl FnOnce()) -> usize {
    (CALLS.set(0), FLIP.set(at), SEEN.set(0));
    f();
    FLIP.set(u64::MAX);
    SEEN.get()
}

#[test]
fn erased_before_free() {
    use api::Server;
    use std::mem::forget;
    let (seed, none) = ([1; DIGEST_BYTES], u64::MAX);
    let (server, pk) = Server::generate(2, &seed).unwrap();
    let (loaded, sk) = (CALLS.get(), server.to_bytes());
    assert_eq!(sk[2 + DIGEST_BYTES], 0, "choose a seed whose first attempt succeeds, for speed");
    NEEDLE.set(Some((pk.leak(), sk.clone().leak())));
    assert_eq!(freed(none, || drop(std::hint::black_box(sk))), 1);
    assert_eq!(freed(none, || forget(Server::from_seed(2, &seed))), 0);
    // One run of key generation; its last call gives the key id, the end of sk.
    let run = CALLS.get() - loaded;
    let fails = |r: Option<error::ApiError>| assert_eq!(r, Some(error::ApiError::Fault));
    assert_eq!(freed(none, || forget(server.public_key())), 0);
    assert_eq!(freed(run - 1, || fails(Server::from_seed(2, &seed).err())), 0);
    assert_eq!(freed(run - 1, || fails(Server::generate(2, &seed).err())), 0);
    assert_eq!(freed(run - 1, || fails(server.public_key().err())), 0);
    assert_eq!(freed(none, || fails(Server::from_seed_expecting(2, &seed, &[2; REF_LEN]).err())), 0);
}
