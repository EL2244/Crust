//! Responses that a fault keeps back, and inputs that Blind refuses late, are zero when they are freed.
extern crate alloc;

#[path = "../../core/src/lib.rs"]
#[allow(unused)]
mod copy;
use copy::*;
use error::ApiError;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use sylvanite_core::params::DIGEST_BYTES;

type Fault = fn(&mut [u64; 25]);
thread_local!(static CALLS: Cell<u64> = const { Cell::new(0) });
thread_local!(static FAULT: Cell<Option<(u64, Fault)>> = const { Cell::new(None) });
thread_local!(static STUCK: Cell<bool> = const { Cell::new(false) });
thread_local!(static WORD: Cell<*mut u64> = const { Cell::new(std::ptr::null_mut()) });
thread_local!(static NEEDLE: Cell<&'static [u8]> = const { Cell::new(&[]) });
thread_local!(static SEEN: Cell<usize> = const { Cell::new(0) });

/// Takes the place of the core's module in the copy.
mod keccak {
    use crate::copy::keccak as real;
    use crate::{CALLS, FAULT, STUCK};
    pub use real::*;

    pub fn f1600(a: &mut [u64; 25]) {
        real::f1600(a);
        let n = CALLS.replace(CALLS.get() + 1);
        if let Some((_, f)) = FAULT.get().filter(|x| x.0 == n) {
            f(a)
        }
    }

    pub fn f1600x4(a: &mut [X4; 25]) {
        if STUCK.get() { *a = [[0; 4]; 25] } else { real::f1600x4(a) }
    }
}

struct Spy;
unsafe impl GlobalAlloc for Spy {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(l) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        let (block, x) = (unsafe { std::slice::from_raw_parts(p, l.size()) }, NEEDLE.get());
        let near = block.len() >= x.len() && x.iter().zip(block).filter(|(a, b)| a != b).count() <= 1;
        SEEN.set(SEEN.get() + (near && !x.is_empty()) as usize);
        unsafe { System.dealloc(p, l) }
    }
}
#[global_allocator]
static A: Spy = Spy;

/// The error of `f`, and the number of freed blocks that start with `x`, but for one byte.
fn freed<T>(x: &[u8], fault: Option<(u64, Fault)>, f: impl FnOnce() -> Result<T, ApiError>) -> (Option<ApiError>, usize) {
    (CALLS.set(0), FAULT.set(fault), SEEN.set(0), NEEDLE.set(x.to_vec().leak()));
    let e = f().err();
    (FAULT.set(None), NEEDLE.set(&[]));
    (e, SEEN.get())
}

#[test]
fn erased_before_free() {
    let (mut server, pk) = api::Server::generate(3, &[1; DIGEST_BYTES]).unwrap();
    let key = api::PublicKey::validate_any(3, &pk).unwrap();
    let input: Vec<u8> = (0..40).map(|i| (i * 53 + 7) as u8).collect();
    let blind = || key.blind(vec![input.clone()], b"", &[2; DIGEST_BYTES]);
    let request = blind().unwrap().0;
    WORD.set(server.second.as_mut_ptr());
    let answer = || server.blind_evaluate(&request, b"");
    let response = answer().unwrap();
    assert!(freed(&response, None, answer).1 > 0, "a response that is returned is seen");
    // The last call gives the check value of the second computation.
    let last = CALLS.get() - 1;
    assert_eq!(freed(&response, Some((last, |a| a[0] ^= 1)), answer), (Some(ApiError::Fault), 0));
    assert_eq!(freed(&response, Some((last, |_| unsafe { *WORD.get() ^= 1 })), answer), (Some(ApiError::Fault), 0));
    // The first call gives the point of the input.
    assert_eq!(freed(&input, Some((0, |a| *a = [0; 25])), blind), (Some(ApiError::InvalidInput), 0));
    STUCK.set(true);
    assert_eq!(freed(&input, None, blind), (Some(ApiError::Blind), 0));
}
