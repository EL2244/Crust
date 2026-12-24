//! One transient fault during key derivation. The core's source is compiled with a scalar permutation that flips a bit once.
extern crate alloc;

#[path = "../../core/src/lib.rs"]
#[allow(unused_attributes, unused_imports, dead_code)]
mod copy;
use sylvanite_core::params::DIGEST_BYTES;
use copy::*;

/// Takes the place of the core's module in the copy.
mod keccak {
    use crate::copy::keccak as real;
    pub use real::*;
    use std::cell::Cell;

    thread_local!(pub static CALLS: Cell<u64> = const { Cell::new(0) });
    thread_local!(pub static FLIP: Cell<u64> = const { Cell::new(u64::MAX) });

    pub fn f1600(a: &mut [u64; 25]) {
        real::f1600(a);
        a[0] ^= (CALLS.replace(CALLS.get() + 1) == FLIP.get()) as u64;
    }
}

fn with_fault<R>(at: u64, f: impl FnOnce() -> R) -> (R, u64) {
    keccak::CALLS.set(0);
    keccak::FLIP.set(at);
    (f(), keccak::CALLS.get())
}

#[test]
fn a_fault_in_either_run_is_caught() {
    use api::Server;
    use error::ApiError::Fault;
    let seed = [1; DIGEST_BYTES];
    let (once, n) = with_fault(u64::MAX, || Server::generate(2, &seed).unwrap());
    let (twice, m) = with_fault(u64::MAX, || Server::from_seed(2, &seed).unwrap());
    assert_eq!(once.1, twice.1);
    // One run takes m - n calls. Its first call derives the seed of attempt 0, its last the key id.
    let run = m - n;
    for at in [0, run - 1, run, 2 * run - 1] {
        assert_eq!(with_fault(at, || Server::from_seed(2, &seed).err()).0, Some(Fault), "call {at}");
    }
    for at in [0, run - 1] {
        assert_eq!(with_fault(at, || Server::from_seed_expecting(2, &seed, &once.0.key_ref()).err()).0, Some(Fault));
        assert_eq!(with_fault(at, || once.0.public_key().err()).0, Some(Fault));
    }
}
