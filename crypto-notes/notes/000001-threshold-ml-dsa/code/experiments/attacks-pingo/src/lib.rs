//! Attacks on Pingo and on its relatives, played against their crates. The plays stand in the folder tests, and this
//! library holds what they share.
#![forbid(unsafe_code)]

pub mod fit;
pub mod keys;
pub mod plain;

use mldsa::Poly;
pub use resets::NEVER;
pub use resets::algebra::{from_responses, from_signatures, inverse, minus};

/// Prints one line of the outcome of a play, which plays.sh or tools/variants.py compares with a stored output.
#[macro_export]
macro_rules! say {
    ($($x:tt)*) => { println!("\nplay: {}", format!($($x)*)) };
}

/// Whether s1 and the public key give a signature on [NEVER] that all stock verifiers accept.
pub fn forges(pk: &[u8], s1: &[Poly; 5]) -> bool {
    resets::algebra::forge(pk, s1).is_some_and(|f| harness::stock::verifies(pk, b"", NEVER, &f.sig))
}

/// Tests the outcome that a play has on the crates as built. Under tools/variants.py, which also runs the play with a
/// rule dropped, it tests nothing, and the printed lines are compared.
#[track_caller]
pub fn expect(outcome: bool) {
    assert!(outcome || std::env::var_os("PLAY_REPORT").is_some(), "the play has another outcome");
}

/// Runs a call on a thread of this name. The crates as built read no such name. A variant that strikes a value in one
/// process, or drops a rule at some parties alone, does so on threads with the name that it tests.
pub fn under<T: Send>(name: &str, call: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|s| {
        let thread = std::thread::Builder::new().name(name.into()).stack_size(16 << 20);
        thread.spawn_scoped(s, call).expect("a thread").join().expect("the call ends")
    })
}
