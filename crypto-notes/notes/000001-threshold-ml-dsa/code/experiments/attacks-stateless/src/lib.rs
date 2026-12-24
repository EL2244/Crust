//! Attacks on the stateless signer for four parties, played against the crate nunatak-stateless.
//!
//! Each file of tests/ holds plays. A play on the crate as built expects the outcome that it names. Each file of
//! variants/ drops one rule, or adds one fault, in a copy of the crate, and tools/variants.py runs the same play there.
#![forbid(unsafe_code)]

pub mod algebra;
pub mod bits;
pub mod cheater;
pub mod committee;
pub mod fault;
pub mod hosts;
pub mod meanwhile;
pub mod session;
pub mod steps;
pub mod windows;

/// The message that no party approves.
pub const NEVER: &[u8] = b"never approved";

/// Prints the outcome of a play. On the crate as built it must be the expected one. Under PLAY_REPORT nothing is
/// expected, since tools/variants.py compares the printed lines.
#[track_caller]
pub fn report(play: &str, outcome: &str, as_built: &str) {
    println!("play: {play} | {outcome}");
    if std::env::var_os("PLAY_REPORT").is_none() {
        assert_eq!(outcome, as_built, "{play}");
    }
}

/// Runs a play on a large stack, since decoded keys are large.
pub fn roomy<T: Send>(play: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|scope| {
        let thread = std::thread::Builder::new().stack_size(256 << 20).spawn_scoped(scope, play);
        thread.expect("a thread").join().expect("the play ends")
    })
}
