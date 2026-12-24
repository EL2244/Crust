//! The provers of the aggregates, whose proofs a verifier checks, and the writer of the verifier's tables.
//!
//! One source has five builds, chosen by features. The README lists them.
#![allow(unsafe_code)]
#[cfg(not(target_pointer_width = "64"))]
compile_error!("the provers need a 64-bit target");
// This sees profiles and flags. A program's last crate can still ask for aborts by itself, and must not.
#[cfg(panic = "abort")]
compile_error!("the provers and their checks turn panics into errors, so panics must unwind");
pub use circuits::det;
#[cfg(not(feature = "small"))]
#[cfg(feature = "wide")]
pub mod api;
#[cfg(not(feature = "small"))]
pub mod boolean;
#[cfg(not(feature = "small"))]
#[cfg(feature = "wide")]
pub mod forms;
#[cfg(not(feature = "small"))]
pub mod lattice;
pub mod outer;

/// Whether the provers of inner and flat proofs stop at a false statement, which they always do outside tests.
#[cfg(all(not(test), not(feature = "small")))]
#[inline(always)]
pub(crate) const fn honest() -> bool {
    true
}
/// The switch of the tests that run a cheating prover.
#[cfg(all(test, not(feature = "small")))]
pub(crate) static CHEATING: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);
/// Held by the tests that set the switch, and by those that need it off.
#[cfg(all(test, feature = "wide", not(feature = "small")))]
pub(crate) static SWITCH: std::sync::Mutex<()> = std::sync::Mutex::new(());
#[cfg(all(test, not(feature = "small")))]
pub(crate) fn honest() -> bool {
    !CHEATING.load(core::sync::atomic::Ordering::Relaxed)
}
/// A false step after which a prover in a test goes on as if it were true.
#[cfg(test)]
#[derive(Clone, Copy, PartialEq)]
#[allow(dead_code, reason = "some builds tell no lie")]
pub(crate) enum Lie {
    None,
    /// The word at this place of an inner proof's rounds is changed before it is absorbed.
    Word(usize),
    /// The bitmap names this index too.
    Index(usize),
    /// The last round of the opening of a middle proof, or of an outer proof near category 3, is false.
    LastRound,
    /// The plan of the whole stack holds table 0 alone.
    Plan,
    /// With no hint or one below this place, SampleInBall counts as missing its cut in the spare slots.
    Miss(usize),
}
#[cfg(test)]
thread_local! {
    /// The lie of the provers that run on this thread.
    pub(crate) static LIE: core::cell::Cell<Lie> = const { core::cell::Cell::new(Lie::None) };
}
