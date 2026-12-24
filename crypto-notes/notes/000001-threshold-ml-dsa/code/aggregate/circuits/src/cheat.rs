//! The switches of a false prover, which makes the vectors that a verifier must refuse. They hold for the whole
//! process, so the caller runs one proof at a time, and none after a panic. Each build has its own.
use core::sync::atomic::AtomicU8;
use core::sync::atomic::AtomicUsize;
use core::sync::atomic::Ordering::SeqCst;

static SENT: AtomicUsize = AtomicUsize::new(0);
static CHANGED: AtomicUsize = AtomicUsize::new(usize::MAX);
static LEFT_OUT: AtomicU8 = AtomicU8::new(0);

/// Starts the count of sent words again. The word with this number leaves with its lowest bit changed, and the
/// prover goes on with its true values.
pub fn change_word(number: Option<usize>) {
    SENT.store(0, SeqCst);
    CHANGED.store(number.unwrap_or(usize::MAX), SeqCst)
}
/// The count of words sent since change_word. Hints do not count.
pub fn sent() -> usize {
    SENT.load(SeqCst)
}
pub(crate) fn word(x: u64) -> u64 {
    x ^ u64::from(SENT.fetch_add(1, SeqCst) == CHANGED.load(SeqCst))
}

/// A rule that a circuit can leave out.
#[derive(Clone, Copy)]
pub enum Rule {
    /// The fold takes the first claim.
    FirstClaim = 1,
    /// A join adds disjoint bitmaps.
    Disjoint = 2,
}
/// Runs f, in which circuits are recorded and run without the rule.
pub fn without<T>(rule: Rule, f: impl FnOnce() -> T) -> T {
    LEFT_OUT.store(rule as u8, SeqCst);
    let made = f();
    LEFT_OUT.store(0, SeqCst);
    made
}
#[cfg(all(feature = "wide", not(feature = "small")))]
pub(crate) fn left_out(rule: Rule) -> bool {
    LEFT_OUT.load(SeqCst) == rule as u8
}
