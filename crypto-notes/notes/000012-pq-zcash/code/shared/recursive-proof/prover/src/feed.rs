//! Wired challenges, for tests. With the feature feed, a function can take the place of the transcripts' hash, and the
//! prover can be told to go past its stops. Without the feature nothing here has any effect.
use std::cell::{Cell, RefCell};

/// Output block i of step n of a keyed transcript, a proof's or (with the flag set) a fold's. None leaves it to the hash.
pub type Feed = Box<dyn Fn(bool, usize, u64) -> Option<[u64; 8]>>;
thread_local! {
    static FEED: RefCell<Option<Feed>> = const { RefCell::new(None) };
    static GO_ON: Cell<bool> = const { Cell::new(false) };
}
/// Sets both, for this thread.
pub fn set(f: Option<Feed>, go_on: bool) {
    assert!(cfg!(feature = "feed"));
    FEED.set(f);
    GO_ON.set(go_on);
}
#[inline(always)]
pub fn fed(fold: bool, step: usize, block: u64) -> Option<[u64; 8]> {
    if cfg!(feature = "feed") {
        FEED.with_borrow(|f| f.as_ref().and_then(|f| f(fold, step, block)))
    } else {
        None
    }
}
#[inline(always)]
pub fn goes_on() -> bool {
    cfg!(feature = "feed") && GO_ON.get()
}
