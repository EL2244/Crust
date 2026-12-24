//! The argument at 192 bits.
use glaze_joined::form::{Layout, NARROW};

const L: Layout = NARROW;

/// The cases of this crate alone, and those of the tossed form, which has this level alone.
macro_rules! more {
    () => {
        #[path = "alone.rs"]
        mod alone;
        #[path = "tossed.rs"]
        mod tossed;
    };
}

#[path = "cases/argument.rs"]
mod cases;
