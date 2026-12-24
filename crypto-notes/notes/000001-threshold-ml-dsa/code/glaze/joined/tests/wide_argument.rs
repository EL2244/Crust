//! The argument at 228 bits.
use glaze_joined::form::{Layout, WIDE};

const L: Layout = WIDE;

macro_rules! more {
    () => {
        #[path = "alone.rs"]
        mod alone;
    };
}

#[path = "cases/argument.rs"]
mod cases;
