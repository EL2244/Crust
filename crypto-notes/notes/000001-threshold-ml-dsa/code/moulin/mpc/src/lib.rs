//! The multi-party computation under unaided Moulin, for any design with up to T - 1 corrupt parties and a corrupt
//! coordinator: channels with echoes, tosses and shares of zero, an engine that gives random values and their products
//! mod P, programs on these values with one final check of all openings, and one-time MACs on what the check leaves.
//! Sessions are state machines from bytes to bytes.
#![forbid(unsafe_code)]
#![allow(clippy::manual_div_ceil)]

#[cfg(feature = "carries")]
pub mod carries;
pub mod channel;
pub mod check;
pub mod coins;
pub mod commitment;
pub mod crs;
pub mod engine;
pub mod error;
pub mod gadgets;
pub mod gather;
pub mod hash;
pub mod labels;
pub mod layout;
pub mod mac;
pub mod maps;
pub mod pads;
pub mod parties;
pub mod prep;
pub mod program;
#[doc(hidden)]
pub mod ring;
pub mod rounds;
pub mod session;
pub mod task;
#[cfg(any(test, feature = "testing"))]
pub mod testing;
pub mod toss;
pub mod wire;

/// The first value, or the second if the engine multiplies by carries. A design names its tasks in this way, so that
/// sessions of the two kinds stay apart.
#[cfg(not(feature = "carries"))]
#[macro_export]
macro_rules! by_engine {
    ($engine:ty, $masked:expr, $carried:expr) => {
        $masked
    };
}

/// The first value, or the second if the engine multiplies by carries. A design names its tasks in this way, so that
/// sessions of the two kinds stay apart.
#[cfg(feature = "carries")]
#[macro_export]
macro_rules! by_engine {
    ($engine:ty, $masked:expr, $carried:expr) => {
        if <$engine as $crate::engine::Engine>::CARRIES { $carried } else { $masked }
    };
}

/// The state before round 1, for a design whose tasks name the way to multiply.
#[cfg(not(feature = "carries"))]
#[macro_export]
macro_rules! named_prep {
    ($layout:expr) => {
        $crate::prep::Prep::new($layout)
    };
}

/// The state before round 1, for a design whose tasks name the way to multiply.
#[cfg(feature = "carries")]
#[macro_export]
macro_rules! named_prep {
    ($layout:expr) => {
        $crate::prep::Prep::named($layout)
    };
}

/// The state before round 1, for a design on the long caps.
#[cfg(not(lean))]
#[macro_export]
macro_rules! long_prep {
    ($layout:expr) => {
        $crate::prep::Prep::long($layout)
    };
}

/// The translation to Lean reads new, which has the same body.
#[cfg(lean)]
#[macro_export]
macro_rules! long_prep {
    ($layout:expr) => {
        $crate::prep::Prep::new($layout)
    };
}

use error::{Abort, check};
use moulin_core::{field, secret};
