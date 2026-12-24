//! Unaided Moulin: any T of N parties sign under one stock ML-DSA-65 key, with up to T - 1 parties and the coordinator
//! corrupt. Parties and the coordinator are state machines from bytes to bytes, and the caller carries the messages,
//! keeps the shares and gives a fresh secret seed to each session.
#![forbid(unsafe_code)]
#![allow(clippy::manual_div_ceil)]

/// A call that trusts its indices. It is written pub(crate), and the feature internals opens it to the crates built on
/// this one.
macro_rules! inner {
    ($(#[$doc:meta])* $open:ident $within:tt $($call:tt)*) => {
        #[cfg(feature = "internals")]
        #[doc(hidden)]
        $(#[$doc])*
        $open $($call)*

        #[cfg(not(feature = "internals"))]
        $(#[$doc])*
        $open $within $($call)*
    };
}

// The names below are macros, since the build without carries must expand to the text that is translated.

/// The first part of a task whose engine multiplies by carries.
#[allow(unused_macros)]
macro_rules! carried {
    () => {
        *b"moulin-c"
    };
}

/// The name in a task, which tells the two ways to multiply apart.
macro_rules! design {
    ($engine:ty) => {
        moulin_mpc::by_engine!($engine, NAME, carried!())
    };
}

/// A task of this crate, under that name.
macro_rules! named {
    ($engine:ty, $task:expr) => {
        moulin_mpc::by_engine!($engine, $task, {
            let mut task = $task;
            task.design = carried!();
            task
        })
    };
}

/// C1 in a resharing, under that name. The second arm repeats reshare::admit, and a change there belongs here too.
macro_rules! admitted {
    ($engine:ty, $old:expr, $key:expr, $new:expr, $bytes:expr) => {
        moulin_mpc::by_engine!($engine, admit($old, $key, $new, $bytes)?, {
            let signers = crate::task::Task::admit(carried!(), $bytes)?.signers;
            let mut task = crate::reshare::task_of($old, $key, &signers, $new)?;
            task.design = carried!();
            task.is($bytes)?;
            task
        })
    };
}

#[doc(hidden)]
pub mod batch;
#[doc(hidden)]
pub mod binding;
#[doc(hidden)]
pub mod classes;
#[doc(hidden)]
pub mod committee;
#[doc(hidden)]
pub mod convert;
#[doc(hidden)]
pub mod deal;
#[doc(hidden)]
pub mod ext;
mod field;
mod fips;
#[doc(hidden)]
pub mod keygen;
#[doc(hidden)]
pub mod labels;
#[doc(hidden)]
pub mod load;
#[doc(hidden)]
pub mod online;
#[doc(hidden)]
pub mod placement;
#[doc(hidden)]
pub mod prepare;
#[doc(hidden)]
pub mod reshare;
#[doc(hidden)]
pub mod rounds;
#[doc(hidden)]
pub mod secret;
#[doc(hidden)]
pub mod share;
#[cfg(test)]
mod shared;
#[doc(hidden)]
pub mod sign;
// Some of its helpers serve the unit tests alone, and the vectors use the rest.
#[cfg(any(test, feature = "vectors"))]
#[allow(dead_code)]
mod testing;
#[cfg(feature = "vectors")]
#[doc(hidden)]
pub mod vectors;

use moulin_mpc::{
    channel, check, coins, crs, error, gadgets, hash, layout, mac, maps, pads, parties, prep, program,
    session, task, toss, wire,
};

pub use batch::Batch;
pub use committee::{Committee, Identity};
pub use crs::Crs;
pub use error::Abort;
pub use keygen::Keygen;
#[cfg(feature = "carries")]
pub use labels::CARRIED;
pub use labels::NAME;
pub use moulin_mpc::engine;
pub use prepare::Prepare;
pub use reshare::Reshare;
pub use reshare::join::Join;
pub use secret::Secret;
pub use session::{Coordinator, Party, Replies, Session, Step, Turn};
pub use share::{Consent, GroupKey, Mark, Share};
pub use sign::{Prepared, Signing, formatted, framed};
pub use task::{Kind, Task};

use error::check;
