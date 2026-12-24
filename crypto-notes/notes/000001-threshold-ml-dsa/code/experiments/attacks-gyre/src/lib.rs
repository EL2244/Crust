//! Attacks on Gyre with a coordinator, played against a copy of its crate in which single rules can be dropped.
//!
//! The root of this crate is the copy that the tables in rules make, and [variant] is the copy for the variant that
//! bears copied processes. With no switch on, the first copy sends the bytes of the crate (tests/same.rs).
#![forbid(unsafe_code)]

extern crate alloc;

include!(concat!(env!("OUT_DIR"), "/gyre/lib.rs"));

pub mod algebra;
pub mod bounds;
pub mod desk;
pub mod ideal;
pub mod outcome;
pub mod switch;
pub mod world;

/// The copy that the tables in the folder variant make, with the same world and desk.
#[allow(clippy::duplicate_mod)]
#[path = "."]
pub mod variant {
    include!(concat!(env!("OUT_DIR"), "/variant/lib.rs"));

    pub mod desk;
    pub mod world;
}
