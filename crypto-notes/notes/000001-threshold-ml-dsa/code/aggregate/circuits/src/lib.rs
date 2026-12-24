//! The circuits of the aggregates and the parameters of their proofs: what the pinned tables and keys are
//! built from.
//!
//! One source has five builds, chosen by features. The README lists them.
#![allow(unsafe_code)]
#[cfg(any(
    all(feature = "module", any(not(feature = "wide"), feature = "small")),
    all(feature = "gf128", any(not(feature = "small"), feature = "wide")),
    all(feature = "small", not(any(feature = "wide", feature = "gf128")))
))]
compile_error!("the builds are: wide with module, wide, small with wide, small with gf128, and no feature");
#[cfg(not(feature = "small"))]
pub mod boolean;
#[cfg(feature = "cheat")]
pub mod cheat;
pub mod det;
#[cfg(not(feature = "small"))]
#[cfg(feature = "wide")]
pub mod forms;
#[cfg(not(feature = "small"))]
pub mod lattice;
pub mod outer;
