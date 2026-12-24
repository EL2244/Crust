//! Attacks on helped Gyre, played against the crate gyre-helped at the sizes of ML-DSA-65, unless a play says otherwise.
//!
//! The plays are the files in tests. This library holds what they share: the dealer and the whole run of
//! gyre-helped's own tests, keys and batches, the reading of a lock, linear algebra over F_q, and the judge.
#![forbid(unsafe_code)]

pub mod algebra;
#[allow(missing_docs)]
#[path = "../../../gyre-helped/tests/common/mod.rs"]
pub mod dealer;
pub mod judge;
pub mod lock;
#[allow(missing_docs)]
#[path = "../../../gyre-helped/tests/support/run.rs"]
pub mod run;
pub mod world;
