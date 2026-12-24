//! The engine for large groups: shared bits, values modulo 2^17 and 2^64 and residues modulo q for up to 200 holders, from
//! words that the parties deal on pair keys (specs/large-engine.md).
//!
//! A program takes the factors of its own lifts from calls that test their weight.
//!
//! ~~~compile_fail,E0616
//! fn read(lift: large_engine::program::Lifted) {
//!     let _ = lift.factors;
//! }
//! ~~~
#![forbid(unsafe_code)]

pub mod base;
mod check;
mod ext;
pub mod groups;
mod huge;
pub mod keys;
pub mod list;
mod macs;
mod places;
pub mod points;
mod poly;
pub mod program;
pub mod relay;
pub mod rule;
pub mod run;
pub mod setup;
mod supply;
mod text;
mod wedge;

pub use seed_engine::Abort;
pub use seed_engine::hash;
