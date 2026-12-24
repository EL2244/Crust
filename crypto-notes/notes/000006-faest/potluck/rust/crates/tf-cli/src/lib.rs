//! The parts of the `tfaest` binary: one process acts as one party.
//!
//! This is an example deployment. It picks channels, a backend, a store and a rule against reuse, and
//! the other crates know nothing of these choices.

pub mod backend;
pub mod commands;
mod home;
pub mod lifecycle;
pub mod options;
mod report;
mod reuse;
pub mod service;
mod store;

pub use backend::Backend;

/// The result of a command; errors are only ever shown to the operator.
pub type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[cfg(test)]
mod sync_tests;
