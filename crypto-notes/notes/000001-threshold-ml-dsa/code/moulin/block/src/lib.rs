//! Unaided Moulin with one block of attempts per session (specs/moulin-block.md): a batch of kind 5, whose 238 nonces
//! share their secret signs along lines. Key generation, resharing and the online rounds are those of moulin-unaided.
#![forbid(unsafe_code)]

mod block;
#[cfg(doctest)]
mod builds;
mod maps;
mod placement;
mod program;
pub mod suite;
mod tables;
mod task;
#[cfg(feature = "vectors")]
#[doc(hidden)]
pub mod vectors;

pub use block::Block;
pub use moulin_unaided::committee::{BLOCKS, WIDE_BLOCKS};
pub use suite::{Eighteen, Suite};
pub use tables::Tables;
pub use task::admit as read_task;
