//! A second form of the node, with these rules among others: `ahead < slots`, no `NONE` in a batch,
//! five runs at least, one held Reveal for each run, no call of the window before after a job of the running one.
#![allow(dead_code, unused_imports, clippy::too_many_arguments)]

pub mod card;
mod engine;
mod ext;
mod keeper;
mod lead;
mod member;
pub mod mocks;
pub mod nilas;
mod node;
pub mod signer;
mod view;
pub mod wire;

pub use engine::{Done, Scheme, Work};
pub use node::Node;
pub use view::{Config, Out, Ranges, Rooting, least_signers};
