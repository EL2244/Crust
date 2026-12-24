//! Samplers on a stream. They are defined in hash.rs, beside the streams that they read, since their rejection loops
//! end only with probability one; this module names them for the rest of the crate and for crates that use it.
pub use crate::hash::{below, below_q, range, small, uniform};
