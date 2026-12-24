//! Large buffers of plain data, and the memory that they take.
#![allow(unsafe_code)]
mod arena;
mod buf;
pub use buf::{Buf, Pod};
