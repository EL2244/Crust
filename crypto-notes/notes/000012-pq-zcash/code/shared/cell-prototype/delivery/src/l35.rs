//! Set L35: the constants of gauss.rs; TEXT fixes the byte layout.
pub use crate::table::{C1, C2}; use crate::table::tk;
pub const ID: u8 = 0x10 + L as u8; pub const L: usize = 5; pub const ETA: usize = 3; pub const BK: usize = 11; pub const BU: usize = 14; pub const BV: usize = 4;
pub const TEXT: &str = include_str!("l35.txt"); // the id hashes it
/// Known answers of the self-test: id and bulk.256, as c/reference.py computes them
const KNOWN: [&str; 2] = ["7fa136afc9d0e0b08523da6c9076baf6d688361ff2b7faeb0eb4be26323a7853", "64bc75e060496925f1d55caa4b105ff839e9ff1659d7f1581f7905f15d78e926"];
include!("gauss.rs"); pub type L35 = Gauss;
