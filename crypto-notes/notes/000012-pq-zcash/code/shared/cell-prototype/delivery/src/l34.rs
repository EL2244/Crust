//! Set L34: the constants of gauss.rs; TEXT fixes the byte layout.
pub use crate::table::{C1, C2}; use crate::table::tk;
pub const ID: u8 = 0x10 + L as u8; pub const L: usize = 4; pub const ETA: usize = 2; pub const BK: usize = 11; pub const BU: usize = 14; pub const BV: usize = 4;
pub const TEXT: &str = include_str!("l34.txt"); // the id hashes it
/// Known answers of the self-test: id and bulk.256, as c/reference.py computes them
const KNOWN: [&str; 2] = ["215ef2abbadef5c9a57a1081211c62f03f66b2655d3cb20a3a970b114c4edf91", "d3862e7281c9aed7fd89d11fa75d25439d62a033af74a273790abaf4f2f459c2"];
include!("gauss.rs"); pub type L34 = Gauss;
