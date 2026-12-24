//! The inner proofs of the recursive design: the history proof H and the service proof Sv
//! (notes/short-proofs/recursive-inner-proofs.md).
pub mod format;
pub mod prove;
pub mod relation;
pub mod table;
pub mod toy;
pub mod tree;
pub mod verify;

pub use format::{Format, Kind, Level};
pub use prove::{prove, prove_salted};
pub use table::{Port, Statement, Table};
pub use tree::{EpochTree, Quad, Read};
pub use verify::{columns, verify, Columns};
