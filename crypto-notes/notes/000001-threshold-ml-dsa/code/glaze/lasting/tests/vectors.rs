//! Test vectors, one file for each part. WRITE_VECTORS=1 writes the files anew.
#[path = "vectors/arithmetic.rs"]
mod arithmetic;
#[path = "vectors/coins.rs"]
mod coins;
#[path = "vectors/columns.rs"]
mod column_lines;
#[path = "vectors/relation.rs"]
mod relation;
#[path = "vectors/session.rs"]
mod session;
#[path = "vectors/setup.rs"]
mod setup;
#[path = "vectors/signing.rs"]
mod signing;
#[path = "vectors/transfers.rs"]
mod transfers;
// The files of the set-up that are read by path name these modules at the root.
use glaze_lasting::{code, columns, draws, error, lanes, pairs, params, trees, zq};
