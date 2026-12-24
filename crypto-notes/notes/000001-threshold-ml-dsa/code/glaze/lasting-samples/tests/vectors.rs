//! Test vectors, one file for each part. WRITE_VECTORS=1 writes the files anew.
#[path = "vectors/arithmetic.rs"]
mod arithmetic;
#[path = "vectors/relation.rs"]
mod relation;
#[path = "vectors/samples.rs"]
mod sample_lines;
#[path = "vectors/setup.rs"]
mod setup;
// The files of the set-up that are read by path name these modules at the root.
#[allow(dead_code)]
#[path = "../src/wide.rs"]
mod wide;
use glaze_lasting_samples::{draws, error, inner, lanes, pairs, params, samples, trees, zq};
