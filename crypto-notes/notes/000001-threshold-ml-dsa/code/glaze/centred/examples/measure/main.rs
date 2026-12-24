//! The runs behind section 6 of proofs/glaze-centred.md, on the steering, the test
//! of a file and the samplers of the crate glaze and on the sweeps of this crate. The reports are in runs/.
//! cargo run --release -p glaze-centred --example measure -- MODE FOLDER [keys=1,2 rows=12,26 dev2=25000 threads=8]
//!
//! files    makes the files of 15 keys in FOLDER, and prints the values that (T1) to (T3) read (about 40 minutes of one core)
//! grid     the chance that the hints pass, by the widths, on centred and plain rows (30 minutes)
//! spread   the same at the widths of twelve rows on nine keys, with the sizes of offsets and low parts (10 minutes)
//! rate     counts of Rate (4 to 5 hours)
//! whole    whole signatures with no joint test (30 minutes)
//! times    processor times on one thread (15 minutes)
//!
//! Key number i has rho of 32 bytes i. The words keys=, rows= and dev2= keep a part of a run, with the same draws. All
//! values are test values, and the sweeps use floating point, so another machine may make other files.
mod files;
mod passes;
mod rate;
#[allow(dead_code)]
#[path = "../../src/reduce.rs"]
mod reduce;
mod times;
mod tools;
mod whole;

use glaze::params::Row;
use glaze_centred::{Alone, Job, Workers};
use tools::{Coins, Tails, kept, matrix, number, read, spread};

const N: usize = 256;
const DIM: usize = 2 * N;
const KEYS: [u8; 15] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16];
const REDUCED: &[u8] = include_bytes!("../../../../../specs/reference/glaze-centred-reduced.bin");

fn centred_rows() -> impl Iterator<Item = Row> {
    glaze::list::ROWS.into_iter().filter(|r| r.centred() && kept("rows", r.number as i64))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let folder = args.get(2).expect("a mode and a folder");
    match args[1].as_str() {
        "files" => files::run(folder),
        "grid" => passes::grid(folder),
        "spread" => passes::rows(folder),
        "rate" => rate::run(folder),
        "whole" => whole::run(folder),
        "times" => times::run(),
        _ => panic!("no such mode"),
    }
}
