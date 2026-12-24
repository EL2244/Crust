//! The run that ct.sh watches for branches, addresses and divisions that depend on a secret: a key on the plain engine,
//! and a small block with its online rounds on the plain engine and on the lattice engine.
#[path = "../tests/common/mod.rs"]
mod common;

use harness::Meter;
use harness::seed::Seeds;
use moulin_block::suite::Ten;
use moulin_unaided::engine::{Plain, long};

fn main() {
    let (mut meter, seeds) = (Meter::new(2), Seeds::Fixed("ct"));
    common::run::<Plain, Plain, Ten>(&mut meter, (2, 2), 1, seeds).expect("a block");
    common::run::<Plain, long::Lattice, Ten>(&mut meter, (2, 2), 1, seeds).expect("a block");
}
