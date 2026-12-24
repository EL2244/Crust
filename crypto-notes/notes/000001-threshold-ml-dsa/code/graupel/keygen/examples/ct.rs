//! One run for the check of secrets (code/ct.sh): a key generation of 2 of 2 on the plain engine. The harness marks
//! each party's seeds secret and opens each message that a party sends. The trial block reads no secret and is left out.
#[path = "../tests/common/mod.rs"]
mod common;

use graupel_keygen::engine::Plain;
use harness::Meter;
use harness::seed::Seeds;

fn main() {
    let (mut meter, seeds) = (Meter::new(2), Seeds::Fixed("vectors"));
    let key = common::run_part::<Plain>(&mut meter, 0..usize::MAX, (2, 2), seeds, None, &mut |_, _, _| ());
    let key = key.expect("no refusal").expect("a key");
    println!("{} shares", key.shares.len());
}
