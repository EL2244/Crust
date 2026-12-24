//! The run for ct.sh: the runs of the demo, and both dealers.

#[path = "../tests/common/mod.rs"]
mod common;

use harness::Meter;
use harness::seed::Seeds;
use yardsticks::bls::{self, MinSig};
use yardsticks::frost;

fn main() {
    common::frost(&mut Meter::new(3), 2, 3, 1, Seeds::Fresh).unwrap();
    common::bls_threshold::<MinSig>(&mut Meter::new(3), 2, 3, 1, Seeds::Fresh).unwrap();
    common::bls_aggregate::<MinSig>(&mut Meter::new(3), 2, 3, 1, Seeds::Fresh).unwrap();
    common::list(&mut Meter::new(3), 2, 3, 1, Seeds::Fresh).unwrap();
    frost::deal(&Seeds::Fresh.get("dealer", 0, 0), 2, 3).unwrap();
    bls::deal::<MinSig>(&Seeds::Fresh.get("dealer", 1, 0), 2, 3).unwrap();
}
