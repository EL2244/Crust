//! The run that ct.sh watches on the engine with carries (CT_EXAMPLE=ct_carries CT_FEATURES=carries): a key
//! generation of three parties, whose pairs have opened and hidden slots.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{STANDARD, keygen, lucky};
use harness::Meter;
use harness::seed::Seeds;
use moulin_unaided::Crs;
use moulin_unaided::engine::Carried;

fn main() {
    let (mut meter, mut crs, seeds) = (Meter::new(3), Crs::new(), Seeds::Fixed("ct"));
    lucky(|n| keygen::<Carried>(&mut meter, &mut crs, (2, 3), STANDARD, seeds, n)).expect("a key");
}
