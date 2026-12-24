//! The run that ct.sh watches on the lattice engine beyond key generation (CT_EXAMPLE=ct_lattice): a resharing and a
//! batch of four, with the online rounds on each attempt. The key comes from the plain engine, which saves time.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{STANDARD, batch, keygen, lucky, reshare, sign};
use harness::Meter;
use harness::seed::Seeds;
use moulin_unaided::Crs;
use moulin_unaided::engine::{Lattice, Plain};

fn main() {
    let (mut meter, mut crs, seeds) = (Meter::new(4), Crs::new(), Seeds::Fixed("ct"));
    let old = lucky(|n| keygen::<Plain>(&mut meter, &mut crs, (2, 2), STANDARD, seeds, n)).expect("a key");
    let new = lucky(|n| reshare::<Lattice>(&mut meter, &mut crs, &old, &[1, 2], (2, 2), seeds, n))
        .expect("new shares");
    let mut ready =
        lucky(|n| batch::<Lattice>(&mut meter, &mut crs, &new, &[1, 2], 4, seeds, n)).expect("a batch");
    for number in ready.coordinator.left() {
        sign(&mut meter, &mut ready, &[number], b"message").expect("four rounds");
    }
}
