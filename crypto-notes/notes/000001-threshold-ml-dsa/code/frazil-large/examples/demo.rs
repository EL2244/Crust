//! Thirteen holders make pair keys and a key with no dealer, and changing sets of nine sign under the stock verifiers.
#[path = "../tests/common/mod.rs"]
mod common;

use common::World;
use frazil_large::profile::Profile;
use harness::meter::Phase::Online;
use harness::{Meter, seed::Seeds};

fn main() {
    let (p, mut m) = (Profile::row(9, 13, 4).expect("a row"), Meter::new(13));
    let mut world = World::made(&mut m, &p, Seeds::Fresh).small(12, 12);
    for (i, message) in ["one", "two", "three"].iter().enumerate() {
        let sig =
            world.sign(&mut m, &world.signers(3 * i), b"demo", message.as_bytes()).expect("a signature");
        println!("{message}: {} bytes", sig.len());
    }
    println!("{} rounds after the messages, {:?}", m.of(Online).rounds, world.coordinator.counts);
}
