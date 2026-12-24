//! Ten holders make a set-up and a key with no dealer, and seven of them sign three messages under the stock verifiers.
#[path = "../tests/common/mod.rs"]
mod common;

use common::World;
use harness::meter::Phase::Online;
use harness::{Meter, seed::Seeds};
use seed_engine::keys::Long;
use serac::profile::Profile;

fn main() {
    let (p, mut m) = (Profile::row(7, 10, 3, 2).expect("a row"), Meter::new(10));
    let mut world = World::generated(&mut m, &p, Long::Aes, Seeds::Fresh).expect("a key");
    for message in ["one", "two", "three"] {
        let sig = world.sign(&mut m, b"demo", message.as_bytes(), [16, 16, 32]).expect("a signature");
        println!("{message}: {} bytes", sig.len());
    }
    println!("{} rounds after the messages, {:?}", m.of(Online).rounds, world.coordinator.counts);
}
