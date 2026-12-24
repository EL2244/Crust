//! Seven holders make seeds and a key with no dealer. Five sign, one of them lies and is left out, and the others sign on.
#[path = "../tests/common/mod.rs"]
mod common;

use common::World;
use frazil_robust::letter;
use harness::{Meter, seed::Seeds};
use seed_engine::keys::Long;

fn main() {
    let mut m = Meter::new(7);
    let mut world =
        World::made(&mut m, 2, Long::Aes, Seeds::Run(u64::from_le_bytes(Seeds::Fresh.get("run", 0, 0))))
            .small(12);
    world.lie = Some(common::once(1, letter::NEXT, 4, 0));
    for message in ["one", "two", "three", "four"] {
        let sig = world.sign(&mut m, b"demo", message.as_bytes()).expect("a signature");
        println!("{message}: {} bytes, active {:07b}", sig.len(), world.coordinator.active());
    }
    println!("{:?}", world.coordinator.counts());
    assert_eq!(world.coordinator.active() ^ world.p.all(), 0b10);
}
