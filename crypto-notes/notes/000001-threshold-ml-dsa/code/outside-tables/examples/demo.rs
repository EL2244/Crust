//! Seven helpers make keys with no dealer and prepare, and changing sets of five among eight holders sign on fresh
//! seeds, under the stock verifiers.
#[path = "../tests/common/mod.rs"]
mod common;

use common::World;
use harness::meter::Phase::Online;
use harness::{Meter, seed::Seeds};
use outside_tables::profile::Profile;
use seed_engine::keys::Long;

fn main() {
    let p = Profile::row(7, 2, 8, 5).expect("a row");
    let mut m = Meter::new(p.parties());
    let mut world = World::made(&mut m, &p, Long::Aes, Seeds::Fresh).small(6);
    for (i, message) in ["one", "two", "three"].iter().enumerate() {
        let sig = world.sign(&mut m, world.signers(3 * (i % 2)), message.as_bytes()).expect("a signature");
        println!("{message}: {} bytes", sig.len());
    }
    println!("{} rounds after the messages, {:?}", m.of(Online).rounds, world.coordinator.counts);
}
