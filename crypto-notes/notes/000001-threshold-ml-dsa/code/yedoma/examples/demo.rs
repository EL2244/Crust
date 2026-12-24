//! A set-up, a key generation, batches and signatures among five parties, and among seven on slots.
#[path = "../tests/common/mod.rs"]
mod common;

use harness::meter::Phase::{Keygen, Offline, Online};
use harness::{Meter, seed::Seeds};
use seed_engine::keys::Long;
use yedoma::profile::Profile;

fn main() {
    for p in [Profile::least(2), Profile::packed(2)] {
        let mut m = Meter::new(p.n);
        let mut world = common::World::generated(&mut m, &p, Long::Aes, Seeds::Fresh).expect("a key");
        for message in ["one", "two", "three"] {
            world.sign(&mut m, b"", message.as_bytes(), 9).expect("a signature");
        }
        let most = |phase| m.of(phase).sent.iter().max().unwrap() / 1000;
        println!(
            "{} parties: three signatures verify; {} batches; the busiest party sent {} kB for the key, {} kB in \
             batches and {} kB after the messages",
            p.n,
            world.batches,
            most(Keygen),
            most(Offline),
            most(Online)
        );
    }
}
