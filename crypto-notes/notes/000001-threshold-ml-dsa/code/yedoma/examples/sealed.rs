//! The run of the sealed form for ct.sh: a set-up, key generation, batches and both schedules. With the argument seeds
//! it looks for seeds on which one batch signs.
#[path = "../tests/common/mod.rs"]
mod common;

use common::World;
use harness::{Meter, seed::Seeds};
use seed_engine::keys::Long;
use yedoma::profile::Profile;
use yedoma::sealed::Seals;

fn signs(case: usize, seed: u64) -> bool {
    let p = [Profile::least(1).under(Seals::All), Profile::packed(1).under(Seals::Lean)][case];
    let mut m = Meter::new(p.n);
    let mut world = World::generated(&mut m, &p, Long::Aes, Seeds::Run(seed)).unwrap();
    world.sign(&mut m, b"", b"m", 2).unwrap();
    world.batches == 1
}

fn main() {
    for (case, seed) in [0, 1].into_iter().enumerate() {
        if std::env::args().any(|a| a == "seeds") {
            println!("{:?}", (seed..).find(|&seed| signs(case, seed)));
        } else {
            assert!(signs(case, seed));
        }
    }
}
