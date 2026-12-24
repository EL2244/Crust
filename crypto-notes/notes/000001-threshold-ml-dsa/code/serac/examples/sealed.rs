//! The run of the sealed form for ct.sh (CT_EXAMPLE=sealed CT_FEATURES=sealed): a set-up, generated and stored keys,
//! batches of all three kinds, and all steps of signing in both kinds.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{World, keys};
use harness::{Meter, seed::Seeds};
use seed_engine::keys::Long;
use serac::key::Share;
use serac::profile::Profile;

fn main() {
    for (t, n, long) in [(3, 4, Long::Aes), (2, 3, Long::Keccak)] {
        let (p, mut m, seeds) = (Profile::row(t, n, 1, 2).unwrap().sealed(), Meter::new(n), Seeds::Run(1));
        let (set_up, record) = keys::set_up_on_kem(&mut m, &p, long, seeds).unwrap();
        let shares = keys::generate(&mut m, &p, (&set_up, &record), seeds).unwrap();
        let stored = shares.iter().map(|s| Share::decode(&s.encode()).unwrap()).collect();
        let loaded = set_up.iter().map(|k| record.load(k)).collect();
        World::of(stored, loaded, seeds).sign(&mut m, b"", b"m", [2, 2, 4]).unwrap();
    }
}
