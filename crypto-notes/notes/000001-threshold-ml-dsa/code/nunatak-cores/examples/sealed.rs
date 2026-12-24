//! The run for ct.sh on the sealed form: set-up, keys, batches and signing, on one slot and on slots.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::World;
use common::sealed::BUILD;
use harness::{Meter, seed::Seeds};
use nunatak_cores::key::Share;
use nunatak_cores::profile::{Form, Profile};
use seed_engine::keys::{Keys, Long};
use seed_engine::sealed::{Process, load};

fn main() {
    // On these seeds each run is short.
    let seeds = Seeds::Run(13);
    for (form, long) in [(Form::Exact, Long::Aes), (Form::Coarse, Long::Keccak)] {
        let (p, mut m) = (Profile::row(form, 1, 3, 3).unwrap().with_seals(), Meter::new(3));
        let (keys, record) = common::keys::set_up_as(&mut m, &common::terms(&p, long), seeds, true).unwrap();
        // After the set-up, one process for each holder, which reads its keys twice.
        let mut all: Vec<_> = keys.iter().map(|_| Process::new(&BUILD)).collect();
        let mut read = |keys: &[Keys]| -> Vec<Keys> {
            keys.iter().zip(&mut all).map(|(k, x)| load(&k.encode(), x).unwrap()).collect()
        };
        let keys = read(&keys);
        let (shares, keys) = common::sealed::generate(&mut m, &p, (keys, &record), seeds).unwrap();
        let stored = shares.iter().map(|s| Share::decode(&s.encode()).unwrap()).collect();
        World::of(stored, read(&keys), seeds).sign(&mut m, b"", b"m", 2).unwrap();
    }
    let p = Profile::packed(Form::Coarse, 2, 3).unwrap().with_seals();
    let (mut world, mut m) = (World::dealt(&p, Long::Aes, Seeds::Run(13)), Meter::new(p.n));
    world.sign(&mut m, b"", b"m", 1).unwrap();
}
