//! The run for ct.sh: keys, batches with new and carried parts, and both schedules after the message, each with the
//! band, the owner's test of its copy of a key, a holder's test of a string that comes again and the digest beside a
//! report. With the argument seeds it looks for seeds on which the runs are short.
#[path = "../tests/common/mod.rs"]
mod common;

use common::World;
use common::keys::Record;
use harness::meter::Phase;
use harness::{Meter, seed::Seeds};
use seed_engine::keys::Long;
use seed_engine::name::Request;
use std::cell::Cell;
use std::rc::Rc;
use yedoma::import;
use yedoma::key::Share;
use yedoma::profile::Profile;

/// Signs in one of four worlds, and tells whether the run is short and takes its paths: in the first three a second
/// batch that carries a part, and in the first and the last the band.
fn signs(case: usize, seed: u64) -> bool {
    let flat = Profile { n: 4, m: 4, t: 4, flat: true, approval: true, ..Profile::least(1) };
    let p = [Profile::least(1), Profile::packed(1), Profile::least(4), flat][case];
    let (seeds, mut m) = (Seeds::Run(seed), Meter::new(p.n));
    let mut world = match case {
        0 => {
            let keys = common::keys::set_up(&mut m, &common::terms(&p, Long::Keccak), seeds).unwrap();
            let own = (&keys[..], &Record::run(p.n, seeds));
            let shares = common::keys::generate(&mut m, &p, own, seeds, 0).unwrap();
            World::of(shares.iter().map(|s| Share::decode(&s.encode()).unwrap()).collect(), keys, seeds)
        }
        1 => World::generated(&mut m, &p, Long::Aes, seeds).unwrap(),
        _ => World::dealt(&p, Long::Aes, seeds),
    };
    world.coordinator.at_once = [1, 1, 1, 3][case];
    let carried = Rc::new(Cell::new(false));
    let seen = carried.clone();
    m.tamper(move |hop, b| {
        if (hop.phase, hop.step, hop.from_party) == (Phase::Offline, 1, false) {
            // The count of listed batches.
            seen.set(seen.get() || Request::decode(&b).unwrap().body[8] > 0);
        }
        Some(b)
    });
    world.sign(&mut m, b"", b"m", [2, 2, 1, 3][case]).unwrap();
    let (two, bands) = (world.batches == 2 && carried.get(), world.coordinator.counts.bands > 0);
    [two && bands, two, two, world.batches <= 2 && bands][case]
}

fn main() {
    for (case, seed) in [427, 1, 12, 100].into_iter().enumerate() {
        if std::env::args().any(|a| a == "seeds") {
            println!("{:?}", (seed..).find(|&seed| signs(case, seed)));
        } else {
            assert!(signs(case, seed));
        }
    }
    let (pk, sk) = common::stock_key(&Seeds::Run(1).get("key", 0, 0));
    let (p, seeds) = (Profile::packed(1), Seeds::Run(1));
    let kept = import::keep(&sk);
    import::test_copy(&p, &kept, &ct::open(mldsa::hash::tr(&pk))).unwrap();
    let record = Record::dealt(p.n, seeds);
    let all = record.deal(&common::terms(&p, Long::Aes), &seeds.get("set-up", 0, 0));
    let ((terms, name), keys) = (record.reported(&all).unwrap(), &all[0]);
    let names = (&record.kems[..], common::OWNER, &name);
    let dealt = import::split(&p, &terms, names, &kept, &seeds.get("split", 0, 0)).unwrap();
    let share = import::take(&p, (names.1, &[]), record.with(keys), &pk, &dealt[0]).unwrap();
    assert!(import::holds(&share, keys, &dealt[0]) && !import::holds(&share, keys, &dealt[1]));
    let handed = import::handed(&share);
    assert!(import::matched(&dealt[0], 0, &handed[..]) && !import::matched(&dealt[1], 1, &handed[..]));
}
