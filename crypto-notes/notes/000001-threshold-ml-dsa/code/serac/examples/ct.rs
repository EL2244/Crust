//! The run for ct.sh: dealt, generated and stored keys, a string that comes again, the digest beside a report, batches of all three kinds, and
//! all steps of signing in both kinds.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{World, keys};
use harness::{Meter, seed::Seeds};
use seed_engine::keys::Long;
use serac::dealer;
use serac::key::Share;
use serac::profile::Profile;

fn main() {
    for (t, n, long) in [(3, 4, Long::Aes), (2, 3, Long::Keccak)] {
        let (p, mut m, seeds) = (Profile::row(t, n, 1, 2).unwrap(), Meter::new(n), Seeds::Run(1));
        let set_up = keys::set_up(&p, long, seeds);
        let (dealt, first) = (keys::dealt(&p, &set_up, seeds), &set_up[0]);
        let record = keys::Record::dealt(n);
        let deal = |run| {
            dealer::deal(&p, &first.terms, &record.kems, (&first.name, &[9; 64]), &seeds.get("key", 0, run))
                .ok()
        };
        let strings = (0..4).find_map(deal).unwrap();
        let holds = |j: usize| dealer::holds(&keys::known(&p).dealer, &dealt[0], first, &strings[j]);
        assert!(holds(0) && !holds(1));
        let matched = |j: usize| dealer::matched(&[9; 64], &strings[0], 0, &dealer::handed(&dealt[j])[..]);
        assert!(matched(0) && !matched(1));
        let shares = keys::generate(&mut m, &p, (&set_up, &record), seeds).unwrap();
        let stored = shares.iter().map(|s| Share::decode(&s.encode()).unwrap()).collect();
        World::of(stored, set_up, seeds).sign(&mut m, b"", b"m", [2, 2, 4]).unwrap();
    }
}
