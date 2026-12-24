//! Altered messages cause no panic and no false signature.
mod common;

use common::{World, forms, keys};
use harness::hostile::{Watch, campaign};
use harness::{Meter, seed::Seeds};
use seed_engine::keys::Long;
use serac::coordinator::Want;
use serac::key::Share;
use serac::profile::Profile;

#[global_allocator]
static WATCH: Watch = Watch;

/// Holders that start anew on the stores of one key generation.
fn stores(p: &Profile) -> impl Fn(Seeds) -> World + Sync {
    let seeds = Seeds::Fixed("stores");
    let (set_up, record) = keys::set_up_for(p, Long::Aes, seeds);
    let shares = keys::generate(&mut Meter::new(p.cores.n), p, (&set_up, &record), seeds).unwrap();
    move |seeds| {
        let stored = shares.iter().map(|s| Share::decode(&s.encode()).unwrap()).collect();
        World::of(stored, set_up.iter().map(keys::again).collect(), seeds)
    }
}

#[test]
fn signing_and_attempts_refuse_or_bear_each_change() {
    for p in [forms(3, 4, 1, 2), forms(2, 3, 1, 2)].concat() {
        let (n, world) = (p.cores.n, stores(&p));
        let run = |m: &mut Meter, seeds: Seeds| {
            let mut w = world(seeds);
            w.apart = Some([Meter::new(n), Meter::new(n)]);
            w.sign(m, b"", b"m", [2, 2, 4]).map(|_| ())
        };
        campaign(|| Meter::new(n), run).assert_clean();
    }
}

#[test]
fn nonces_and_kits_refuse_or_bear_each_change() {
    for p in [forms(3, 4, 1, 1), forms(2, 3, 1, 1)].concat() {
        let (n, world) = (p.cores.n, stores(&p));
        let run = |m: &mut Meter, seeds: Seeds| {
            let mut w = world(seeds);
            w.batch(m, Want::Kits, 4)?;
            w.batch(m, Want::Nonces, 2)?;
            w.sign(&mut Meter::new(n), b"", b"m", [2, 2, 4]).map(|_| ())
        };
        campaign(|| Meter::new(n), run).assert_clean();
    }
}
