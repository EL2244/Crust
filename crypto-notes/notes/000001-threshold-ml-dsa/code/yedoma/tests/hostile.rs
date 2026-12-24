//! Altered messages cause no panic and no false signature.
mod common;

use common::{Fail, World};
use harness::hostile::{Watch, campaign};
use harness::{Meter, seed::Seeds};
use seed_engine::keys::Long;
use yedoma::profile::Profile;

#[global_allocator]
static WATCH: Watch = Watch;

/// Under the feature lab a trusted party runs the batches, so that the campaign reaches more of signing.
fn run(m: &mut Meter, seeds: Seeds, p: &Profile, at_once: usize) -> Result<(), Fail> {
    let mut world = World::dealt(p, Long::Aes, seeds);
    #[cfg(feature = "lab")]
    {
        world.ideal = Some(Default::default());
    }
    (world.coordinator.at_once, world.coordinator.ahead) = (at_once, p.t < p.m);
    world.sign(m, b"", b"m", 4).map(|_| ())
}

#[test]
fn three_parties_refuse_or_bear_each_change() {
    for at_once in [1, 3] {
        campaign(|| Meter::new(3), |m, seeds| run(m, seeds, &Profile::least(1), at_once)).assert_clean();
    }
}

#[test]
fn slots_refuse_or_bear_each_change() {
    for at_once in [1, 3] {
        campaign(|| Meter::new(4), |m, seeds| run(m, seeds, &Profile::packed(1), at_once)).assert_clean();
    }
}

/// Spare parties with parts made ahead, and a circulant code.
#[test]
fn spare_parties_and_dealers_refuse_or_bear_each_change() {
    for p in [Profile { n: 5, m: 4, t: 3, approval: true, ..Profile::least(1) }, Profile::least(4)] {
        campaign(|| Meter::new(p.n), |m, seeds| run(m, seeds, &p, 1)).assert_clean();
    }
}
