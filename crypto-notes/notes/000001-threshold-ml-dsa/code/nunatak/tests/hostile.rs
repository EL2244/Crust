//! Altered messages cause no panic and no false signature: a run prepares batches and signs twice, once one
//! attempt at a time and once two in parallel, and each replay changes one message of it.
mod common;

use common::World;
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use nunatak::{Abort, Roles};

#[global_allocator]
static WATCH: Watch = Watch;

fn run(meter: &mut Meter, seeds: Seeds) -> Result<(), Abort> {
    let mut world = World::import(seeds);
    let roles = Roles::new(2, 0, 1).unwrap();
    world.sign(meter, roles, b"", b"one", 1, 4)?;
    world.sign(meter, roles, b"ctx", b"two", 2, 4)?;
    Ok(())
}

#[test]
fn each_change_to_a_message_is_refused_or_borne() {
    campaign(|| Meter::new(3), run).assert_clean();
}
