//! Altered messages cause no panic and no false signature.
mod common;

use common::{Stop, World};
use harness::Meter;
use harness::hostile::{Watch, campaign};
use nilas::suite::SET;

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn parties_and_coordinator_refuse_or_bear_each_change() {
    campaign(
        || Meter::new(3),
        |meter, seeds| -> Result<Vec<u8>, Stop> {
            let mut world = World::new(SET, 2, 3, seeds);
            let mut live = world.keygen(meter, &[0, 2])?;
            world.sign(meter, &mut live, b"", b"message")
        },
    )
    .assert_clean();
}

#[test]
fn the_bundled_rounds_refuse_or_bear_each_change() {
    campaign(
        || Meter::new(3),
        |meter, seeds| World::new(SET, 2, 3, seeds).first(meter, &[0, 2], b"message").map(|done| done.1),
    )
    .assert_clean();
}
