//! One altered message in a session causes no panic, and no false product passes the final check.
#[cfg(feature = "carries")]
mod carried;
mod common;

use harness::Meter;
use harness::hostile::{Watch, campaign};
use moulin_mpc::engine::{Lattice, Plain};

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn products() {
    campaign(|| Meter::new(2), |meter, seeds| common::run::<Plain>(meter, 2, seeds).map(drop)).assert_clean();
}

#[test]
fn products_on_the_lattice_engine() {
    campaign(|| Meter::new(2), |meter, seeds| common::run::<Lattice>(meter, 2, seeds).map(drop))
        .assert_clean();
}

#[cfg(feature = "carries")]
#[test]
fn products_by_carries() {
    use moulin_mpc::engine::PlainCarried;
    let run = |meter: &mut Meter, seeds| carried::run::<PlainCarried>(meter, 3, seeds).map(drop);
    campaign(|| Meter::new(3), run).assert_clean();
}

#[cfg(feature = "carries")]
#[test]
fn products_by_carries_on_the_lattice_engine() {
    use moulin_mpc::engine::Carried;
    let run = |meter: &mut Meter, seeds| carried::run::<Carried>(meter, 3, seeds).map(drop);
    campaign(|| Meter::new(3), run).assert_clean();
}
