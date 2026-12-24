//! Altered messages cause no panic and no false signature.

mod common;

use harness::Meter;
use harness::hostile::{Watch, campaign};
use yardsticks::bls::MinSig;

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn frost_refuses_or_bears_each_change() {
    campaign(|| Meter::new(3), |meter, seeds| common::frost(meter, 2, 3, 1, seeds)).assert_clean();
}

#[test]
fn threshold_bls_refuses_or_bears_each_change() {
    campaign(|| Meter::new(3), |meter, seeds| common::bls_threshold::<MinSig>(meter, 2, 3, 1, seeds))
        .assert_clean();
}
