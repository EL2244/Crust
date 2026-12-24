//! Altered messages of key generation cause no panic, and no two keys are certified in one run.
#[allow(dead_code)]
#[path = "common/keys.rs"]
mod keys;
use harness::Meter;
use harness::hostile::{Watch, campaign};

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn each_change_is_refused_or_borne() {
    let row = pingo::params::row(5, 5, 3).unwrap();
    campaign(|| Meter::new(5), |meter, seeds| keys::generate(meter, &row, seeds, 0).map(|_| ()))
        .assert_clean();
}

#[test]
fn each_change_is_refused_or_borne_in_the_bound_form() {
    let (row, form) = (pingo::params::row(5, 5, 3).unwrap(), pingo::bound::Form::Bound);
    campaign(|| Meter::new(5), |meter, seeds| keys::make_bound(meter, &row, form, seeds, 0).map(|_| ()))
        .assert_clean();
}
