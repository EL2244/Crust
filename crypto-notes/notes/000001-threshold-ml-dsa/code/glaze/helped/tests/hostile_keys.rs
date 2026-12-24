//! Altered messages of key generation cause no panic, and no two keys are certified in one run.
#[allow(dead_code)]
#[path = "common/keys.rs"]
mod keys;
use glaze_helped::rows::{Kind, find};
use harness::Meter;
use harness::hostile::{Watch, campaign};

#[global_allocator]
static WATCH: Watch = Watch;

/// A key on a ramp, and then one on stock pieces.
#[test]
fn each_change_is_refused_or_borne() {
    let plans =
        [(Kind::Ramp, false), (Kind::Triangle, true)].map(|(k, s)| keys::plan(&find(k, s, 5, 3).unwrap()));
    let run =
        |meter: &mut Meter, seeds| plans.iter().try_for_each(|p| keys::make(meter, p, seeds, 0).map(|_| ()));
    campaign(|| Meter::new(5), run).assert_clean();
}
