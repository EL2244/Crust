//! Altered messages cause no panic and no false signature.
use all_live::Pieces;
use harness::Meter;
use harness::hostile::{Watch, campaign};

#[allow(dead_code)]
#[path = "../examples/demo.rs"]
mod demo;

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn each_change_is_refused_or_borne() {
    campaign(|| Meter::new(5), |meter, seeds| demo::run(meter, Pieces::Stock, 3, 5, 1, seeds)).assert_clean();
}
