//! Altered messages cause no panic and no false signature.
use harness::Meter;
use harness::hostile::{Watch, campaign};
use rime_wider::Row;

#[allow(dead_code)]
#[path = "../examples/demo.rs"]
mod demo;

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn each_change_is_refused_or_borne() {
    let row = Row::find(7, 10, 0).unwrap();
    campaign(|| Meter::new(10), |meter, seeds| demo::run(meter, &row, 1, seeds)).assert_clean();
}
