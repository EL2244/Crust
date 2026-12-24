//! Altered messages cause no panic, and never two keys.
use harness::Meter;
use harness::hostile::{Watch, campaign};

#[allow(dead_code)]
#[path = "../examples/demo.rs"]
mod demo;

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn each_change_is_refused_or_borne() {
    campaign(|| Meter::new(2), demo::run).assert_clean();
}
