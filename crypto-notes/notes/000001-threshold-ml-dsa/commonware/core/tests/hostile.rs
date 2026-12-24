//! Altered messages cause no panic, and the client takes no false header.
use harness::Meter;
use harness::hostile::{Watch, campaign};

#[allow(dead_code)]
#[path = "../examples/demo.rs"]
mod demo;

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn the_client_refuses_or_bears_each_change() {
    campaign(|| Meter::new(5), demo::run).assert_clean();
}
