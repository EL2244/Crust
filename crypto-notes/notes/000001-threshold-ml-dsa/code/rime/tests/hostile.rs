//! Altered messages cause no panic and no false signature.
use harness::Meter;
use harness::hostile::{Watch, campaign};
use rime::Suite;

#[allow(dead_code)]
mod common;

#[global_allocator]
static WATCH: Watch = Watch;

fn under(suite: Suite) {
    campaign(|| Meter::new(3), |meter, seeds| common::run(meter, suite, 2, 3, 1, seeds)).assert_clean();
}

#[test]
fn the_masked_form_refuses_or_bears_each_change() {
    under(Suite::Masked65);
}

#[test]
fn the_form_with_flags_refuses_or_bears_each_change() {
    under(Suite::Flags65);
}

#[test]
fn the_open_form_refuses_or_bears_each_change() {
    under(Suite::Open65);
}

#[test]
fn the_stamped_form_refuses_or_bears_each_change() {
    under(Suite::Stamped87);
}

#[test]
fn the_plain_form_refuses_or_bears_each_change() {
    under(Suite::Plain87);
}
