//! The default settings are those of the specification.

use chain_relay::core::Settings;
use std::{num::NonZeroU32, time::Duration};

#[test]
fn the_defaults_are_those_of_the_specification() {
    let s = Settings::default();
    assert_eq!([s.grace, s.hold, s.timeout, s.keep], [25, 100, 200, 2000].map(Duration::from_millis));
    assert_eq!([s.keep_least, s.keep_most, s.votes, s.announced, s.waiting], [16, 64, 32, 16, 4]);
    assert_eq!((s.share, s.rate, s.replay), (NonZeroU32::new(2), None, true));
}
