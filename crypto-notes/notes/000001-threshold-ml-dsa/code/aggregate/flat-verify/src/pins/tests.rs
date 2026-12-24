//! Tests of the limits on the digits and error digits of the digest, moraine-flat-registered.md, section 1.

use super::*;

#[test]
fn the_error_digits_reach_the_last_dropped_value() {
    for half in 0..2 {
        let keeps = |weights: [u64; 2], dropped: u32| {
            let mut d = Digits::of(14);
            d.errors = Few::of(&weights.map(|w| (half, w)));
            d.dropped = [0; 2];
            d.dropped[half] = dropped;
            d.keeps_limits()
        };
        assert!(keeps([1, 1], 4) && !keeps([1, 1], 5));
        assert!(keeps([1, 16], 8) && !keeps([1, 16], 9))
    }
}
