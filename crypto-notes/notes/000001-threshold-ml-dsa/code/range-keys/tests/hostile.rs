//! Altered messages cause no panic and no false signature.
mod common;
use harness::Meter;
use harness::hostile::{Watch, campaign};
use range_keys::Shape;

#[global_allocator]
static WATCH: Watch = Watch;

/// One of four parties is absent, so that no slack is left to bear a change.
#[test]
fn three_of_four_parties_refuse_or_bear_each_change() {
    let shape = Shape { nonces: 4, spare_nonces: 1, spare_keys: 1 };
    campaign(
        || Meter::new(4),
        |meter, seeds| {
            let c = common::committee(4, seeds);
            let mut made = common::keygen_among(meter, &c, shape, 0, 3)?;
            common::sign(meter, &c, &mut made, b"block").map(|_| ())
        },
    )
    .assert_clean();
}
