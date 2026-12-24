//! Altered messages cause no panic and no false signature with shaped nonces, in both forms.
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use rime::Suite;

#[allow(dead_code)]
mod common;

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn shaped_sessions_refuse_or_bear_each_change() {
    for suite in [Suite::Shaped65, Suite::ShapedFlags65] {
        let run =
            |meter: &mut Meter, seeds| common::run_made(meter, suite, true, 2, 3, 1, seeds).map(|m| m.pk);
        campaign(|| Meter::new(3), run).assert_clean();
    }
}

#[test]
fn two_signers_in_one_round_trip_refuse_or_bear_each_change() {
    for suite in [Suite::Shaped65, Suite::ShapedFlags65] {
        let (data, parties) =
            common::keygen(&mut Meter::new(2), suite, true, 2, 2, Seeds::Fixed("hostile")).unwrap();
        let run = |meter: &mut Meter, seeds| {
            common::shaped::sign_pair(meter, &data, &parties, [0, 1], b"m", seeds).map(|m| m.pk)
        };
        campaign(|| Meter::new(2), run).assert_clean();
    }
}
