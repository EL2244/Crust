//! Altered messages of a bound session cause no panic and no false signature.
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use rime_wider::Row;

#[allow(dead_code)]
#[path = "../examples/bound.rs"]
mod runs;

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn each_change_is_refused_or_borne() {
    // The key is made once, so that the campaign spends its time on sessions. tests/hostile_keys.rs alters key generation.
    let row = Row::find(7, 10, 0).unwrap();
    let (g, parties) =
        runs::until(|r| runs::keygen(&mut Meter::new(10), &row, Seeds::Fixed("hostile"), r)).unwrap();
    campaign(|| Meter::new(10), |meter, seeds| runs::sign(meter, &g, &parties, 0b111_1111, 1, seeds))
        .assert_clean();
}
