//! On a build with no feature, altered messages cause no panic, no second key and no false signature.
#[allow(dead_code)]
mod common;
use common::{Task, bound_keys, bound_signs, plain_keys, plain_signs};
use harness::Meter;
use harness::hostile::{Watch, campaign_for};
use harness::seed::Seeds;
use pingo::bound::Form;

#[global_allocator]
static WATCH: Watch = Watch;

const SECONDS: usize = 10;

fn meter() -> Meter {
    Meter::new(5).with_transcript()
}

fn task(seeds: Seeds) -> Task<'static> {
    Task { seeds, ahead: true, ..common::task(5, 3, &[0, 1, 2, 3, 4], 3) }
}

#[test]
fn in_key_generation() {
    campaign_for(SECONDS, meter, |m, seeds| plain_keys(m, task(seeds), 0)).assert_clean();
    campaign_for(SECONDS, meter, |m, seeds| bound_keys(m, Form::Late, task(seeds), 0)).assert_clean();
}

#[test]
fn in_pools_and_blocks() {
    let once = task(Seeds::Fixed("vectors"));
    let keys = plain_keys(&mut meter(), once, 0).expect("a key");
    campaign_for(SECONDS, meter, |m, seeds| plain_signs(m, task(seeds), &keys)).assert_clean();
    for form in [Form::Bound, Form::Late] {
        let keys = bound_keys(&mut meter(), form, once, 0).expect("a key");
        campaign_for(SECONDS, meter, |m, seeds| bound_signs(m, task(seeds), &keys)).assert_clean();
    }
}
