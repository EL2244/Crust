//! On a build with no feature, altered messages cause no panic, no second key and no false signature.
#[allow(dead_code)]
mod common;
mod small;
use harness::hostile::{Watch, campaign_for};
use small::{ahead, made, meter, online, plan};

#[global_allocator]
static WATCH: Watch = Watch;

const SECONDS: usize = 10;

#[test]
fn in_key_generation() {
    campaign_for(SECONDS, meter, |m, seeds| common::generate(m, &plan(false), seeds, 0)).assert_clean();
}

#[test]
fn in_pools_and_blocks() {
    let key = made(false);
    campaign_for(SECONDS, meter, |m, seeds| online(m, &key, seeds)).assert_clean();
    let key = made(true);
    for coin in [false, true] {
        campaign_for(SECONDS, meter, |m, seeds| ahead(m, &key, coin, seeds)).assert_clean();
    }
}
