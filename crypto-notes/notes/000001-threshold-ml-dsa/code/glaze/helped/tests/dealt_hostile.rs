//! Altered messages on dealt masks cause no panic and no false signature.
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
mod dealt_support;
use common::{Fail, Source, dealt};
use dealt_support::{CTX, MSG, five, seven};
use glaze_helped::Layout;
use glaze_helped::key::dealt::Key;
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use std::sync::Arc;

#[global_allocator]
static WATCH: Watch = Watch;

fn run(
    meter: &mut Meter,
    keys: &[Arc<Key>],
    seeds: Seeds,
    layout: Layout,
    source: Source,
) -> Result<Vec<u8>, Fail> {
    let mut run = dealt::pool(meter, keys, layout, source, seeds, 1, &|_, _| {})?;
    run.ahead = source == Source::Engine;
    run.sign(meter, (1 << (keys.len() / 2 + 1)) - 1, CTX, MSG)
}

/// One block, so that a change counts as borne only if that block signs.
#[test]
fn on_dealt_coins() {
    let layout = Layout { blocks: 1, attempts: 2 };
    campaign(|| Meter::new(5), |m, seeds| run(m, five(), seeds, layout, Source::Middle(0))).assert_clean();
}

/// The same where parts come with paths.
#[test]
fn seven_on_dealt_coins() {
    let layout = Layout { blocks: 1, attempts: 2 };
    campaign(|| Meter::new(7), |m, seeds| run(m, seven(), seeds, layout, Source::Middle(0))).assert_clean();
}

#[test]
fn on_the_engine() {
    let layout = Layout { blocks: 3, attempts: 3 };
    campaign(|| Meter::new(5), |m, seeds| run(m, five(), seeds, layout, Source::Engine)).assert_clean();
}

#[test]
fn seven_on_the_engine() {
    let layout = Layout { blocks: 3, attempts: 3 };
    campaign(|| Meter::new(7), |m, seeds| run(m, seven(), seeds, layout, Source::Engine)).assert_clean();
}
