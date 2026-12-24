//! Altered messages cause no panic and no false signature.
#[allow(dead_code)]
mod common;
use common::rig::{self, World};
use common::{Fail, Source, Task};
use glaze_helped::Layout;
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;

#[global_allocator]
static WATCH: Watch = Watch;

fn run(w: &World, meter: &mut Meter, seeds: Seeds, layout: Layout, source: Source) -> Result<Vec<u8>, Fail> {
    let mut run = common::pool(meter, &w.keys, layout, source, seeds, 1, &|_, _| {})?;
    run.ahead = source == Source::Engine;
    run.sign(meter, Task { approvers: w.v, stores: &w.stores, ctx: rig::CTX, msg: rig::MSG })
}

/// One block, so that a change counts as borne only if that block signs.
#[test]
fn a_ramp_with_helpers() {
    let (w, layout) = (rig::ramp(), Layout { blocks: 1, attempts: 2 });
    campaign(|| Meter::new(w.n()), |m, seeds| run(w, m, seeds, layout, Source::Middle(0))).assert_clean();
}

/// The steps from Commit on.
#[test]
fn teams_with_approvers_outside() {
    let (w, layout) = (rig::teams(), Layout { blocks: 1, attempts: 1 });
    let run = |meter: &mut Meter, seeds| {
        let apart = &mut Meter::new(w.n());
        let mut run = common::pool(apart, &w.keys, layout, Source::Middle(0), seeds, 1, &|_, _| {})?;
        run.sign(meter, Task { approvers: w.v, stores: &w.stores, ctx: rig::CTX, msg: rig::MSG })
    };
    campaign(|| Meter::new(w.n()), run).assert_clean();
}

#[test]
fn a_triangle_on_the_engine() {
    let (w, layout) = (rig::triangle(), Layout { blocks: 6, attempts: 3 });
    campaign(|| Meter::new(w.n()), |m, seeds| run(w, m, seeds, layout, Source::Engine)).assert_clean();
}
