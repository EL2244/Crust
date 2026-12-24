//! Altered messages cause no panic and no false signature.
#[allow(dead_code)]
mod common;
use common::{Fail, Source, bound, rig};
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use pingo::bound::Form;
use pingo::engine::Layout;

#[global_allocator]
static WATCH: Watch = Watch;

fn run(meter: &mut Meter, seeds: Seeds, layout: Layout, source: Source) -> Result<Vec<u8>, Fail> {
    let mut run = common::pool(meter, rig::small(), layout, source, seeds, 1, &|_, _| {})?;
    run.ahead = source == Source::Engine;
    run.sign(meter, rig::CTX, rig::MSG)
}

/// One block, so that a change counts as borne only if that block signs.
#[test]
fn on_dealt_coins() {
    let layout = Layout { blocks: 1, attempts: 2 };
    campaign(|| Meter::new(7), |m, seeds| run(m, seeds, layout, Source::Middle(0))).assert_clean();
}

/// The same in the bound form.
#[test]
fn bound_on_dealt_coins() {
    in_form(Form::Bound);
}

/// The same under late binding.
#[test]
fn late_on_dealt_coins() {
    in_form(Form::Late);
}

fn in_form(form: Form) {
    let (keys, layout) = (bound::bind_as(rig::small(), form), Layout { blocks: 1, attempts: 2 });
    let run = |meter: &mut Meter, seeds| {
        let mut run = bound::pool(meter, &keys, layout, Source::Middle(0), seeds, 1, false)?;
        run.ahead = true;
        run.sign(meter, rig::CTX, rig::MSG)
    };
    campaign(|| Meter::new(7), run).assert_clean();
}

#[test]
fn on_the_engine() {
    let layout = Layout { blocks: 4, attempts: 3 };
    campaign(|| Meter::new(7), |m, seeds| run(m, seeds, layout, Source::Engine)).assert_clean();
}
