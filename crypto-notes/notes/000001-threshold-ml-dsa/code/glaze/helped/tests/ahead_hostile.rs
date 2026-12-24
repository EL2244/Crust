//! Altered messages cause no panic and no false signature, with helpers ahead.
#[allow(dead_code)]
mod common;
use common::{Source, ahead, keys};
use glaze_helped::ahead::Shape;
use glaze_helped::rows::{self, Kind};
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;

#[global_allocator]
static WATCH: Watch = Watch;

/// A pool and one block, so that a change counts as borne only if that block signs. A second series is never read.
fn in_form(coin: bool) {
    let plan = ahead::plan(&rows::find(Kind::Ramp, false, 5, 3).unwrap());
    let stores = keys::deal(&plan, &Seeds::Fixed("cheats").get("deal", 0, 0)).unwrap().0;
    let own = keys::keys(&stores, &[0, 1, 2, 3, 4], &[0, 2, 3]);
    let shape = Shape { coin, series: 2, blocks: 1, attempts: 2 };
    let run = |meter: &mut Meter, seeds| {
        let mut run = ahead::pool(meter, &own, shape, Source::Middle(0), seeds, 1, &|_, _| {})?;
        run.ahead = coin;
        let sig = run.block(meter, b"ctx", b"msg")?.ok_or(common::Fail::Exhausted)?;
        harness::stock::assert_verifies(&run.group.public.pk, b"ctx", b"msg", &sig);
        Ok::<_, common::Fail>(())
    };
    campaign(|| Meter::new(5), run).assert_clean();
}

#[test]
fn the_plain_form() {
    in_form(false);
}

#[test]
fn the_secret_coin() {
    in_form(true);
}
