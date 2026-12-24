//! A pool wipes the list of its blocks, whose unset words can hold old bytes of the stack, in each form.
#[path = "../../shared/tests/blocks_support/mod.rs"]
mod blocks_support;
#[allow(dead_code)]
mod common;

use blocks_support::freed;
use common::{Source, ahead, dealt, keys, rig};
use glaze_helped::ahead::Shape;
use glaze_helped::rows::{self, Kind};
use harness::Meter;
use harness::seed::Seeds;
use pingo::engine::Layout;
use std::mem::take;

/// A block takes five words.
#[test]
fn a_dropped_pool_frees_its_blocks_wiped() {
    let layout = Layout { blocks: 11, attempts: 2 };
    let mut run = rig::ramp().ready(layout, Source::Middle(0), &|_, _| {});
    (0..2).for_each(|b| drop(run.whole(b)));
    let holders = run.pools.len();
    assert_eq!(freed(take(&mut run.pools), 55), (holders, 0), "online");
    let (seeds, mut m) = (Seeds::Fixed("blocks"), Meter::new(5));
    let own = dealt::dealt(&dealt::plan(5, 11, 1), seeds);
    let mut run = dealt::pool(&mut m, &own, layout, Source::Middle(0), seeds, 0, &|_, _| {}).unwrap();
    run.sign(&mut m, 0b00111, b"ctx", b"msg").unwrap();
    assert_eq!(freed(take(&mut run.pools), 55), (5, 0), "dealt");
    blocks_support::control();
}

/// With helpers ahead a block takes three words and a series two. Both lists have their whole room from the start. A
/// list that grew would end at another size, and the count would miss it. Values ahead leave a pointer in the unset
/// word of a spent series.
#[test]
fn a_pool_with_helpers_ahead_frees_its_lists_wiped() {
    let (plan, seeds) = (ahead::plan(&rows::find(Kind::Ramp, false, 5, 3).unwrap()), Seeds::Fixed("blocks"));
    let stores = keys::deal(&plan, &seeds.get("deal", 0, 0)).unwrap().0;
    let own = keys::keys(&stores, &[0, 1, 2, 3, 4], &[0, 2, 3]);
    for (coin, words) in [(false, 63), (true, 63), (false, 14)] {
        let (mut m, shape) = (Meter::new(5), Shape { coin, series: 7, blocks: 3, attempts: 2 });
        let mut run = ahead::pool(&mut m, &own, shape, Source::Middle(0), seeds, 0, &|_, _| {}).unwrap();
        run.ahead = true;
        run.sign(&mut m, b"ctx", b"msg").unwrap();
        assert_eq!(freed(take(&mut run.pools), words), (3, 0), "{coin} {words}");
    }
}
