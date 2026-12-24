//! A block keeps its picks in boxes, online, with helpers ahead and on dealt masks, so that an empty place has no room
//! for kappa c.
#[allow(dead_code)]
mod common;
#[path = "../../core/tests/picks_support/mod.rs"]
mod picks_support;

use common::{Source, ahead, dealt, keys, rig};
use glaze_helped::ahead::Shape;
use glaze_helped::rows::{self, Kind};
use harness::Meter;
use harness::seed::Seeds;
use pingo::engine::Layout;

/// Under lab the last attempt of the first block is void at each signer.
#[test]
fn a_block_keeps_its_picks_in_boxes() {
    let none = |form: &str| {
        let (boxes, lists) = picks_support::found();
        assert!(boxes >= 3 && lists == 0, "{form}: {boxes} {lists}");
    };
    let w = rig::ramp();
    let mut run = w.ready(Layout { blocks: 2, attempts: 3 }, Source::Middle(0), &|_, _| {});
    #[cfg(feature = "lab")]
    for (i, p) in run.pools.iter_mut().enumerate() {
        p.iter_mut()
            .for_each(|p| p.cheat(glaze_helped::lab::Cheat { void: Some((0, 2, i)), ..Default::default() }));
    }
    (0..2).for_each(|b| drop(run.whole(b)));
    drop(run);
    none("online");
    let (plan, seeds) = (ahead::plan(&rows::find(Kind::Ramp, false, 5, 3).unwrap()), Seeds::Fixed("picks"));
    let stores = keys::deal(&plan, &seeds.get("deal", 0, 0)).unwrap().0;
    let own = keys::keys(&stores, &[0, 1, 2, 3, 4], &[0, 2, 3]);
    for coin in [false, true] {
        let (mut m, shape) = (Meter::new(5), Shape { coin, series: 2, blocks: 2, attempts: 3 });
        let mut run = ahead::pool(&mut m, &own, shape, Source::Middle(0), seeds, 0, &|_, _| {}).unwrap();
        #[cfg(feature = "lab")]
        for (i, p) in run.pools.iter_mut().enumerate() {
            p.iter_mut().for_each(|p| {
                p.cheat(glaze_helped::ahead::lab::Cheat { void: Some((0, 2, i)), ..Default::default() })
            });
        }
        run.sign(&mut m, b"ctx", b"msg").unwrap();
        drop(run);
        none("ahead");
    }
    let (own, mut m) = (dealt::dealt(&dealt::plan(5, 11, 1), seeds), Meter::new(5));
    let layout = Layout { blocks: 3, attempts: 3 };
    let mut run = dealt::pool(&mut m, &own, layout, Source::Middle(0), seeds, 0, &|_, _| {}).unwrap();
    #[cfg(feature = "lab")]
    for (i, p) in run.pools.iter_mut().enumerate() {
        p.cheat(glaze_helped::dealt::lab::Cheat { void: Some((0, 2, i)), ..Default::default() });
    }
    run.sign(&mut m, 0b00111, b"ctx", b"msg").unwrap();
    drop(run);
    none("dealt");
    picks_support::control();
}
