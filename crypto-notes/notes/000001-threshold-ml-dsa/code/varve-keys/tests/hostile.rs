//! Altered messages cause no panic, no second root and no key that fails to open.
mod common;
use common::*;
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use varve::Plan;
use varve_keys::{End, certified};

#[global_allocator]
static WATCH: Watch = Watch;

fn run(meter: &mut Meter, seeds: Seeds) -> Result<(), &'static str> {
    let world = World::new(4, Plan { views: 1, spare: 0, first: 1, every: 1, count: 1, timely: true }, seeds);
    let (table, carries) = prepare(&world, &[]);
    let ends = batch(meter, &world, &table, carries, &mut Calm);
    let (mut roots, mut whole) = (Vec::new(), true);
    for end in &ends {
        match end {
            Some(End::Keys(keys, proof)) => {
                assert!(certified(&world.setup, &table.root(), &keys.root(), proof));
                let key = keys.keys[0].as_ref().unwrap();
                assert!(key.open(&key.released(&value(&world, &table, 1, &[1, 2, 3])).unwrap()).is_some());
                roots.push(keys.root());
            }
            Some(End::Void { named, .. }) => {
                assert!(named.is_empty(), "no party signed a false post");
                whole = false;
            }
            None => whole = false,
        }
    }
    assert!(roots.windows(2).all(|pair| pair[0] == pair[1]));
    if whole { Ok(()) } else { Err("a party has no keys") }
}

#[test]
fn a_batch_refuses_or_bears_each_change() {
    campaign(|| Meter::new(4), run).assert_clean();
}
