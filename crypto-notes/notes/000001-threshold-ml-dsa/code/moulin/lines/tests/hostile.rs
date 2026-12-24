//! Altered messages of a batch and its online phases cause no panic and no false signature.
//! The campaigns run on the small test suite.
#[path = "../support/run.rs"]
mod run;

use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use moulin_lines::batch::Lines;
use moulin_majority::committee::Share;

#[global_allocator]
static WATCH: Watch = Watch;

/// At T of T + 1 parties, of which T deal and the last holds outputs alone.
fn changes(t: usize, sealed: bool) {
    let (n, set) = (t + 1, Vec::from_iter(1..=t as u8 + 1));
    let mut world = run::majority::World::new(n, Seeds::Fixed("key"));
    let committee = world.committee(t, 0, n);
    let shared = world.keygen(&mut Meter::new(n), &committee, 0).ok().unwrap();
    let shares = Vec::from_iter(world.nodes.iter().map(|node| node.share.as_ref().unwrap().write().to_vec()));
    let one = |meter: &mut Meter, seeds| {
        let mut world = run::majority::World::new(n, seeds);
        world.sealed = sealed;
        world.nodes.iter_mut().zip(&shares).for_each(|(node, bytes)| node.share = Share::read(bytes));
        let made = run::prepare::<Lines<run::Small>>(&mut world, meter, &shared, &run::SMALL, &set, 0);
        let (task, mut batch) = made.map_err(|_| "no batch")?;
        run::spend(&mut world, meter, &shared, &task, &mut batch, 1).map_err(|_| "no signature")
    };
    campaign(|| Meter::new(n), one).assert_clean();
}

#[test]
fn a_batch_refuses_or_bears_each_change() {
    changes(3, true);
}

/// The layer stops each change in a private part, so only this run brings them to the program.
#[test]
fn a_batch_without_the_layer_refuses_or_bears_each_change() {
    changes(5, false);
}
