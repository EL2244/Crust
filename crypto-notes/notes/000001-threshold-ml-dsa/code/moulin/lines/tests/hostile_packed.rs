//! Altered messages of a batch and its online phases cause no panic and no false signature.
//! The campaigns run on the small test suite.
#[path = "../support/run.rs"]
mod run;

use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use moulin_lines::packed::{Packed, task};
use moulin_majority::committee::Share;

#[global_allocator]
static WATCH: Watch = Watch;

fn changes(sealed: bool) {
    let mut world = run::majority::World::new(5, Seeds::Fixed("key"));
    let committee = world.committee(3, 0, 5);
    let shared = world.keygen(&mut Meter::new(5), &committee, 0).ok().unwrap();
    let shares = Vec::from_iter(world.nodes.iter().map(|node| node.share.as_ref().unwrap().write().to_vec()));
    let one = |meter: &mut Meter, seeds| {
        let mut world = run::majority::World::new(5, seeds);
        world.sealed = sealed;
        world.nodes.iter_mut().zip(&shares).for_each(|(node, bytes)| node.share = Share::read(bytes));
        // Three parties sign, and two help.
        let task = task(&shared, &[1, 2, 3, 4, 5], &run::SMALL, 2, 3).unwrap();
        let made = run::prepare_on::<Packed<run::Small>>(&mut world, meter, &shared, &run::SMALL, task, 0);
        let (task, mut batch) = made.map_err(|_| "no batch")?;
        run::spend_packed(&mut world, meter, &shared, &run::SMALL, &task, &mut batch, 1)
            .map_err(|_| "no signature")
    };
    campaign(|| Meter::new(5), one).assert_clean();
}

#[test]
fn a_packed_batch_refuses_or_bears_each_change() {
    changes(true);
}

/// The layer stops each change in a private part, so only this run brings them to the program.
#[test]
fn a_packed_batch_without_the_layer_refuses_or_bears_each_change() {
    changes(false);
}
