//! Key generation, one sealed batch and signing at 3 of 5, under each profile, ending in stock verifiers.
#[path = "../support/run.rs"]
mod run;

use harness::Meter;
use harness::seed::Seeds;
use moulin_lines::batch::Lines;
use moulin_lines::suite::{Accepted, Of18, Of35};
use moulin_majority::committee::Shared;

fn sign<A: Accepted + Send>(
    world: &mut run::majority::World,
    meter: &mut Meter,
    shared: &Shared,
    number: u64,
) {
    let made = run::prepare::<Lines<A>>(world, meter, shared, &A::SUITE, &[1, 3, 5], number);
    let (task, mut batch) = made.ok().expect("an honest batch");
    let void = task.attempts - batch.left().len();
    let (counted, signed) =
        run::spend(world, meter, shared, &task, &mut batch, 4).ok().expect("honest parties");
    let spent = counted - void;
    println!(
        "Three of them prepared {} attempts on lines of {} directions. {spent} attempts gave {signed} signatures \
         that stock verifiers accept.",
        task.attempts,
        A::SUITE.profile.directions
    );
}

fn main() {
    let (mut world, mut meter) = (run::majority::World::new(5, Seeds::Fresh), Meter::new(5));
    let committee = world.committee(3, 0, 5);
    let shared = world.keygen(&mut meter, &committee, 0).ok().expect("key generation");
    println!("Five parties made a key with no dealer.");
    sign::<Of35>(&mut world, &mut meter, &shared, 0);
    sign::<Of18>(&mut world, &mut meter, &shared, 1);
}
