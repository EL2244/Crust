//! Plays against the hosts of helped Moulin: roles, approvals, key files, kept state and copied processes. Honest
//! parties run the code of moulin-helped at full size. The crate leaves approvals and the retiring of a committee to
//! its caller, so the plays hold these steps. The coordinator is corrupt, and each module says what else is.
#[path = "../../../../moulin/helped/support/run.rs"]
mod run;
#[allow(dead_code)]
#[path = "../../../resets/tests/moulin_majority/world.rs"]
mod world;

mod copies;
mod file;
mod four;
mod kept;
mod moves;
mod roles;
mod two;

use harness::Meter;
use harness::seed::Seeds;
use moulin_majority::committee::Shared;

/// A key at T of N with bound f on the first N of 2N machines.
fn keyed([t, f, n]: [usize; 3], sealed: bool) -> (run::World, Shared) {
    let mut world = run::World::new(2 * n, Seeds::Fixed("hosts"));
    world.sealed = sealed;
    let on = world.keygen(&mut Meter::new(2 * n), &world.committee(t, f, 0, n), 0).ok().unwrap();
    (world, on)
}

/// The same for plays that record and replay batches.
fn recorded(shape: [usize; 3], sealed: bool) -> world::World {
    let (world, on) = keyed(shape, sealed);
    let shares = world.nodes.into_iter().filter_map(|node| node.share).collect();
    world::World { on, shares, sealed, old_list: false }
}

/// The indices 1 to n.
fn upto(n: usize) -> Vec<u8> {
    (1..=n as u8).collect()
}

fn layer(sealed: bool) -> &'static str {
    if sealed { "layer on" } else { "layer off" }
}
