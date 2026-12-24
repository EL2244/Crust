//! One run for the check of secrets (code/ct.sh): a dealt key is checked and loaded, two of its signers make a pool on
//! the lattice engine, and a block goes through every step of signing. The harness marks each seed secret, so the
//! keys and each call's fresh bytes are secret, and it opens each message that a signer sends. Both levels run, in the
//! plain and in the bound form, where a value under a seal stays secret until its gates have passed, but for the root,
//! degree test, path and kept matrix of a proof and the digests behind its work, which are opened at Prove. The late form
//! runs on the grid, the plain form at 192 bits takes a pool of squares, and the tossed form runs last.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;
#[path = "../tests/support/two.rs"]
mod two;

use common::bound;
use common::run;
use glaze_joined::form::{BOUND, Form, LATE, PLAIN, TOSSED};
use glaze_joined::pool::{Family, Request};
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Lattice;
use std::sync::Arc;

fn main() {
    for (kind, level) in [(PLAIN, 192), (PLAIN, 228), (BOUND, 192), (BOUND, 228), (LATE, 192), (TOSSED, 192)]
    {
        at(Form { kind, level });
    }
}

fn at(form: Form) {
    let seeds = Seeds::Fixed("glaze-joined/ct");
    let (group, keys) = two::two(form, seeds);
    let family = if form == Form::PLAIN { Family::Tree } else { Family::Kinds };
    let (request, mut crs, mut meter) = (Request::of(&group, &[0, 1], 1, family), Crs::new(), Meter::new(2));
    request.expand(&mut crs).expect("within the caps");
    meter.begin(Phase::Offline);
    let (group, mut counts) = (Arc::new(group), run::Counts::default());
    let end = if form.bare() {
        // The count is one at which the block has a call.
        let count = (family == Family::Tree) as u64;
        let made = common::pool::session::<Lattice>(&mut meter, &crs, &keys, &request, seeds, count);
        let (ready, pool) = made.expect("a pool");
        let mut signers = run::signers(&group, keys, ready);
        run::sign(&mut meter, &group, &mut signers, &pool, &mut 0, b"m", seeds, &mut counts)
    } else {
        let (ready, pool) =
            bound::session::<Lattice>(&mut meter, &crs, &keys, &request, seeds, 0).expect("a pool");
        let mut signers = bound::signers(&group, keys, ready);
        bound::sign(&mut meter, &group, &mut signers, &pool, &mut 0, b"m", seeds, &mut counts)
    };
    assert!(matches!(end, Err(run::Fail::Exhausted)) && counts.calls > 0, "{end:?} {counts:?}");
    println!("{} blocks and {} calls ran each step", counts.blocks, counts.calls);
}
