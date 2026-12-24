//! The smallest run of each session, for the check on secret branches and addresses.
#[path = "../support/run.rs"]
mod run;

use harness::seed::Seeds;
use harness::{Hop, Meter, Phase};
use moulin_helped::committee::{batch, read_share};

/// A meter that turns one bit in one message of machine 1.
fn turning(phase: Phase, step: usize, at: usize) -> Meter {
    let mut meter = Meter::new(6);
    meter.tamper(move |hop, mut message| {
        if hop == (Hop { phase, step, party: 1, from_party: true }) {
            message[at] ^= 1;
        }
        Some(message)
    });
    meter
}

fn main() {
    let (mut world, mut meter) = (run::World::new(6, Seeds::Fixed("ct")), Meter::new(6));
    let (first, second) = (world.committee(2, 1, 0, 3), world.committee(2, 1, 3, 3));
    let shared = world.keygen(&mut meter, &first, 0).ok().unwrap();
    let moved = world.reshare(&mut meter, &shared, 0, &[1, 2], &second, 3).ok().unwrap();
    world.serve(&mut meter, &moved, 3, &mut run::selector(&second, 4), false, 1, 1).unwrap();
    read_share(&world.nodes[0].share.as_ref().unwrap().write()).unwrap();
    let task = batch(&shared, &[1, 2, 3], &[1, 2], 8, 0, 0).unwrap();
    let mut ready = world.prepare(&mut meter, &shared, 0, &task).ok().unwrap();
    let left = ready.batch().left();
    world.sign_long(&mut meter, &mut ready, 0, &task, &left[..1], b"\0\0m").ok().unwrap();
    world.sign_file_long(&mut meter, &mut ready, 0, &task, &left[2..3], &shared, &[]).ok().unwrap();
    world.sign_file_short(&mut meter, &mut ready, 0, &task, &left[3..5], &shared, &[]).ok().unwrap();
    // A false share of w, a false product with its disclosures, and a false view tag.
    let _ = world.sign_short(&mut turning(Phase::Online, 0, 9), &mut ready, 0, &task, &left[1..2], b"\0\0m");
    for at in [144, 0] {
        assert!(world.prepare(&mut turning(Phase::Offline, 5, at), &shared, 0, &task).is_err());
    }
}
