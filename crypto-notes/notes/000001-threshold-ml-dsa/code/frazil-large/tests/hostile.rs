//! Altered messages in Commit and in signing, on ideal batches, cause no panic and no false signature.
mod common;

use common::World;
use frazil_large::profile::Profile;
use harness::Meter;
use harness::hostile::{Watch, campaign};

#[global_allocator]
static WATCH: Watch = Watch;

fn play(chain: Option<usize>, absent: bool) {
    let row = Profile { absent, ..Profile::row(5, 7, 2).unwrap() };
    let run = |m: &mut Meter, seeds| {
        let mut w =
            World::ideal(&if chain.is_some() { row.chained() } else { row }, seeds, (0, 0)).small(6, 8);
        chain.iter().for_each(|width| w.coordinator.reschedule(3, *width).unwrap());
        w.last = 2;
        if absent {
            w.seat(&[0, 1, 2, 3, 4, 5]);
        }
        (0..2).try_for_each(|i| w.sign(m, &w.signers(i), b"", b"m").map(drop))
    };
    campaign(|| Meter::new(7), run).assert_clean();
}

#[test]
fn lists_with_one_attempt() {
    play(None, false);
}

#[test]
fn chains_with_one_body_a_round_and_with_all_at_once() {
    play(Some(1), false);
    play(Some(3), false);
}

#[test]
fn lists_with_absent_holders() {
    play(Some(2), true);
}
