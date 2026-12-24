//! Repair under a coordinator that takes over (proofs/stateless-keygen.md, section 2, Repair, and the corollary of
//! section 4): party 3 falls silent after the run, two honest parties hold their final state at each time, and the
//! new coordinator lacks the replies.
#![cfg_attr(not(feature = "cheat"), allow(dead_code, unused_imports))]
mod common;

use common::{drive_keygen, first_coordinator, keygen_parties, named, taking_over};
use harness::Meter;
use harness::seed::Seeds;
use nunatak_stateless::keygen::Party;
use nunatak_stateless::keygen::coordinator::{Coordinator, Status};
use nunatak_stateless::keygen::seeds::Purpose;
#[cfg(feature = "cheat")]
use nunatak_stateless::keygen::{Lie, Step};
use nunatak_stateless::keys::Keys;
use nunatak_stateless::{Abort, ext};

const SEEDS: Seeds = Seeds::Fixed("keygen takeover");

fn secret(i: usize) -> Vec<u8> {
    ext::identity(&SEEDS.get("identity", i, 0)).1.to_vec()
}

/// Drives the coordinator to its end, then repairs party l if it has no stored keys.
fn finish(c: &mut Coordinator, parties: &mut [Party], l: usize) {
    let mut stored = vec![None; 4];
    drive_keygen(&mut Meter::new(4), c, parties, &mut stored);
    if parties[l].stored().is_none() && c.repair(l) {
        drive_keygen(&mut Meter::new(4), c, parties, &mut stored);
    }
}

/// Party i after the loss of its writes: with its purpose seed at draw 0, or with a new one above.
fn lost(purpose: &Purpose, p: &Party, i: usize, draw: u8) -> Party {
    let after = if draw == 0 {
        Party::after_loss(i, purpose, &secret(i), &p.disk().encode())
    } else {
        Party::redraw(i, purpose, &secret(i), draw, &[70; 32])
    };
    named(after.unwrap())
}

/// Whether the three honest parties hold stored keys of this public key, with pair keys that agree.
fn one_key(parties: &[Party], pk: &[u8]) -> bool {
    let keys: Vec<Option<Keys>> =
        (0..3).map(|i| parties[i].stored().map(|b| Keys::decode(&b).unwrap())).collect();
    let mut ok = true;
    for i in 0..3 {
        for j in 0..3 {
            ok = ok
                && match (&keys[i], &keys[j]) {
                    (Some(a), Some(b)) => a.pk == pk && (i == j || (!a.lacks[j] && a.pair[j] == b.pair[i])),
                    _ => false,
                };
        }
    }
    ok
}

/// What happens to party 2.
#[derive(Clone, Copy, PartialEq)]
enum Two {
    /// It misses the run.
    Late,
    /// It finishes and restarts from its disk.
    Restarted,
    /// It finishes and loses its writes, under this draw number.
    Lost(u8),
}

/// Whether all honest parties end with the one key, under a coordinator that takes over or under the first one.
#[cfg(feature = "cheat")]
fn ends_with_one_key(two: Two, take_over: bool) -> bool {
    let (purpose, mut parties) = keygen_parties(SEEDS);
    if two == Two::Late {
        parties[2].cheat(Lie::Silent(Step::Hello));
    }
    let mut c = first_coordinator(&purpose);
    assert!(drive_keygen(&mut Meter::new(4), &mut c, &mut parties, &mut vec![None; 4]).done);
    let pk = Keys::decode(&parties[0].stored().unwrap()).unwrap().pk.clone();
    match two {
        Two::Late => parties[2].honest(),
        Two::Restarted => {
            parties[2] = Party::restore(2, &purpose, &secret(2), &parties[2].disk().encode()).unwrap()
        }
        Two::Lost(draw) => parties[2] = lost(&purpose, &parties[2], 2, draw),
    }
    parties[3].cheat(Lie::Silent(Step::Hello));
    if take_over {
        c = taking_over(&purpose, 1);
    }
    finish(&mut c, &mut parties, 2);
    one_key(&parties, &pk)
}

#[cfg(feature = "cheat")]
#[test]
fn a_party_that_kept_its_seed_alone_is_repaired_from_two_final_states() {
    assert!(ends_with_one_key(Two::Lost(0), true));
}

#[cfg(feature = "cheat")]
#[test]
fn a_party_under_a_new_draw_is_repaired_from_two_final_states() {
    assert!(ends_with_one_key(Two::Lost(1), true));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_a_late_or_restarted_party_ends_with_the_key() {
    assert!(ends_with_one_key(Two::Late, true));
    assert!(ends_with_one_key(Two::Restarted, true));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_the_first_coordinator_repairs_a_lost_party_from_its_replies() {
    assert!(ends_with_one_key(Two::Lost(0), false));
    assert!(ends_with_one_key(Two::Lost(1), false));
}

#[cfg(feature = "cheat")]
#[test]
fn parties_repaired_in_turn_finish_under_a_coordinator_that_takes_over() {
    // Each honest party loses its purpose seed, is repaired and restarts, so no honest disk holds a mark.
    let (purpose, mut parties) = keygen_parties(SEEDS);
    let mut c = first_coordinator(&purpose);
    assert!(drive_keygen(&mut Meter::new(4), &mut c, &mut parties, &mut vec![None; 4]).done);
    let pk = Keys::decode(&parties[0].stored().unwrap()).unwrap().pk.clone();
    parties[3].cheat(Lie::Silent(Step::Hello));
    for l in 0..3 {
        parties[l] = lost(&purpose, &parties[l], l, 1);
        finish(&mut c, &mut parties, l);
        parties[l] = Party::restore(l, &purpose, &secret(l), &parties[l].disk().encode()).unwrap();
        assert!(one_key(&parties, &pk) && parties[l].disk().marked.is_none(), "the repair of party {l}");
    }
    let mut next = taking_over(&purpose, 1);
    assert!(drive_keygen(&mut Meter::new(4), &mut next, &mut parties, &mut vec![None; 4]).done);
    // The coordinator that took over now repairs from its own replies and the commits that it was shown.
    parties[1] = lost(&purpose, &parties[1], 1, 2);
    finish(&mut next, &mut parties, 1);
    assert!(one_key(&parties, &pk));
}

#[test]
fn a_repair_ends_though_each_party_restarts_before_each_request() {
    let (purpose, mut parties) = keygen_parties(SEEDS);
    let mut c = first_coordinator(&purpose);
    assert!(drive_keygen(&mut Meter::new(4), &mut c, &mut parties, &mut vec![None; 4]).done);
    let pk = Keys::decode(&parties[0].stored().unwrap()).unwrap().pk.clone();
    parties[0] = lost(&purpose, &parties[0], 0, 1);
    assert!(c.repair(0));
    for _ in 0..40 {
        let deliver = c.status() == Status::Deliver;
        if !deliver && c.status() != Status::Going {
            break;
        }
        for (p, m) in if deliver { c.deliveries() } else { c.requests() } {
            parties[p] = Party::restore(p, &purpose, &secret(p), &parties[p].disk().encode()).unwrap();
            match (deliver, p) {
                (true, 3) => c.delivered(p, &common::names(&parties[p], &m), Err(Abort::Link)),
                (true, _) => c.delivered(p, &common::names(&parties[p], &m), parties[p].finish(&m)),
                (false, 3) => c.take(p, Err(Abort::Link)),
                (false, _) => c.take(p, parties[p].answer(&m)),
            }
        }
    }
    for i in 0..3 {
        parties[i] = Party::restore(i, &purpose, &secret(i), &parties[i].disk().encode()).unwrap();
    }
    assert!(one_key(&parties, &pk));
}
