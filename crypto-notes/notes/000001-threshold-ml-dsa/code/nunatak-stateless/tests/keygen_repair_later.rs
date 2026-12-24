//! Repair after the run (proofs/stateless-keygen.md, section 2, "Repair"): a party that finished and then lost its
//! writes or its purpose seed is repaired, also after the repair of another party, and pairs with all others.
mod common;

use common::{drive_keygen, first_coordinator, keygen_parties};
use harness::Meter;
use harness::seed::Seeds;
use nunatak_stateless::ext;
use nunatak_stateless::keygen::Party;
#[cfg(feature = "cheat")]
use nunatak_stateless::keygen::{Lie, Step};
use nunatak_stateless::keys::Keys;

const SEEDS: Seeds = Seeds::Fixed("keygen repair after the run");

/// A run in which party 2 misses the run (missed) or finishes it and then loses its writes; then its repair.
/// Whether the coordinator took the repair, whether it ended, and whether party 2's repaired keys fit party 0's.
#[cfg(feature = "cheat")]
fn repair_two(missed: bool) -> (bool, bool, bool) {
    let (purpose, mut parties) = keygen_parties(SEEDS);
    if missed {
        parties[2].cheat(Lie::Silent(Step::Hello));
    }
    let mut meter = Meter::new(4);
    let mut c = first_coordinator(&purpose);
    let mut stored = vec![None; 4];
    assert!(drive_keygen(&mut meter, &mut c, &mut parties, &mut stored).done);
    assert_eq!(stored[2].is_some(), !missed);
    let (_, sk) = ext::identity(&SEEDS.get("identity", 2, 0));
    parties[2] = Party::after_loss(2, &purpose, &sk, &parties[2].disk().encode()).unwrap();
    stored[2] = None;
    if !c.repair(2) {
        return (false, false, false);
    }
    let g = drive_keygen(&mut meter, &mut c, &mut parties, &mut stored);
    let fits = match (&stored[2], parties[0].stored()) {
        (Some(a), Some(b)) => {
            let (a, b) = (Keys::decode(a).unwrap(), Keys::decode(&b).unwrap());
            a.kd == b.kd
                && a.pk == b.pk
                && a.pieces[1] == b.pieces[1]
                && a.pair[0] == b.pair[2]
                && a.pair[0] != [0; 32]
        }
        _ => false,
    };
    (true, g.done, fits)
}

#[cfg(feature = "cheat")]
#[test]
fn a_party_that_lost_its_writes_after_the_run_is_repaired() {
    let (taken, done, fits) = repair_two(false);
    assert!(taken && done && fits, "repair taken {taken}, ended {done}, keys fit {fits}");
}

/// The twin: the same party, with the same loss, before the run, is repaired.
#[cfg(feature = "cheat")]
#[test]
fn a_party_that_lost_its_writes_before_the_run_is_repaired() {
    let (taken, done, fits) = repair_two(true);
    assert!(taken && done && fits, "repair taken {taken}, ended {done}, keys fit {fits}");
}

/// Party 3 misses the run and is repaired; then party 2 loses its writes after the run and is repaired. Party 3, which
/// never ran part B, pairs with it as the others do.
#[cfg(feature = "cheat")]
#[test]
fn two_parties_repaired_in_turn_pair_with_each_other() {
    let (purpose, mut parties) = keygen_parties(SEEDS);
    parties[3].cheat(Lie::Silent(Step::Hello));
    let mut meter = Meter::new(4);
    let mut c = first_coordinator(&purpose);
    let mut stored = vec![None; 4];
    assert!(drive_keygen(&mut meter, &mut c, &mut parties, &mut stored).done);
    parties[3].honest();
    assert!(c.repair(3));
    assert!(drive_keygen(&mut meter, &mut c, &mut parties, &mut stored).done, "the first repair ends");
    let (_, sk) = ext::identity(&SEEDS.get("identity", 2, 0));
    // Party 2 lost its purpose seed too, and draws a new one under a higher draw number.
    parties[2] = Party::redraw(2, &purpose, &sk, 1, &[5; 32]).unwrap();
    stored[2] = None;
    let taken = c.repair(2);
    assert!(taken, "the coordinator takes the repair of a party that finished the run");
    let g = drive_keygen(&mut meter, &mut c, &mut parties, &mut stored);
    let two = stored[2].as_ref().map(|b| Keys::decode(b).unwrap());
    let mut pairs = Vec::new();
    for j in [0, 1, 3] {
        let k = parties[j].stored().map(|b| Keys::decode(&b).unwrap());
        let ok = match (&two, &k) {
            (Some(a), Some(b)) => a.pair[j] != [0; 32] && a.pair[j] == b.pair[2],
            _ => false,
        };
        pairs.push((j, ok));
    }
    println!(
        "second repair ended {}; party 2 stored {}; refusals {:?}; pair keys of party 2 {pairs:?}",
        g.done,
        two.is_some(),
        g.refusals
    );
    assert!(g.done && pairs.iter().all(|p| p.1), "pair keys of party 2: {pairs:?}");
}

/// The twin of the test above without the first repair: party 2 alone loses its writes and its purpose seed after
/// the run, and is repaired under a new one.
#[test]
fn one_party_repaired_after_the_run_under_a_new_seed_pairs_with_all() {
    let (purpose, mut parties) = keygen_parties(SEEDS);
    let mut meter = Meter::new(4);
    let mut c = first_coordinator(&purpose);
    let mut stored = vec![None; 4];
    assert!(drive_keygen(&mut meter, &mut c, &mut parties, &mut stored).done);
    let (_, sk) = ext::identity(&SEEDS.get("identity", 2, 0));
    parties[2] = Party::redraw(2, &purpose, &sk, 1, &[5; 32]).unwrap();
    stored[2] = None;
    assert!(c.repair(2), "the coordinator takes the repair of a party that finished the run");
    let g = drive_keygen(&mut meter, &mut c, &mut parties, &mut stored);
    let two = stored[2].as_ref().map(|b| Keys::decode(b).unwrap());
    let mut pairs = Vec::new();
    for j in [0, 1, 3] {
        let k = parties[j].stored().map(|b| Keys::decode(&b).unwrap());
        let ok = match (&two, &k) {
            (Some(a), Some(b)) => a.pair[j] != [0; 32] && a.pair[j] == b.pair[2],
            _ => false,
        };
        pairs.push((j, ok));
    }
    println!(
        "repair ended {}; party 2 stored {}; refusals {:?}; pairs {pairs:?}",
        g.done,
        two.is_some(),
        g.refusals
    );
    assert!(g.done && pairs.iter().all(|p| p.1), "pair keys of party 2: {pairs:?}");
}
