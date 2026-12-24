//! One party changes its messages, in every round of every phase. A change that the protocol can see ends the phase,
//! and the findings blame that party alone.
#![allow(clippy::result_large_err)]
mod common;
use common::*;
use harness::{Meter, Phase};
use moulin_core::field::Fp;
use moulin_core::fips::LEN_L;
use moulin_core::pack::{Vector, len, read_values, write_values};
use moulin_majority::Abort;
use moulin_majority::committee::{Shared, Task};
use moulin_majority::coordinator::{Failure, complaints};
use moulin_majority::key::{ROWS, WIDE};
use moulin_majority::suite::{D, DQ};
use std::sync::atomic::{AtomicUsize, Ordering};

static LIVE: AtomicUsize = AtomicUsize::new(0);

/// Batches in which one party flips one bit, for each round. A batch may pass only where bears says so.
fn batches(n: usize, task: fn(&Shared) -> Task, machine: usize, bears: fn(usize, isize) -> bool) {
    let (mut world, shared) = keyed("batch cheats", 3, n);
    let task = task(&shared);
    // A party that does not multiply sends nothing in rounds 5 to 15 of a plain batch.
    let idle = |step: usize| task.group.k == 0 && machine == 3 && (5..15).contains(&step);
    for (step, place) in
        sweep(0..if task.group.k == 0 { 19 } else { 20 }, false).into_iter().filter(|x| !idle(x.0))
    {
        let (mut meter, flipped) = flipping(2 * n, Phase::Offline, step, machine, true, place);
        let out = world.prepare(&mut meter, &shared, 0, task.clone());
        let flipped = flipped.load(Ordering::Relaxed);
        match out {
            Err(found) => assert_sound(&found, &[if flipped { machine as u8 + 1 } else { 0 }]),
            Ok(_) => assert!(!flipped || bears(step, place), "machine {machine}, step {step}, place {place}"),
        }
    }
}

/// What a rounding party may change unseen: in round 1 a commitment to a seed, and at the end of round 3 a rounding,
/// if the audit does not draw that candidate; at the end of round 2 a commitment that only a failure opens.
fn rounder_bears(step: usize, place: isize) -> bool {
    step == 0 && place != 0 || (step == 1 || step == 2) && place == -1
}

#[test]
fn a_plain_batch_names_a_dealer_that_changes_a_message() {
    batches(4, |on| plain(on, &[1, 2, 3, 4]), 1, rounder_bears);
}

#[test]
fn a_plain_batch_names_a_holder_that_changes_a_message() {
    batches(4, |on| plain(on, &[1, 2, 3, 4]), 3, |step, _| step == 1);
}

fn packed(on: &Shared) -> Task {
    Task::batch(on, &[1, 2, 3, 4, 5], 4, 2, 3).unwrap()
}

#[test]
fn a_packed_batch_names_a_holder_that_changes_a_message() {
    batches(5, packed, 1, rounder_bears);
}

#[test]
fn a_packed_batch_names_a_party_without_outputs_that_changes_a_message() {
    batches(5, packed, 4, |step, place| step == 1 && place == -1);
}

/// The findings of a batch in which this machine flips a bit at this step and place, or None if it passes.
fn flip(
    world: &mut run::World,
    on: &Shared,
    task: &Task,
    step: usize,
    machine: usize,
    place: usize,
) -> Option<String> {
    let mut meter = flipping(world.nodes.len(), Phase::Offline, step, machine, true, place as isize).0;
    world.prepare(&mut meter, on, 0, task.clone()).err().map(|found| told(&found))
}

/// A dealer changes a value at the start, in the middle and near the end of each vector of dealt points. Some
/// end in a blind, but the plain vector mod q of a plain deal and the packed vector mod q end in a coin.
fn false_deals(t: usize, task: fn(&Shared) -> Task, machine: usize, vectors: usize) {
    let (mut world, shared) = keyed("false deals", t, 5);
    let (task, mut start) = (task(&shared), 0);
    for vector in deal_fields(&world, &task).iter().flat_map(|field| field.sent(machine)).take(vectors) {
        for place in [start, start + vector.len() / 2, start + vector.len() - 3] {
            let named = format!("named [{}] disputes [] silent []", machine + 1);
            assert_eq!(flip(&mut world, &shared, &task, 1, machine, place), Some(named), "byte {place}");
        }
        start += vector.len();
    }
}

#[test]
fn a_false_point_in_a_plain_deal_is_named() {
    false_deals(5, |on| plain(on, &[1, 2, 3, 4, 5]), 0, 4);
}

#[test]
fn a_false_point_in_a_packed_deal_is_named() {
    false_deals(3, packed, 4, 3);
}

#[test]
fn a_false_cover_passes_only_where_no_value_uses_it() {
    // After 1,408 dealings of covers for the mixer come 352 for each candidate, which serve only if it is live.
    let (mut world, shared) = keyed("false covers", 3, 5);
    let task = packed(&shared);
    let (start, mut passed) = (len(&deal_fields(&world, &task)[0].sent(0)[..3]), 0);
    for c in 0..8 {
        let found = flip(&mut world, &shared, &task, 1, 0, start + (1_408 + 352 * c + 100) * 11 / 2);
        let live = world.nodes[1].prepare.as_ref().is_none_or(|party| party.early().audit.live.contains(&c));
        assert_eq!(found, live.then(|| "named [1] disputes [] silent []".into()), "candidate {c}");
        passed += !live as usize;
    }
    assert!(0 < passed && passed < 8);
    assert!(
        [0, 1_000, 5_000, 40_000]
            .iter()
            .all(|g| flip(&mut world, &shared, &task, 1, 0, start + g * 11 / 2).is_some())
    );
}

#[test]
fn each_vector_of_the_last_list_is_tested() {
    // A test that is left out would let the false entry reach the parties, and end in disputes on its tags.
    let ((mut world, shared), p, q) =
        (keyed("last list", 3, 5), Vector::values(D).len(), Vector::values_q(DQ).len());
    for (task, step, machine, places) in [
        (plain(&shared, &[1, 2, 3, 4]), 15, 2, vec![0, p, p + q, 2 * p + q, 3 * p + q, 4 * p + q]),
        (packed(&shared), 16, 2, vec![0, p, 2 * p, 3 * p, 4 * p, 5 * p, 6 * p, 7 * p]),
        (packed(&shared), 16, 4, vec![0, p, 2 * p]),
    ] {
        for place in places {
            let named = format!("named [{}] disputes [] silent []", machine + 1);
            assert_eq!(
                flip(&mut world, &shared, &task, step, machine, place),
                Some(named),
                "step {step}, byte {place}"
            );
        }
    }
}

#[test]
fn points_of_the_last_claim_must_fit() {
    // Party 3 adds 1 to its point of x and y to its point of z. A curve of degree 2 through the points keeps x y = z.
    let ((mut world, shared), mut meter, mut ys) = (keyed("last list", 3, 3), Meter::new(6), Vec::new());
    let (p, at) = (Vector::values(D).len(), Vector::values(D).len() + Vector::values_q(DQ).len());
    meter.tamper(move |hop, mut message| {
        if hop.step == 15 && hop.from_party {
            let mut xyz = read_values::<Fp>(&message[at..at + 3 * p]);
            ys.push(xyz[D..2 * D].to_vec());
            if hop.party == 2 {
                let y = opened(&[1, 2, 3], 1, &Vec::from_iter(ys.iter().map(|y| &y[..])));
                xyz[0] = xyz[0] + Fp::ONE;
                (0..D).for_each(|c| xyz[2 * D + c] = xyz[2 * D + c] + y[c]);
                message[at..at + 3 * p].copy_from_slice(&write_values(&xyz));
            }
        }
        Some(message)
    });
    let found = world.prepare(&mut meter, &shared, 0, plain(&shared, &[1, 2, 3])).err().unwrap();
    assert_eq!(told(&found), "named [3] disputes [] silent []");
}

#[test]
fn masks_for_a_new_committee_must_fit_its_degree() {
    let (mut world, shared) = keyed("new masks", 3, 3);
    let (next, mut meter) = (world.committee(3, 3, 3), flipping(6, Phase::Reshare, 1, 0, true, -100).0);
    let out = world.reshare(&mut meter, &shared, 0, &[1, 2, 3], &next, 3);
    assert!(matches!(out, Err(Failure::Abort(Abort::Inconsistent))));
}

#[test]
fn false_squares_end_a_batch_at_once() {
    let (mut world, shared) = keyed("squares", 3, 5);
    for task in [plain(&shared, &[1, 2, 3]), packed(&shared)] {
        let mut meter = Meter::new(10);
        meter.tamper(|hop, mut message| {
            if (hop.step, hop.party, hop.from_party) == (2, 0, true) {
                (0..40).for_each(|k| message[11 * k] ^= 1);
            }
            Some(message)
        });
        let found = world.prepare(&mut meter, &shared, 0, task).err().unwrap();
        assert_eq!(
            (told(&found).as_str(), meter.of(Phase::Offline).rounds),
            ("named [1] disputes [] silent []", 4)
        );
    }
}

#[test]
fn a_complaint_names_another_party_of_the_set() {
    let (mut world, shared) = keyed("complaints", 3, 4);
    for (byte, due) in [
        (1, "named [] disputes [(2, 1)] silent []"),
        (2, "named [2] disputes [] silent []"),
        (4, "named [2] disputes [] silent []"),
    ] {
        let mut meter = Meter::new(8);
        meter.tamper(move |hop, message| {
            Some(if (hop.step, hop.party, hop.from_party) == (1, 1, true) { vec![byte] } else { message })
        });
        assert_eq!(
            told(&world.prepare(&mut meter, &shared, 0, plain(&shared, &[1, 2, 3])).err().unwrap()),
            due
        );
    }
}

#[test]
fn a_change_on_the_way_to_a_party_ends_a_packed_batch() {
    let (mut world, shared) = keyed("packed replies", 3, 5);
    for (step, place) in sweep(1..21, true).into_iter().map(|(s, p)| (s, if p == 0 { 4 } else { p })) {
        let out = world.prepare(
            &mut flipping(10, Phase::Offline, step, 0, false, place).0,
            &shared,
            0,
            packed(&shared),
        );
        assert!(world.nodes[0].batch.is_none() && (out.is_err() || step == 20), "step {step}, place {place}");
    }
}

/// A batch at 3 of 3 in which party 2 changes these bits at this byte of each listed candidate's part of a field. The
/// field holds eight parts of this size, and ends the message of this step. It gives the live candidates if it passes.
fn candidates(step: usize, size: usize, changed: Vec<usize>, byte: usize, bits: u8) -> Option<Vec<usize>> {
    let (mut world, shared) = keyed("audit", 3, 3);
    let mut meter = Meter::new(6);
    meter.tamper(move |hop, mut message| {
        if (hop.step, hop.party, hop.from_party) == (step, 1, true) {
            let start = message.len() - 8 * size;
            changed.iter().for_each(|c| message[start + size * c + byte] ^= bits);
        }
        Some(message)
    });
    match world.prepare(&mut meter, &shared, 0, plain(&shared, &[1, 2, 3])) {
        Ok(_) => Some(world.nodes[0].prepare.as_ref().unwrap().early().audit.live.clone()),
        Err(found) => {
            assert_eq!(told(&found), "named [2] disputes [] silent []");
            None
        }
    }
}

#[test]
fn the_audit_sees_just_the_candidates_that_it_draws() {
    let live = candidates(2, 8_096, vec![], 0, 0).unwrap();
    assert_eq!(live.len(), 4);
    for c in 0..8 {
        // An error of 1,024 in one rounded value, and a false commitment to a seed.
        assert_eq!(candidates(2, 8_096, vec![c], 1, 4).is_some(), live.contains(&c), "rounding of {c}");
        assert_eq!(candidates(0, 192, vec![c], 0, 1).is_some(), live.contains(&c), "seed of {c}");
    }
    assert!(candidates(2, 8_096, (0..8).collect(), 1, 4).is_none());
    // The bound on a subset sum is 737 here, and honest rounding leaves about 40.
    let audited = (0..8).find(|c| !live.contains(c)).unwrap();
    assert!(candidates(2, 8_096, vec![audited], 1, 2).is_some(), "an error of 512 lies within the bound");
}

/// An online phase on four attempts at 3 of 4, in which party 2 flips a bit at each of these steps and places.
fn online(flips: Vec<(usize, isize)>) -> Result<usize, moulin_majority::select::Findings> {
    let (mut world, shared) = keyed("online cheats", 3, 4);
    let task = plain(&shared, &[1, 2, 3, 4]);
    let (mut batch, mut meter) =
        (world.prepare(&mut Meter::new(8), &shared, 0, task.clone()).ok().unwrap(), Meter::new(8));
    meter.tamper(move |hop, mut message| {
        for &(_, place) in
            flips.iter().filter(|flip| (hop.step, hop.party, hop.from_party) == (flip.0, 1, true))
        {
            let at = place.rem_euclid(message.len() as isize) as usize;
            message[at] ^= 1;
        }
        Some(message)
    });
    let numbers = batch.left();
    world
        .sign(&mut meter, &mut batch, 0, &task, &numbers, &run::framed(b"", b"m"))
        .map(|signatures| signatures.len())
}

#[test]
fn an_online_phase_ends_on_any_change() {
    assert!(online(vec![]).ok().unwrap() > 0, "the twin reaches round 6 and signs");
    for (step, place) in (0..6).flat_map(|step| [(step, 0), (step, -1)]) {
        let found = online(vec![(step, place)]).expect_err("the change is seen");
        assert_sound(&found, &[2]);
        // False points reach the decoder, false symbols name their sender, and false tags give a dispute.
        let tag = step == 0 || step < 5 && place == -1;
        assert_eq!(
            (found.disputes.len(), found.cheaters.len()),
            (tag as usize, (!tag && step == 2) as usize)
        );
        assert_eq!(found.misfit.is_some(), !tag && step != 2, "step {step}, place {place}");
    }
}

#[test]
fn a_complaint_comes_before_the_test_of_points() {
    let found = online(vec![(2, -1), (3, 0)]).unwrap_err();
    assert_eq!(told(&found), "named [] disputes [(4, 2)] silent []");
}

#[test]
fn a_complaint_after_the_commit_point_may_name_a_party_without_outputs() {
    // Party 5 leaves a packed batch with its tags on the commit point, of which the last goes to party 3.
    let (mut world, shared) = keyed("late complaint", 3, 5);
    let found =
        world.prepare(&mut flipping(10, Phase::Offline, 17, 4, true, -1).0, &shared, 0, packed(&shared));
    assert_eq!(told(&found.err().unwrap()), "named [] disputes [(3, 5)] silent []");
}

#[test]
fn a_party_that_sends_no_field_is_heard_in_its_round() {
    // At 4 of 5 three parties deal and four sign. Party 4 sends the empty message in round 12.
    let (mut world, shared) = keyed("no dealer", 4, 5);
    let task = Task::batch(&shared, &[1, 2, 3, 4, 5], 4, 2, 4).unwrap();
    let found = world.prepare(&mut flipping(10, Phase::Offline, 10, 4, true, -1).0, &shared, 0, task.clone());
    assert_eq!(told(&found.err().unwrap()), "named [] disputes [(4, 5)] silent []");
    for (answer, due) in
        [(Some(vec![0, 0]), "named [4] disputes [] silent []"), (None, "named [] disputes [] silent [4]")]
    {
        let mut meter = Meter::new(10);
        meter.tamper(move |hop, message| {
            if (hop.step, hop.party, hop.from_party) == (11, 3, true) {
                answer.clone()
            } else {
                Some(message)
            }
        });
        assert_eq!(told(&world.prepare(&mut meter, &shared, 0, task.clone()).err().unwrap()), due);
    }
}

#[test]
fn a_complaint_on_a_last_reply_counts_only_as_a_pair() {
    let (_, shared) = keyed("complaints", 3, 4);
    let group = plain(&shared, &[1, 2, 3]).group;
    for answer in [&[1][..], &[2], &[4], &[1, 1], &[]] {
        let found = complaints(&group, &group.old, &[None, Some(answer.to_vec()), None]);
        let pair = if answer == [1] { "(2, 1)" } else { "" };
        assert_eq!(told(&found), format!("named [] disputes [{pair}] silent []"));
    }
}

#[test]
fn key_generation_ends_on_any_change() {
    let mut world = run::World::unsealed(4, harness::seed::Seeds::Fixed("keygen cheats"));
    let committee = world.committee(3, 0, 4);
    for (machine, (step, place)) in
        [1, 3].into_iter().flat_map(|m| sweep(0..28, m == 3).into_iter().map(move |x| (m, x)))
    {
        let (mut meter, flipped) = flipping(4, Phase::Keygen, step, machine, true, place);
        let out = forget(&mut world, 0..4).keygen_once(&mut meter, &committee, 0);
        let honest = matches!(out, Ok(_) | Err(Failure::Abort(Abort::Retry)));
        assert!(
            if flipped.load(Ordering::Relaxed) { out.is_err() } else { honest },
            "{machine}, {step}, {place}"
        );
    }
}

#[test]
fn each_random_sum_ties_the_shares_mod_q_to_the_key() {
    // Party 2 adds 1 to its term of round 24 at the mask of one random sum, so that this sum alone is false. The twin adds 0.
    for (row, more) in (0..ROWS).map(|row| (row, Fp::ONE)).chain([(0, Fp::ZERO)]) {
        let mut world = run::World::unsealed(3, harness::seed::Seeds::Fixed("keygen cheats"));
        let (committee, mut meter, size) =
            (world.committee(3, 0, 3), Meter::new(3), Vector::values(WIDE).len());
        meter.tamper(move |hop, mut message| {
            if (hop.step, hop.party, hop.from_party) == (23, 1, true) {
                let mut term = read_values::<Fp>(&message[..size]);
                term[LEN_L + row] = term[LEN_L + row] + more;
                message[..size].copy_from_slice(&write_values(&term));
            }
            Some(message)
        });
        match world.keygen(&mut meter, &committee, 0) {
            Err(Failure::Abort(abort)) => {
                assert!(abort == Abort::FalseRelation && more == Fp::ONE, "row {row}")
            }
            done => assert!(done.is_ok() && more == Fp::ZERO, "row {row}"),
        }
    }
}

#[test]
fn resharing_ends_on_any_change() {
    let (mut world, shared) = keyed("reshare cheats", 3, 4);
    let next = world.committee(3, 4, 4);
    for (machine, step, place) in
        [1, 5].into_iter().flat_map(|m| (0..7).flat_map(move |s| [(m, s, 0), (m, s, -1)]))
    {
        let (mut meter, flipped) = flipping(8, Phase::Reshare, step, machine, true, place);
        let out = forget(&mut world, 4..8).reshare(&mut meter, &shared, 0, &[1, 2, 3], &next, 4);
        assert!(
            out.is_ok() != flipped.load(Ordering::Relaxed),
            "machine {machine}, step {step}, place {place}"
        );
    }
}

#[test]
fn an_old_party_cannot_hand_on_a_false_share() {
    for mod_q in [false, true] {
        let (mut world, shared) = keyed("false share", 3, 4);
        shift_share(&mut world, 1, mod_q);
        let next = world.committee(3, 4, 4);
        let out = world.reshare(&mut Meter::new(8), &shared, 0, &[1, 2, 3], &next, 4);
        assert!(matches!(out, Err(Failure::Abort(Abort::Inconsistent))));
        assert!(world.reshare(&mut Meter::new(8), &shared, 0, &[1, 3, 4], &next, 4).is_ok());
    }
}

#[test]
fn a_silent_party_is_found() {
    let (mut world, shared) = keyed("silence", 3, 4);
    for from in [0, 5, 12, 17] {
        let mut meter = silencing(8, Phase::Offline, from, 2);
        let found = world.prepare(&mut meter, &shared, 0, plain(&shared, &[1, 2, 3, 4])).err().unwrap();
        assert_eq!(told(&found), "named [] disputes [] silent [3]", "from step {from}");
    }
}

/// A batch that fails its check through party 3, where party 2 changes its message of this step. Step 16 is the disclosure.
fn disclosure(step: usize, change: fn(&mut Vec<u8>)) -> String {
    let (mut world, shared) = keyed("audit", 3, 3);
    let mut meter = Meter::new(6);
    meter.tamper(move |hop, mut message| {
        match (hop.step, hop.party, hop.from_party) {
            (4, 2, true) => message[0] ^= 1,
            (at, 1, true) if at == step => change(&mut message),
            _ => {}
        }
        Some(message)
    });
    told(&world.prepare(&mut meter, &shared, 0, plain(&shared, &[1, 2, 3])).err().unwrap())
}

#[test]
fn disclosures_are_held_against_their_commitments() {
    assert_eq!(disclosure(16, |_| {}), "named [3] disputes [] silent []");
    assert_eq!(disclosure(16, |shown| shown[0] ^= 1), "named [2] disputes [] silent []");
    assert_eq!(disclosure(16, |shown| shown[8 * 64] ^= 1), "named [2] disputes [(1, 2)] silent []");
    assert_eq!(disclosure(16, |shown| shown.truncate(100)), "named [2] disputes [] silent []");
    assert_eq!(disclosure(16, |shown| *shown = vec![1]), "named [] disputes [(2, 1)] silent []");
    // The replay stops at the first round with a difference.
    assert_eq!(disclosure(6, |message| message[0] ^= 1), "named [3] disputes [] silent []");
    assert_eq!(disclosure(3, |message| message[0] ^= 1), "named [2] disputes [] silent []");
    // A seed that no audit has opened must meet its commitment too.
    let live = candidates(2, 8_096, vec![], 0, 0).unwrap()[0];
    LIVE.store(live, Ordering::Relaxed);
    assert_eq!(
        disclosure(0, |message| message[64 + 192 * LIVE.load(Ordering::Relaxed)] ^= 1),
        "named [2] disputes [] silent []"
    );
}

#[test]
fn a_replay_names_the_parties_of_the_first_round_that_differs() {
    let (mut world, shared) = keyed("first round", 5, 5);
    // Each pair is a machine and the step at which it changes the first value of its sum.
    for (changes, named) in
        [([(0, 5), (3, 5)], "[1, 4]"), ([(0, 6), (3, 5)], "[4]"), ([(0, 5), (3, 6)], "[1]")]
    {
        let mut meter = Meter::new(5);
        meter.tamper(move |hop, mut message| {
            if hop.from_party && changes.contains(&(hop.party, hop.step)) {
                message[0] ^= 1;
            }
            Some(message)
        });
        let found = world.prepare(&mut meter, &shared, 0, plain(&shared, &[1, 2, 3, 4, 5])).err().unwrap();
        assert_eq!(told(&found), format!("named {named} disputes [] silent []"));
    }
}

#[test]
fn packed_lists_of_one_degree_more_are_refused() {
    // The change is 0 at the first d + 1 parties, so the values at the slots stay, and only Fit sees it.
    let ((mut world, shared), p) = (keyed("last list", 3, 5), Vector::values(D).len());
    for at in [0, 2 * p] {
        let mut meter = Meter::new(10);
        meter.tamper(move |hop, mut message| {
            if hop.phase == Phase::Offline && hop.step == 16 && hop.from_party {
                let (x, mut v) = (hop.party as i64, read_values::<Fp>(&message[at..at + p]));
                v[0] = v[0] + Fp::from_i64(x * (x - 1) * (x - 2));
                message[at..at + p].copy_from_slice(&write_values(&v));
            }
            Some(message)
        });
        let found = world.prepare(&mut meter, &shared, 0, packed(&shared)).err().unwrap();
        assert_eq!(told(&found), "named [4, 5] disputes [] silent []");
    }
}
