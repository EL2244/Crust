//! Sessions on the engine that multiplies by carries: stock verifiers accept, and the two kinds of session stay apart.
mod common;

use common::lies::{MOD_P, add, watch};
use common::view::holds_the_key;
use common::{
    Ended, Group, LOPSIDED, STANDARD, batch, committee, consent, keygen, lucky, reshare, run, sign, spend,
};
use harness::seed::Seeds;
use harness::{Meter, Phase, stock};
use moulin_unaided::engine::{Carried, Engine, Lattice, Plain, PlainCarried};
use moulin_unaided::{Abort, Batch, CARRIED, Crs, Join, Keygen, Prepare, Reshare, Task};

const SEEDS: Seeds = Seeds::Fixed("carries");

#[test]
fn committees_sign_on_the_engine_with_carries() {
    for (t, n, set) in [(2, 3, STANDARD), (3, 5, LOPSIDED), (7, 10, STANDARD)] {
        let outcome = run::<Carried>(&mut Meter::new(n), t, n, set, 1, 4, SEEDS).unwrap();
        stock::assert_refused(&outcome.public_key, b"", b"another message", &outcome.signatures[0]);
    }
}

/// A key does not depend on the way in which its sessions multiply.
#[test]
fn a_key_moves_and_signs_under_both_ways_to_multiply() {
    let (mut meter, mut crs) = (Meter::new(7), Crs::new());
    let old = lucky(|n| keygen::<Lattice>(&mut meter, &mut crs, (2, 3), STANDARD, SEEDS, n)).unwrap();
    let new = lucky(|n| reshare::<Carried>(&mut meter, &mut crs, &old, &[1, 3], (3, 4), SEEDS, n)).unwrap();
    assert!(old.key.public_key() == new.key.public_key() && holds_the_key(&new, &[1, 2, 4], 15));
    assert!(!spend::<Carried>(&mut meter, &mut crs, &new, 1, 4, SEEDS).unwrap().signatures.is_empty());
    assert!(!spend::<Plain>(&mut meter, &mut crs, &new, 1, 4, SEEDS).unwrap().signatures.is_empty());
}

fn group(crs: &mut Crs) -> Group {
    lucky(|n| keygen::<PlainCarried>(&mut Meter::new(3), crs, (2, 3), STANDARD, SEEDS, n)).unwrap()
}

/// Whether a party on engine E starts on the tasks of a coordinator on engine F.
fn starts<E: Engine, F: Engine>(crs: &mut Crs, group: &Group) -> [Option<Abort>; 4] {
    let (fresh, (identities, new)) = ([5; 64], committee(2, 2, STANDARD, SEEDS, 1));
    crs.prepare_keygen(&group.committee).unwrap();
    let task = Keygen::<F>::coordinator(&group.committee).unwrap().1;
    let key = Keygen::<E>::party(crs, &group.identities[0], &group.committee, &task, fresh).err();
    crs.prepare_batch(&group.committee, &group.key, &[1, 2], 4).unwrap();
    let task = Batch::<F>::coordinator(&group.committee, &group.key, &[1, 2], 4).unwrap().1;
    let batch = Batch::<E>::party(crs, &group.identities[0], &group.shares[0], &task, fresh).err();
    crs.prepare_reshare(&group.committee, &group.key, &[1, 2]).unwrap();
    let task = Reshare::<F>::coordinator(&group.committee, &group.key, &[1, 2], &new).unwrap().1;
    let (share, given) = (&group.shares[0], consent(&group.shares[0], &new));
    let old = Reshare::<E>::party(crs, &group.identities[0], share, &new, &given, &task, fresh).err();
    let join = Join::<E>::party(&identities[0], &group.committee, &group.key, &new, &task, fresh).err();
    [key, batch, old, join]
}

/// Row 0 of Table 1 in proofs/engine-carries.md: the task names the way to multiply.
#[test]
fn a_party_refuses_a_task_of_the_other_kind() {
    let mut crs = Crs::new();
    let group = group(&mut crs);
    assert_eq!(starts::<Carried, Lattice>(&mut crs, &group), [Some(Abort::Task); 4]);
    assert_eq!(starts::<Lattice, Carried>(&mut crs, &group), [Some(Abort::Task); 4]);
    assert_eq!(starts::<Carried, Carried>(&mut crs, &group), [None; 4]);
    assert_eq!(starts::<Lattice, Lattice>(&mut crs, &group), [None; 4]);
    let task = Batch::<Carried>::coordinator(&group.committee, &group.key, &[1, 2], 4).unwrap().1;
    assert!(Task::read(CARRIED, &task).is_some() && CARRIED == *b"moulin-c");
}

/// C1 still reads the whole task of a resharing.
#[test]
fn a_resharing_to_another_committee_is_refused() {
    let mut crs = Crs::new();
    let (group, new, other) =
        (group(&mut crs), committee(2, 2, STANDARD, SEEDS, 1).1, committee(2, 2, STANDARD, SEEDS, 2).1);
    crs.prepare_reshare(&group.committee, &group.key, &[1, 2]).unwrap();
    let task = Reshare::<Carried>::coordinator(&group.committee, &group.key, &[1, 2], &other).unwrap().1;
    let start = |to| {
        let (share, given) = (&group.shares[0], consent(&group.shares[0], to));
        Reshare::<Carried>::party(&crs, &group.identities[0], share, to, &given, &task, [5; 64]).err()
    };
    assert_eq!([start(&new), start(&other)], [Some(Abort::Task), None]);
}

/// A batch of 2 of 3 under a change of the reply to round 3 for its first signer, or for both.
fn replied(crs: &mut Crs, group: &Group, all: bool, change: fn(&mut Vec<u8>)) -> Result<usize, Ended> {
    let mut meter = Meter::new(3);
    watch(&mut meter, move |hop, message| {
        if hop.phase == Phase::Offline && !hop.from_party && hop.step == 4 && (all || hop.party == 0) {
            change(message)
        }
    });
    let (mut ready, mut signed) = (batch::<PlainCarried>(&mut meter, crs, group, &[1, 2], 12, SEEDS, 0)?, 0);
    for number in ready.coordinator.left() {
        for signature in sign(&mut meter, &mut ready, &[number], b"message")? {
            stock::assert_verifies(group.key.public_key(), b"", b"message", &signature);
            signed += 1;
        }
    }
    Ok(signed)
}

/// The byte at which the carries begin in a reply: a batch of 12 attempts opens 62,716 squares for each.
const CARRIES: usize = (44 * 62_716 * 12usize).div_ceil(8);

/// Rows 12 and 14 in a batch. A false square or carry ends it at the final check or before, or the attempts that
/// read it give no signature. Each signature that comes is verified.
#[test]
fn false_squares_and_carries_give_no_signature() {
    let mut crs = Crs::new();
    let group = group(&mut crs);
    let honest = replied(&mut crs, &group, true, |_| ()).unwrap();
    assert!(honest >= 3);
    let square = replied(&mut crs, &group, true, |m| add(m, 0, MOD_P, 7, 1)).unwrap_err();
    assert!([Abort::OpenedValue, Abort::Openings].map(|abort| Ended::all(2, abort)).contains(&square));
    // Among two signers a carry is one bit, so a pair takes 2,048 bytes, and the first signer holds 15 pairs.
    let first = |m: &mut Vec<u8>| m[CARRIES] ^= 1;
    let many = |m: &mut Vec<u8>| m[CARRIES..].iter_mut().step_by(2_048).take(14).for_each(|b| *b ^= 1);
    assert_eq!(replied(&mut crs, &group, false, first), Err(Ended::all(2, Abort::Openings)));
    assert_eq!(replied(&mut crs, &group, false, many), Err(Ended::all(2, Abort::Openings)));
    // These two pass the batch and spoil attempts.
    assert_eq!(replied(&mut crs, &group, false, |m| m[CARRIES + 5 * 2_048] ^= 1), Ok(0));
    let some = replied(&mut crs, &group, false, |m| m[CARRIES + 6 * 2_048] ^= 1).unwrap();
    assert!(0 < some && some < honest);
    // A false carry on a product of bits gives an opened value that is no bit.
    let bit = replied(&mut crs, &group, false, |m| m[CARRIES + 14 * 2_048] ^= 1);
    assert_eq!(bit, Err(Ended::Coordinator(Abort::OpenedValue)));
}
