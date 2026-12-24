//! The other sessions of unaided Moulin refuse key sets 5 and 6, at the coordinator and at the parties, each beside a twin.
mod common;

use common::forged;
use common::unaided::{STANDARD, committee, consent, keygen, lucky};
use harness::Meter;
use harness::seed::Seeds;
use moulin_block::suite::Ten;
use moulin_block::{BLOCKS, Block, Tables, WIDE_BLOCKS};
use moulin_mpc::hash::encode_owned;
use moulin_unaided::engine::Plain;
use moulin_unaided::share::key_hash;
use moulin_unaided::{Abort, Crs, GroupKey, Join, Kind, NAME, Prepare, Reshare, Secret, Share, Task};

#[test]
fn batches_refuse_it() {
    for (set, due) in [(STANDARD, None), (BLOCKS, Some(Abort::Task)), (WIDE_BLOCKS, Some(Abort::Task))] {
        let made =
            |n| keygen::<Plain>(&mut Meter::new(2), &mut Crs::new(), (2, 2), set, Seeds::Fixed("kinds"), n);
        let group = lucky(made).unwrap();
        let (committee, key) = (&group.committee, &group.key);
        assert_eq!(moulin_unaided::Batch::<Plain>::coordinator(committee, key, &[1, 2], 4).err(), due);
        assert_eq!(committee.params(2).err(), due);
        let (mut crs, own, share) = (Crs::new(), &group.identities[0], &group.shares[0]);
        crs.prepare_batch(committee, key, &[1, 2], 4).unwrap();
        let four = moulin_unaided::Batch::<Plain>::party(&crs, own, share, &forged(&group, 2, 4), [0; 64]);
        assert_eq!(four.err(), due);
    }
}

#[test]
fn a_resharing_keeps_the_key_set() {
    let seeds = Seeds::Fixed("moves");
    for (from, to) in [(5, 5), (6, 6), (5, 0), (0, 5), (5, 6), (6, 5)] {
        let group =
            lucky(|n| keygen::<Plain>(&mut Meter::new(2), &mut Crs::new(), (2, 2), from, seeds, n)).unwrap();
        let ((joining, new), old, key) = (committee(2, 2, to, seeds, 1), &group.committee, &group.key);
        let due = (from != to).then_some(Abort::Task);
        assert_eq!(Reshare::<Plain>::coordinator(old, key, &[1, 2], &new).err(), due);
        let task = Task {
            design: NAME,
            kind: Kind::Reshare,
            attempts: 0,
            committee: key.committee,
            signers: vec![1, 2],
            name: Some(key.name),
            resharing: Some([new.hash(), key_hash(&key.key)]),
        };
        let (mut crs, task) = (Crs::new(), task.write());
        crs.prepare_reshare(old, key, &[1, 2]).unwrap();
        let (share, given) = (&group.shares[0], consent(&group.shares[0], &new));
        let gives = Reshare::<Plain>::party(&crs, &group.identities[0], share, &new, &given, &task, [0; 64]);
        let joins = Join::<Plain>::party(&joining[0], old, key, &new, &task, [0; 64]);
        assert_eq!([gives.err(), joins.err()], [due; 2]);
    }
}

/// Key set 5 serves up to 40 signers, and key set 6 serves any number under its own parameters.
#[test]
fn a_key_meets_one_parameter_set() {
    let (tables, all) = (Tables::<Ten>::new(Crs::new()), Vec::from_iter(1..=41));
    for (set, due) in [(BLOCKS, [true, true, false]), (WIDE_BLOCKS, [true; 3])] {
        let made =
            |n| keygen::<Plain>(&mut Meter::new(41), &mut Crs::new(), (2, 41), set, Seeds::Fixed("one"), n);
        let group = lucky(made).unwrap();
        let opens = |t: usize| {
            Block::<Plain, Ten>::coordinator(&tables, &group.committee, &group.key, &all[..t]).is_ok()
        };
        assert_eq!([2, 40, 41].map(opens), due);
    }
    let keys = Vec::from_iter((0..41).map(|i| moulin_unaided::Identity::new([i; 64]).public_key().to_vec()));
    let made = |t, set| moulin_unaided::Committee::new(t, set, &keys, [0; 32], 0).is_some();
    assert_eq!(
        [made(40, BLOCKS), made(41, BLOCKS), made(41, WIDE_BLOCKS), made(41, 7)],
        [true, false, true, false]
    );
}

/// At a party of 2 of 42, a block and a resharing take up to 40 signers at key set 5, and all at key set 6. The share
/// serves the test of the task alone.
#[test]
fn parties_count_the_signers_of_blocks_and_resharings() {
    let (seeds, all) = (Seeds::Fixed("count"), Vec::from_iter(1..=42));
    let base =
        lucky(|n| keygen::<Plain>(&mut Meter::new(2), &mut Crs::new(), (2, 2), BLOCKS, seeds, n)).unwrap();
    let mut tables = Tables::<Ten>::new(Crs::new());
    let whole = committee(2, 42, BLOCKS, seeds, 0).1;
    let key = GroupKey { committee: whole.hash(), ..base.key.clone() };
    tables.crs().prepare_batch(&whole, &key, &all, 8).unwrap();
    tables.crs().prepare_reshare(&whole, &key, &all).unwrap();
    for (set, count) in [BLOCKS, WIDE_BLOCKS].into_iter().flat_map(|set| [2, 40, 41, 42].map(|t| (set, t))) {
        let ((own, old), (joining, new)) = (committee(2, 42, set, seeds, 0), committee(2, 2, set, seeds, 1));
        let (key, held) = (GroupKey { committee: old.hash(), ..base.key.clone() }, &base.shares[0]);
        let (mod_p, mod_q, keys) =
            (held.mod_p().clone(), held.mod_q().clone(), Secret::new(vec![7; 32 * 42]));
        let share = Share::from_parts(key.clone(), old.clone(), 1, mod_p, mod_q, keys);
        let task = |kind, attempts, resharing| {
            let (signers, name) = (all[..count].to_vec(), Some(key.name));
            Task { design: NAME, kind, attempts, committee: key.committee, signers, name, resharing }
        };
        let (mut block, moved) = (
            task(Kind::Batch, 10, None).parts(),
            task(Kind::Reshare, 0, Some([new.hash(), key_hash(&key.key)])).write(),
        );
        block[1] = vec![5];
        let ends = [
            Block::<Plain, Ten>::party(&tables, &own[0], &share, &encode_owned(&block), [0; 64]).err(),
            tables.prepare(&old, &key, &all[..count]).err(),
            Reshare::<Plain>::party(
                tables.crs(),
                &own[0],
                &share,
                &new,
                &consent(&share, &new),
                &moved,
                [0; 64],
            )
            .err(),
            Join::<Plain>::party(&joining[0], &old, &key, &new, &moved, [0; 64]).err(),
        ];
        assert_eq!(ends, [(set == BLOCKS && count > 40).then_some(Abort::Task); 4], "{set} {count}");
    }
}
