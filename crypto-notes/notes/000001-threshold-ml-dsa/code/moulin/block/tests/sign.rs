//! Whole runs of honest parties end in signatures that stock verifiers accept, and C1 refuses tasks that do not fit.
mod common;

use common::unaided::lies::watch;
use common::unaided::view::{secret, seen};
use common::unaided::{
    Group, LOPSIDED, STANDARD, committee, counts, keygen, last_signers, lucky, reshare, sign, sign_key_file,
};
use common::{block, forged, run, spend};
use harness::seed::Seeds;
use harness::{Meter, Phase, stock};
use moulin_block::suite::{LARGE, SMALL, Ten};
use moulin_block::{BLOCKS, Block, Eighteen, Suite, Tables, WIDE_BLOCKS, read_task};
use moulin_mpc::hash::{encode_owned, spans};
use moulin_unaided::engine::{Lattice, Plain, long};
use moulin_unaided::{Abort, Batch, Crs, NAME, Prepare, Task};

/// The block of the specification on the plain engine. At each attempt the opened statistic is what the nonce, the key
/// and the noise give, and the response comes just if the test passes. An attempt at two signers signs with chance 0.58.
#[test]
fn the_block_takes_twenty_rounds_and_each_statistic_is_exact() {
    let (mut meter, mut crs, seeds) = (Meter::new(3), Crs::new(), Seeds::Fixed("block"));
    let group = lucky(|n| keygen::<Plain>(&mut meter, &mut crs, (2, 3), BLOCKS, seeds, n)).unwrap();
    let mut tables = Tables::<Eighteen>::new(crs);
    tables.prepare(&group.committee, &group.key, &[1, 3]).unwrap();
    let ready = block::<Plain, Eighteen>(&mut meter, &tables, &group, &[1, 3], seeds, 0).unwrap();
    assert_eq!(meter.of(Phase::Offline).rounds, 20);
    let (log, s) = (watch(&mut meter, |_, _| {}), secret(&group, &[1, 2]));
    let all = Vec::from_iter(seen(&mut meter, &log, &group, &SMALL, ready).into_iter().flatten());
    assert!(all.len() > 230 && all.iter().all(|seen| seen.exact(&SMALL, &s)));
    assert!((110..166).contains(&all.iter().filter(|seen| seen.signed).count()));
    // The nonces have the variance of the profile.
    let squares = all.iter().flat_map(|seen| &seen.x).map(|&x| (x as f64).powi(2));
    let variance = squares.sum::<f64>() / (2_816 * all.len()) as f64;
    assert!((variance / Eighteen::PROFILE.variance as f64 - 1.0).abs() < 0.02, "{variance}");
    // Control: the other set's scales give another value.
    assert!(!all.iter().any(|seen| seen.exact(&LARGE, &s)));
}

#[test]
fn a_small_block_signs_on_the_lattice_engine() {
    let outcome = run::<Lattice, long::Lattice, Ten>(&mut Meter::new(3), (2, 3), 1, Seeds::Fixed("lattice"));
    assert!(!outcome.unwrap().signatures.is_empty());
}

#[test]
fn rows_count_keys_and_prepared_attempts() {
    counts::hold(10, [21, 15], |meter, seeds| run::<Plain, Plain, Ten>(meter, (2, 2), 1, seeds).unwrap());
    let seeds = Seeds::Fixed("tables");
    counts::tables_count(|meter| run::<Plain, Plain, Ten>(meter, (2, 2), 1, seeds));
    let (_, tables, group) = keyed(BLOCKS, "tables");
    let opening = |meter: &mut Meter| block::<Plain, Ten>(meter, &tables, &group, &[1, 2, 3], seeds, 0);
    assert!(counts::before_messages(Phase::Offline, opening).coordinator_cpu > 0.0);
}

/// Key set 5 signs under the small parameter set, and key set 6 under the large one at any number of signers. At key set
/// 6 a small committee makes its key under the small set's test. The other set's scales give other statistics.
#[test]
fn small_blocks_sign_under_the_parameters_of_their_key_set() {
    let cases = [
        (3, 5, BLOCKS, SMALL, LARGE),
        (3, 3, WIDE_BLOCKS, LARGE, SMALL),
        (41, 41, WIDE_BLOCKS, LARGE, SMALL),
    ];
    for (t, n, set, due, other) in cases {
        let (mut meter, mut crs, seeds) = (Meter::new(n), Crs::new(), Seeds::Fixed("sets"));
        let group = lucky(|k| keygen::<Plain>(&mut meter, &mut crs, (t, n), set, seeds, k)).unwrap();
        let (mut tables, signers) = (Tables::<Ten>::new(crs), last_signers(&group));
        tables.prepare(&group.committee, &group.key, &signers).unwrap();
        let ready = lucky(|k| block::<Plain, Ten>(&mut meter, &tables, &group, &signers, seeds, k)).unwrap();
        let (log, s) = (watch(&mut meter, |_, _| {}), secret(&group, &signers));
        let all = Vec::from_iter(seen(&mut meter, &log, &group, &due, ready).into_iter().flatten());
        assert!(all.len() > 7 && all.iter().all(|seen| seen.exact(&due, &s) && !seen.exact(&other, &s)));
        assert!(all.iter().any(|seen| seen.signed));
        if t < 41 {
            let spent = spend::<Plain, Ten>(&mut meter, &mut tables, &group, 1, Seeds::Fixed("spent"));
            assert!(!spent.unwrap().signatures.is_empty());
        }
    }
}

fn keyed(set: u8, name: &'static str) -> (Meter, Tables<Ten>, Group) {
    let (mut meter, mut crs, seeds) = (Meter::new(6), Crs::new(), Seeds::Fixed(name));
    let group = lucky(|n| keygen::<Plain>(&mut meter, &mut crs, (2, 3), set, seeds, n)).unwrap();
    // What a batch of eight expands serves a small block too, under each key set.
    crs.prepare_batch(&group.committee, &group.key, &[1, 2, 3], 8).unwrap();
    (meter, Tables::new(crs), group)
}

#[test]
fn a_block_serves_a_request_of_many_attempts_the_key_file_and_new_shares() {
    let ((mut meter, mut tables, group), seeds) = (keyed(BLOCKS, "many"), Seeds::Fixed("many"));
    let mut ready = block::<Plain, Ten>(&mut meter, &tables, &group, &[1, 2, 3], seeds, 0).unwrap();
    let left = ready.coordinator.left();
    let signed = sign(&mut meter, &mut ready, &left, b"many").unwrap();
    assert!(signed.len() > 1);
    signed.iter().for_each(|s| stock::assert_verifies(group.key.public_key(), b"", b"many", s));
    let new = reshare::<Plain>(&mut meter, tables.crs(), &group, &[1, 3], (2, 3), seeds, 0).unwrap();
    assert!(!spend::<Plain, Ten>(&mut meter, &mut tables, &new, 1, seeds).unwrap().signatures.is_empty());
    // Each committee signs its own key file in a block. That of the new one is valid at an old holder, at its order alone.
    for own in [&group, &new] {
        let mut ready = block::<Plain, Ten>(&mut meter, &tables, own, &[2, 3], seeds, 1).unwrap();
        let (left, hash, order) = (ready.coordinator.left(), own.committee.hash(), own.committee.order());
        let signed = sign_key_file(&mut meter, &mut ready, own, &left).unwrap();
        let valid = |order| {
            signed.iter().filter(|s| group.key.accepts_key_file(&hash, order, own.key.name(), s)).count()
        };
        assert!(signed.len() > 1 && valid(order) == signed.len() && valid(1 - order) == 0);
    }
}

/// The task with one part replaced.
fn with(task: &[u8], part: usize, value: &[u8]) -> Vec<u8> {
    let mut parts = Vec::from_iter(spans(task, 6).unwrap().iter().map(|span| span.of(task).to_vec()));
    parts[part] = value.to_vec();
    encode_owned(&parts).to_vec()
}

type Small = Block<Plain, Ten>;

#[test]
fn a_signer_refuses_a_task_that_does_not_fit() {
    let (_, tables, group) = keyed(BLOCKS, "tasks");
    let party =
        |i: usize, task: &[u8]| Small::party(&tables, &group.identities[i], &group.shares[0], task, [0; 64]);
    let task = |signers: &[u8]| Small::coordinator(&tables, &group.committee, &group.key, signers);
    let good = task(&[1, 2, 3]).unwrap().1;
    assert!(party(0, &good).is_ok() && party(0, &with(&good, 1, &[5])).is_ok());
    assert!(task(&[1]).is_err() && task(&[2, 1]).is_err() && task(&[1, 4]).is_err());
    // Another identity, a set without this party, other kinds, counts of attempts, committees and names.
    let refused = [
        (1, good.clone()),
        (0, task(&[2, 3]).unwrap().1),
        (0, with(&good, 1, &[2])),
        (0, with(&good, 1, &[4])),
        (0, with(&good, 2, &[8])),
        (0, with(&good, 2, &[238])),
        (0, with(&good, 3, &[0; 64])),
        (0, with(&good, 5, &[0; 64])),
        (0, good[1..].to_vec()),
    ];
    refused.iter().for_each(|(i, task)| assert_eq!(party(*i, task).err(), Some(Abort::Task)));
    // A key is taken only beside its own committee.
    let other = committee(2, 3, BLOCKS, Seeds::Fixed("tasks"), 1).1;
    assert_eq!(Small::coordinator(&tables, &other, &group.key, &[1, 2]).err(), Some(Abort::Task));
}

/// The longest task names 128 signers. It is read, and one byte more in a part is not.
#[test]
fn a_task_of_128_signers_is_read() {
    let (_, tables, Group { mut key, .. }) = keyed(WIDE_BLOCKS, "long");
    let (committee, all) =
        (committee(2, 128, WIDE_BLOCKS, Seeds::Fixed("long"), 0).1, Vec::from_iter(1..=128));
    key.committee = committee.hash();
    let task = Small::coordinator(&tables, &committee, &key, &all).unwrap().1;
    assert!(task.len() == 410 && read_task(&task).unwrap().signers == all);
    assert!(read_task(&with(&task, 5, &[0; 64])).is_ok() && read_task(&with(&task, 5, &[0; 65])).is_err());
}

/// No key serves both kinds: a batch refuses key set 5, and it refuses the kind of a block on its own keys.
#[test]
fn a_batch_takes_no_key_of_blocks_and_no_block() {
    let (_, tables, group) = keyed(BLOCKS, "kinds");
    assert_eq!(
        Batch::<Plain>::coordinator(&group.committee, &group.key, &[1, 2], 4).err(),
        Some(Abort::Task)
    );
    let task = Small::coordinator(&tables, &group.committee, &group.key, &[1, 2, 3]).unwrap().1;
    let (mut crs, four) = (Crs::new(), with(&with(&task, 1, &[2]), 2, &[4]));
    crs.prepare_batch(&group.committee, &group.key, &[1, 2, 3], 4).unwrap();
    let batch = |crs: &Crs, group: &Group, task: &[u8]| {
        Batch::<Plain>::party(crs, &group.identities[0], &group.shares[0], task, [0; 64]).err()
    };
    assert_eq!(batch(&crs, &group, &four), Some(Abort::Task));
    let standard = keyed(STANDARD, "kinds").2;
    let four = Batch::<Plain>::coordinator(&standard.committee, &standard.key, &[1, 2, 3], 4).unwrap().1;
    crs.prepare_batch(&standard.committee, &standard.key, &[1, 2, 3], 4).unwrap();
    let ends = [four.clone(), with(&four, 1, &[5])].map(|task| batch(&crs, &standard, &task));
    assert_eq!(ends, [None, Some(Abort::Task)]);
}

#[test]
fn tables_that_are_not_expanded_are_refused() {
    let (_, tables, group) = keyed(BLOCKS, "tables");
    let (task, other) = (
        Small::coordinator(&tables, &group.committee, &group.key, &[1, 2, 3]).unwrap().1,
        Tables::new(Crs::new()),
    );
    let party = |tables| Small::party(tables, &group.identities[0], &group.shares[0], &task, [0; 64]);
    assert_eq!(party(&other).err(), Some(Abort::Task));
    let reply = |nonce: &[u8]| [nonce, &[0; 128]].concat();
    let (mut started, nonce) = party(&tables).unwrap();
    assert_eq!(started.round(&other, &reply(&nonce)).err(), Some(Abort::Task));
    let mut part = Tables::new(Crs::new());
    part.crs().prepare_batch(&group.committee, &group.key, &[1, 2], 8).unwrap();
    assert_eq!(started.round(&part, &reply(&nonce)).err(), Some(Abort::Task));
    // Tables with all signers and too few ciphertexts, and tables that lack the middle signer.
    let (mut few, mut gap) = (Tables::new(Crs::new()), Tables::new(Crs::new()));
    few.crs().prepare_reshare(&group.committee, &group.key, &[1, 2, 3]).unwrap();
    gap.crs().prepare_batch(&group.committee, &group.key, &[1, 3], 8).unwrap();
    for lacks in [&few, &gap] {
        assert_eq!(started.round(lacks, &reply(&nonce)).err(), Some(Abort::Task));
    }
    assert!(started.round(&tables, &reply(&nonce)).is_ok(), "the session goes on");
}

/// A signer reads the task, finds its sharing by the name, and expands the tables for the signers. Nothing is expanded
/// for indices that are no quorum of the key's committee, or under a key set that serves no block.
#[test]
fn a_signer_reads_the_task_and_prepares_for_a_quorum_only() {
    let (group, standard) = (keyed(BLOCKS, "tables").2, keyed(STANDARD, "tables").2);
    let mut tables = Tables::new(Crs::new());
    let task = Small::coordinator(&tables, &group.committee, &group.key, &[1, 3]).unwrap().1;
    let read = read_task(&task).unwrap();
    assert!(read.signers == [1, 3] && read.name == Some(*group.key.name()));
    assert!(Task::read(NAME, &task).is_none() && read_task(&with(&task, 1, &[2])).is_err());
    let all = Vec::from_iter(1..=128);
    for signers in [&[3, 1][..], &[0, 1], &[1, 1], &[1, 4], &[1], &[], &all] {
        assert_eq!(tables.prepare(&group.committee, &group.key, signers), Err(Abort::Task));
    }
    let other = committee(2, 3, BLOCKS, Seeds::Fixed("tables"), 1).1;
    assert_eq!(tables.prepare(&other, &group.key, &[1, 3]), Err(Abort::Task));
    assert_eq!(tables.prepare(&standard.committee, &standard.key, &[1, 3]), Err(Abort::Task));
    let party = |tables: &Tables<Ten>| {
        Small::party(tables, &group.identities[0], &group.shares[0], &task, [0; 64]).err()
    };
    assert_eq!(party(&tables), Some(Abort::Task));
    tables.prepare(&group.committee, &group.key, &read.signers).unwrap();
    assert_eq!(party(&tables), None);
}

/// Only key sets 5 and 6 serve blocks.
#[test]
fn other_key_sets_take_no_block() {
    for set in [STANDARD, LOPSIDED, 3, BLOCKS, WIDE_BLOCKS] {
        let ((_, tables, group), due) = (keyed(set, "sets"), (set < BLOCKS).then_some(Abort::Task));
        let (committee, key) = (&group.committee, &group.key);
        assert_eq!(Small::coordinator(&tables, committee, key, &[1, 2]).err(), due);
        let party =
            Small::party(&tables, &group.identities[0], &group.shares[0], &forged(&group, 5, 10), [0; 64]);
        assert_eq!(party.err(), due);
    }
}

/// Whether twelve blocks at t signers take this many attempts for a signature, void attempts included. The bound is
/// four deviations.
fn signs_at(t: usize, set: u8, due: f64) -> bool {
    let (mut meter, mut crs, seeds) = (Meter::new(t), Crs::new(), Seeds::Fixed("rate"));
    let group = lucky(|k| keygen::<Plain>(&mut meter, &mut crs, (t, t), set, seeds, k)).unwrap();
    let outcome = spend::<Plain, Eighteen>(&mut meter, &mut Tables::new(crs), &group, 12, seeds).unwrap();
    let (signed, all) = (outcome.signatures.len(), 238 * 12);
    println!(
        "{t} signers, key set {set}: {signed} of {all} attempts signed, {:.3} for each",
        all as f64 / signed as f64
    );
    (signed as f64 / all as f64 - 1.0 / due).abs() < 0.037
}

/// The table of rates gives 1.724 and 1.763 attempts at 2 and 17 signers.
#[test]
#[ignore = "slow"]
fn attempts_sign_at_the_rates_of_the_text() {
    assert!(signs_at(2, BLOCKS, 1.724) && signs_at(17, BLOCKS, 1.763));
}

/// It gives 1.89 attempts at 2 signers under key set 6.
#[test]
#[ignore = "slow"]
fn attempts_sign_at_the_rate_of_key_set_6() {
    assert!(signs_at(2, WIDE_BLOCKS, 1.89));
}
