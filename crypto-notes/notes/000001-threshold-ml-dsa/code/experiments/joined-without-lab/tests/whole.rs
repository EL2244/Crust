//! Keys are dealt and loaded, pools are made on the lattice engine, and signatures verify, with no feature for tests.
extern crate joined_without_lab as glaze_joined;

#[allow(dead_code)]
mod common;

use common::keys::{Listed, REDUCED};
use common::{alone, flip, passes, signs, signs_behind_gates};
use glaze::centred;
use glaze::fips::Public;
use glaze_centred::{Basis, Job, Workers};
use glaze_groups::class::Class;
use glaze_groups::deal::Deal;
use glaze_groups::store::{Record, Refused, Store};
use glaze_joined::form::{BOUND, Form, LATE, PLAIN, TOSSED};
use glaze_joined::keys::{self, Dealing, Group, Key, List, Load};
use glaze_joined::pool::Family::{Kinds, Squares, Tree};
use glaze_joined::{install, rows};
use harness::vectors::Vectors;
use moulin_mpc::error::Abort;

struct Threads;

impl Workers for Threads {
    fn count(&self) -> usize {
        4
    }

    fn run(&self, jobs: Vec<Job<'_>>) {
        std::thread::scope(|s| jobs.into_iter().for_each(|job| drop(s.spawn(job))));
    }
}

/// The group under a new file for this key, which has passed its test.
fn steered(public: &Public, group: impl Fn(&[u8]) -> Option<Group>) -> Group {
    let mut made = None;
    let file = Basis::make(public, &Threads).expect("a basis").file(&[0; 32], &Threads, |bytes| {
        made = group(bytes);
        made.is_some()
    });
    assert!(file.is_some());
    made.expect("a group")
}

/// A key under the matrix of the vectors' file, on a pass that was not run.
fn quick(form: Form, row: u8) -> (Group, Vec<Key>) {
    let key = Listed::passing_in(form, &[row], 1, 2).under_reduced();
    (key.group(row, REDUCED, key.assumed(row, REDUCED)).expect("a group"), key.keys(row))
}

/// The digests of runs, as a build with the features on has written them.
fn stored(name: &str) -> Vectors {
    alone();
    let path = format!("{}/vectors/{name}.txt", env!("CARGO_MANIFEST_DIR"));
    Vectors::open(path, "joined-without-lab: digests of runs on a build with the features for tests on.")
}

#[test]
fn five_of_five_sign_under_a_dealt_key_and_its_own_file() {
    alone();
    let list = List::new(&[207], &[]).expect("a list");
    let deal = || (1..9).find_map(|s| keys::deal(&list, &[s; 32]).ok()).expect("a key passes its check");
    assert_eq!(keys::deal(&list, &[0; 32]).err(), Some(Dealing::Unsupported));
    let (public, mut entries) = deal();
    let name = glaze::session::key_name(&public);
    let mut twins = deal().1.remove(0);
    twins[0].kappa[0] ^= 1;
    twins[1].row = 223;
    twins[2].kappa[0] ^= 1;
    let mut twins = twins.into_iter();
    let mut next = || twins.next().expect("an entry");
    assert_eq!(keys::load(&name, &list, next()).err(), Some(Load::Damaged));
    assert_eq!(keys::load(&name, &list, next()).err(), Some(Load::Unlisted));
    assert_eq!(keys::checked(&name, &list, next()).err(), Some(Load::Faulty));
    assert!(keys::checked(&name, &list, next()).is_ok());
    let load = |e| keys::load(&name, &list, e).expect("an entry loads");
    let loaded = Vec::from_iter(entries.remove(0).into_iter().map(load));
    let mut unit = vec![0; REDUCED.len()];
    unit[618_304] = 1;
    assert_eq!(install::install(&public, &list, 207, &unit, None).err(), Some(centred::Refused::Rate));
    let group = steered(&public, |file| {
        keys::group(deal().0, None, install::install(&public, &list, 207, file, None).ok()?).ok()
    });
    signs(group, loaded, Kinds, 8);
}

#[test]
fn signers_sign_at_both_levels_in_both_formats_on_squares_and_in_the_tossed_form() {
    let mut v = stored("bare");
    let plain = [(192, Kinds, 207), (192, Squares, 207), (228, Kinds, 207), (192, Kinds, 211)];
    for (kind, (level, family, row)) in
        plain.map(|x| (PLAIN, x)).into_iter().chain([(TOSSED, (192, Tree, 207))])
    {
        let (group, keys) = quick(Form { kind, level }, row);
        let name = format!("kind {kind}, level {level}, {family:?}, row {row}");
        v.bytes(&name, &signs(group, keys, family, 8));
    }
    v.finish();
}

/// A changed secret of the toss and a changed link at one party each end a pool, beside a run that passes.
#[test]
fn a_changed_reply_ends_a_pool() {
    alone();
    let (group, keys) = quick(Form::PLAIN, 207);
    let ends = [(99, 0), (11, 0), (12, 12)].map(|(round, at)| common::spoiled(&group, &keys, round, at));
    assert_eq!(ends, [None, Some(Abort::Opening), Some(Abort::Echo)]);
}

#[test]
fn signers_pass_their_gates_in_the_bound_and_the_late_form() {
    let mut v = stored("gated");
    for (kind, level, row) in [(BOUND, 192, 207), (BOUND, 228, 207), (LATE, 192, 223), (LATE, 228, 207)] {
        let (group, keys) = quick(Form { kind, level }, row);
        assert_eq!(rows::scale(&group.row) > 1, row == 223);
        v.bytes(&format!("kind {kind}, level {level}, row {row}"), &signs_behind_gates(group, keys, 8));
    }
    v.finish();
}

#[test]
fn seven_of_ten_sign_under_a_key_on_groups() {
    alone();
    let class = Class::of(&List::new(&[148], &[]).expect("a list")).expect("a class");
    let deal = |s: u8| Deal::new(&class, &[5; 64], &[s; 64]);
    assert!(deal(0).is_none());
    let checked = |s: u8| Some((s, passes(&class, &deal(s)?)?));
    let (s, all) = (1..9).find_map(checked).expect("a key passes its check");
    assert!(deal(s).expect("a deal").finish(&all[1..]).is_none());
    assert!(deal(s + 1).expect("a deal").finish(&all).is_none());
    let dealt = deal(s).expect("a deal").finish(&all).expect("stores");
    let (bytes, kid) = (dealt[0].record().bytes(), dealt[0].record().kid());
    assert!(Record::read(&flip(bytes, bytes.len() - 1), &[5; 64], &kid).is_none());
    assert!(Record::read(bytes, &[6; 64], &kid).is_none());
    let record = Record::read(bytes, &[5; 64], &kid).expect("a record");
    assert_eq!(Store::read(&record, 0, &flip(&dealt[0].write(), 0)).err(), Some(Refused::Faulty));
    assert_eq!(Store::read(&record, 1, &dealt[0].write()).err(), Some(Refused::Form));
    let set = [0, 2, 3, 5, 6, 8, 9];
    let key = |i: usize| Store::read(&record, i, &dealt[i].write())?.drawn()?.key(148, &set);
    assert_eq!(key(1).err(), Some(Refused::Form));
    let keys = set.iter().map(|&i| key(i).expect("a key")).collect();
    signs(steered(&record.public(), |file| Some(record.group(148, file, None).ok()?.0)), keys, Kinds, 8);
}
