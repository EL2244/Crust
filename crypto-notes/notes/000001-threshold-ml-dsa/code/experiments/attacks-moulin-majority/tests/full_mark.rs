//! A key file before all new parties have stored, on the larger library, moulin-majority-full. The key moves from 3 of
//! 3 to 3 of 5. The coordinator and new party 5 are corrupt, and the coordinator spoils the reply of round 6 to new
//! parties 3 and 4, so that they store nothing and no last reply follows. Each operator gives the word to vouch for the
//! approved move, the report comes from the disk of party 5, and hosts leave the test on the last echo to the library.
//! The library erases nothing, so old hosts are a model of rule 3 of section 11: a valid key file of this key with a
//! higher order number clears the disk. One play also writes on honest disks, which section 12 counts as corruption.
#[path = "../../../moulin/majority-full/tests/support/mod.rs"]
mod support;

use std::sync::Arc;

use attacks_moulin_majority::play;
use harness::{Meter, stock};
use moulin_majority_full::signer::*;
use support::{Group, Honest, Tap, encode, fixed, parts};

struct Spoiled;

impl Tap for Spoiled {
    fn replied(&mut self, round: usize, to: Party, _: &mut Arc<Vec<u8>>, private: &mut Vec<u8>) {
        if round == 6 && matches!(to, Party::New(3 | 4)) {
            *private.last_mut().unwrap() ^= 1;
        }
    }
}

/// A signature by these parties on what they have approved, or the first refusal.
fn signed(group: &mut Group, key: &Reported, set: &[u8], what: &dyn Signed) -> Result<Signature, Error> {
    let mut meter = Meter::new(group.nodes.len());
    loop {
        let mut batch = group.preprocess(&mut meter, key, set, 8, None, &mut Honest).map_err(|f| f.error)?;
        let signatures = group.sign(&mut meter, &mut batch, 8, what, &mut Honest);
        group.drop_batch();
        if let Some(signature) = signatures.map_err(|f| f.error)?.pop() {
            return Ok(signature);
        }
    }
}

/// Whether these parties sign a message that their operators approve, for stock verifiers.
fn signs(group: &mut Group, key: &GroupKey, set: &[u8]) -> bool {
    let kept = Kept::new(key.committee().hash(), *key.key_hash(), key.committee().title());
    let message = Message::new(b"", b"approved").unwrap();
    set.iter().for_each(|&i| _ = group.nodes[i as usize - 1].signer.approve(key, &kept, &message));
    signed(group, key, set, &message)
        .is_ok_and(|s| stock::verifies(key.public_key().as_bytes(), b"", b"approved", s.as_bytes()))
}

/// The key file of these bytes, if it retires the committee of this key.
fn retires(file: &[u8], own: &GroupKey) -> Option<GroupKey> {
    let order = |key: &GroupKey| u64::from_le_bytes(*key.committee().label().first_chunk().unwrap());
    let (new, public) = (GroupKey::from_stored(file).ok()?, own.public_key().as_bytes());
    let valid = mldsa::verify_internal(mldsa::Set::MlDsa65, public, new.holding().as_bytes(), parts(file)[2]);
    (valid && new.public_key() == own.public_key() && order(&new) > order(own)).then_some(new)
}

/// The move, after which the adversary writes the mark on the disks of these new parties.
fn moved(tap: &mut dyn Tap, marked: &[usize]) -> String {
    let mut old = Group::replayable(3, 3, "full mark");
    let reports = old.reported(&mut Meter::new(3));
    let source = |i| fixed(format!("full mark/certificate/{i}"));
    let key = old.certify_on(&mut Meter::new(3), source, &reports, None, (&[1, 2, 3], None));
    let mut new = old.replayable_later(3, 5, "full mark new");
    _ = old.reshare(&mut Meter::new(8), &key, &[1, 2, 3], &mut new, tap);
    let (to, title) = (new.committee.hash(), new.committee.title());
    let stored = new.disks[..4].iter().filter(|disk| !disk.lacks(&to)).count();

    // Party 5 forms the report from its stored share. The mark is public, and has no tag.
    let share = new.disks[4].read(&to).expect("party 5 stores");
    let share = parts(&share);
    let report = Report::received(encode(&[&to, share[1], share[4], share[5], VERSION, share[7]]));
    let reported = Reported::on(&new.committee, &report).unwrap();
    let holding = reported.holding().as_bytes();
    marked.iter().for_each(|i| _ = new.disks[i - 1].create(holding.last_chunk().unwrap(), holding));

    let kept = Kept::new(to, *key.key_hash(), title);
    let vouch =
        |node: &mut support::Node| node.signer.vouch(&report, &kept).map_or_else(|e| e.name(), |_| "yes");
    let vouched = Vec::from_iter(new.nodes.iter_mut().map(vouch));
    assert_eq!(vouched[4], "yes");
    let file = signed(&mut new, &reported, &[1, 2, 5], reported.holding())
        .map(|s| encode(&[new.committee.as_bytes(), report.as_bytes(), s.as_bytes()]));

    let taken = file.as_ref().ok().and_then(|file| retires(file, &key));
    if taken.is_some() {
        old.disks.iter().for_each(|disk| disk.0.lock().unwrap().clear());
        old.restart(|i| fixed(format!("full mark/retired/{i}")));
    }
    let old = if signs(&mut old, &key, &[1, 2, 3]) { "signs" } else { "signs no more" };
    // Party 5 now keeps silent. New parties approve messages only under a key file.
    let sets = [[1, 2, 3], [1, 2, 4], [1, 3, 4], [2, 3, 4]];
    let end = match (&file, &taken) {
        (Err(error), _) => format!("no key file ({}); the old committee {old}", error.name()),
        (Ok(_), None) => format!("no valid key file; the old committee {old}"),
        (Ok(_), Some(file)) => {
            let left = sets.iter().filter(|set| signs(&mut new, file, *set)).count();
            format!("a valid key file; the old committee {old}; {left} of 4 honest new sets sign")
        }
    };
    format!("{stored} of 4 honest new parties store and vouch [{}]; {end}", vouched[..4].join(", "))
}

#[test]
fn a_key_file_before_all_have_stored() {
    play(
        "two replies of round 6 are spoiled",
        moved(&mut Spoiled, &[5]),
        "2 of 4 honest new parties store and vouch [NoMark, NoMark, KeyNotHeld, KeyNotHeld]; no key file \
         (Unapproved); the old committee signs",
    );
    play(
        "the same, and marks are written on the disks of parties 1 and 2",
        moved(&mut Spoiled, &[1, 2, 5]),
        "2 of 4 honest new parties store and vouch [yes, yes, KeyNotHeld, KeyNotHeld]; a valid key file; the old \
         committee signs no more; 0 of 4 honest new sets sign",
    );
    play(
        "true replies",
        moved(&mut Honest, &[]),
        "4 of 4 honest new parties store and vouch [yes, yes, yes, yes]; a valid key file; the old committee signs no \
         more; 4 of 4 honest new sets sign",
    );
}
