//! Whole runs on fixed random tapes, for the test vectors.
use std::sync::Arc;

use harness::Meter;
use moulin_majority_full::signer::*;
use shake::{ExtendableOutput, Shake256, Update, XofReader};

use crate::support::{Group, Source, Tap, assert_verifies, later};

/// The tape of a name: SHAKE256 of the seed byte, "moulin vectors " and the name.
pub fn tape(seed: u8, name: &str) -> Source {
    let mut xof = Shake256::default().chain([seed]).chain(b"moulin vectors ").chain(name).finalize_xof();
    Box::new(move |out| xof.read(out))
}

/// What a test does with the values of the runs.
pub trait Log: Tap {
    /// A new run starts under this name.
    fn begin(&mut self, run: &str);
    /// A value of the current run.
    fn value(&mut self, name: &str, bytes: &[u8]);
    /// The coordinator's random source in a play whose keys and random bytes come from tapes with these prefixes.
    fn coordinator(&self, _keys: &str, seed: u8, random: &str) -> Source {
        tape(seed, &format!("{random}random coordinator"))
    }
}

/// Flips the lowest bit of one message on its way, after the log has seen it.
struct Flip<'a>(&'a mut dyn Log, usize, u8);

impl Tap for Flip<'_> {
    fn opened(&mut self, message: &[u8]) {
        self.0.opened(message);
    }
    fn sent(&mut self, round: usize, from: Party, message: &mut Vec<u8>) {
        self.0.sent(round, from, message);
        if (round, from) == (self.1, Party::Old(self.2)) {
            message[0] ^= 1;
        }
    }
    fn replied(&mut self, round: usize, to: Party, common: &mut Arc<Vec<u8>>, private: &mut Vec<u8>) {
        self.0.replied(round, to, common, private);
    }
}

/// Starts the processes of a committee on the tapes "random i" under a prefix. Its parties count from first.
fn start(group: &mut Group, log: &dyn Log, keys: &str, first: u8, seed: u8, random: &str) {
    group.restart(|i| match i {
        0 => log.coordinator(keys, seed, random),
        _ => tape(seed, &format!("{random}random {}", first - 1 + i)),
    });
}

/// A committee on tapes. One that takes a key from an old committee counts its parties from 129.
fn committee(log: &dyn Log, [t, n]: [u8; 2], old: Option<&Group>, [keys, label, random]: [&str; 3]) -> Group {
    let mut name = [0; 32];
    tape(0, label)(&mut name);
    let (first, name) = old.map_or((1, name), |old| (129, later(old.committee.label(), name)));
    let key = |i| tape(0, &format!("{keys}host {}", first - 1 + i));
    let mut group = Group::new(t, n, name, key, |_| tape(0, ""));
    start(&mut group, log, keys, first, 0, random);
    group
}

fn stored(log: &mut dyn Log, group: &Group, first: u8, key: &GroupKey) {
    for (i, disk) in (first..).zip(&group.disks) {
        log.value(&format!("share {i}"), &disk.read(&group.committee.hash()).expect("a stored share"));
    }
    log.value("report", key.report().as_bytes());
    log.value("public key", key.public_key().as_bytes());
}

fn generate(log: &mut dyn Log, play: &str, group: &mut Group) -> GroupKey {
    log.begin(&format!("{play}key"));
    log.value("committee", group.committee.as_bytes());
    let reports = group.generate(&mut Meter::new(group.nodes.len()), log).expect("the tape gives a key");
    let key = group.certify(&reports, None);
    stored(log, group, 1, &key);
    key
}

/// A batch of attempts, and signing sessions that take so many of them in turn.
fn sign(
    log: &mut dyn Log,
    play: &str,
    (group, key): (&mut Group, &GroupKey),
    (parties, packing): (&[u8], Option<[u8; 2]>),
    (attempts, sessions): (u8, &[usize]),
) {
    let meter = &mut Meter::new(group.nodes.len());
    log.begin(&format!("{play}batch"));
    let mut batch = group.preprocess(meter, key, parties, attempts, packing, log).expect("an honest batch");
    let mut used = 0;
    for &count in sessions {
        let text = format!("{play}sign {used}");
        let message = Message::new(b"", text.as_bytes()).expect("no context");
        group.approve(key, &message);
        log.begin(&text);
        for signature in group.sign(meter, &mut batch, count, &message, log).expect("honest parties") {
            assert_verifies(key, b"", text.as_bytes(), &signature);
            log.value("signature", signature.as_bytes());
        }
        used += count;
    }
}

/// A batch in which one bit of one message is flipped, with what the coordinator finds.
fn spoiled(
    log: &mut dyn Log,
    play: &str,
    (group, key): (&mut Group, &GroupKey),
    (parties, packing): (&[u8], Option<[u8; 2]>),
    (round, party): (usize, u8),
) {
    log.begin(&format!("{play}batch"));
    let meter = &mut Meter::new(group.nodes.len());
    let failure = group.preprocess(meter, key, parties, 4, packing, &mut Flip(log, round, party)).err();
    let found = failure.expect("the batch fails").finding;
    log.value("found", format!("names {:?}, pairs {:?}", found.cheaters, found.pairs).as_bytes());
}

/// Key generation at 3 of 4, signing, a spoiled batch, and resharing to another committee, which signs.
pub fn plain(log: &mut dyn Log) {
    let mut group = committee(log, [3, 4], None, ["", "label", ""]);
    let key = generate(log, "", &mut group);
    sign(log, "", (&mut group, &key), (&[1, 3, 4], None), (4, &[2, 1, 1]));
    start(&mut group, log, "", 1, 10, "all ");
    sign(log, "all ", (&mut group, &key), (&[1, 2, 3, 4], None), (4, &[2, 2]));
    start(&mut group, log, "", 1, 0, "spoiled ");
    spoiled(log, "spoiled ", (&mut group, &key), (&[1, 2, 3, 4], None), (5, 2));
    start(&mut group, log, "", 1, 0, "reshare ");
    let mut new = committee(log, [3, 4], Some(&group), ["", "new label", "reshare "]);
    log.begin("reshare");
    log.value("committee", new.committee.as_bytes());
    let reports = group.reshare(&mut Meter::new(8), &key, &[1, 2, 4], &mut new, log).expect("honest parties");
    let moved = new.certify(&reports, Some(&key));
    stored(log, &new, 129, &moved);
    sign(log, "new ", (&mut new, &moved), (&[2, 3, 4], None), (4, &[4]));
}

/// Key generation at 7 of 8 and one batch.
pub fn seven(log: &mut dyn Log) {
    let mut group = committee(log, [7, 8], None, ["seven ", "seven label", "seven "]);
    let key = generate(log, "seven ", &mut group);
    sign(log, "seven ", (&mut group, &key), (&[1, 2, 3, 4, 5, 6, 8], None), (4, &[4]));
}

/// Packed batches at 3 of 5 and at 5 of 9, two of them spoiled.
pub fn packed(log: &mut dyn Log) {
    let mut group = committee(log, [3, 5], None, ["packed ", "packed label", "packed "]);
    let key = generate(log, "packed ", &mut group);
    let all = (&[1, 2, 3, 4, 5][..], Some([2, 3]));
    sign(log, "packed ", (&mut group, &key), all, (4, &[2, 2]));
    spoiled(log, "packed spoiled ", (&mut group, &key), all, (5, 4));
    spoiled(log, "packed commit ", (&mut group, &key), all, (18, 5));
    let mut group = committee(log, [5, 9], None, ["nine ", "nine label", "nine "]);
    let key = generate(log, "nine ", &mut group);
    sign(log, "nine ", (&mut group, &key), (&[1, 2, 3, 4, 5, 6, 7, 8, 9], Some([3, 6])), (8, &[3]));
}
