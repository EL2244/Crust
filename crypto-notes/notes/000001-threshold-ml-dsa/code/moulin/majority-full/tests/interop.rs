//! Parties of moulin-majority, which shares no protocol code with this library, join its honest runs of each kind, and
//! batches that fail, in which they disclose or complain.
mod support;

use std::collections::BTreeMap;
use std::sync::Arc;

use harness::Meter;
use moulin_majority::committee::{Committee as Short, Share};
use moulin_majority::keygen::KeyGen;
use moulin_majority::prepare::Prepare;
use moulin_majority::reshare::Reshare;
use moulin_majority::sign::{Batch as Prepared, Signing};
use moulin_majority::{Abort, Step};
use moulin_majority_full::signer::*;
use support::{Group, Tap, assert_verifies};

#[allow(clippy::large_enum_variant)]
enum Run {
    Key(KeyGen),
    Batch(Prepare),
    Sign(Signing),
    Move(Reshare),
    Over,
}

struct Guest {
    kem: [u8; 64],
    share: Option<Share>,
    batch: Option<Prepared>,
    run: Run,
    next: Vec<u8>,
    /// Whether the last step ended the run, so that only a confirmation is left.
    done: bool,
}

impl Guest {
    fn new(name: &str, i: u8) -> Self {
        let kem = harness::seed::fixed(&format!("{name}/key/{i}"), 0);
        Self { kem, share: None, batch: None, run: Run::Over, next: Vec::new(), done: false }
    }

    fn step(&mut self, common: &[u8], private: &[u8]) -> Result<(), Abort> {
        fn end<T>(step: Step<T>, done: &mut bool, keep: impl FnOnce(T)) -> Vec<u8> {
            match step {
                Step::Send(message) => message,
                Step::Done(result, message) => {
                    *done = true;
                    keep(result);
                    message
                }
            }
        }
        // A party of moulin-majority reads the length of the common part first.
        let bytes = &[&(common.len() as u32).to_le_bytes()[..], common, private].concat();
        let (share, batch, done) = (&mut self.share, &mut self.batch, &mut self.done);
        self.next = match std::mem::replace(&mut self.run, Run::Over) {
            Run::Key(run) if *done => run.confirm(bytes).map(|()| Vec::new())?,
            Run::Move(run) if *done => run.confirm(bytes).map(|()| Vec::new())?,
            Run::Key(mut run) => {
                let next = end(run.round(bytes, &harness::seed::fresh())?, done, |made| *share = Some(made));
                self.run = Run::Key(run);
                next
            }
            Run::Move(mut run) => {
                let next = end(run.round(bytes)?, done, |made| *share = made.or(share.take()));
                self.run = Run::Move(run);
                next
            }
            Run::Batch(mut run) => {
                let next = end(run.round(bytes)?, done, |made| *batch = made);
                self.run = Run::Batch(run);
                next
            }
            Run::Sign(mut run) => {
                let next = end(run.round(batch.as_ref().unwrap(), bytes)?, done, |()| ());
                self.run = Run::Sign(run);
                next
            }
            Run::Over => Vec::new(),
        };
        Ok(())
    }
}

type Start<'a> = &'a dyn Fn(Party, &mut Guest, &[u8]) -> Result<(Run, Vec<u8>), Abort>;

/// The guests, and how each starts the next run on the coordinator's first message.
struct Guests<'a> {
    all: &'a mut BTreeMap<Party, Guest>,
    start: Start<'a>,
}

/// The same in a batch, where one bit flips in the message of this round and party, at this place from its end.
struct Spoiled<'a>(Guests<'a>, usize, u8, usize);

impl Tap for Spoiled<'_> {
    fn opened(&mut self, message: &[u8]) {
        self.0.opened(message);
    }
    fn plays(&mut self, party: Party) -> Option<Vec<u8>> {
        self.0.plays(party)
    }
    fn sent(&mut self, round: usize, from: Party, message: &mut Vec<u8>) {
        if (round, from) == (self.1, Party::Old(self.2)) {
            let at = message.len() - self.3;
            message[at] ^= 1;
        }
    }
    fn discloses(&mut self, party: Party) -> Option<Vec<u8>> {
        match std::mem::replace(&mut self.0.all.get_mut(&party)?.run, Run::Over) {
            Run::Batch(run) => Some(run.disclose().unwrap_or_default()),
            _ => Some(Vec::new()),
        }
    }
    fn replied(&mut self, round: usize, to: Party, common: &mut Arc<Vec<u8>>, private: &mut Vec<u8>) {
        match self.0.all.get_mut(&to).map(|guest| (guest.step(common, private), guest)) {
            Some((Err(Abort::Complaint(blamed)), guest)) => guest.next = vec![blamed],
            Some((stepped, _)) => assert_eq!(stepped, Ok(()), "{to:?} refused the reply to round {round}"),
            None => {}
        }
    }
}

impl Tap for Guests<'_> {
    fn opened(&mut self, message: &[u8]) {
        for (&party, guest) in self.all.iter_mut() {
            let started = (self.start)(party, guest, message);
            (guest.run, guest.next) = started.unwrap_or((Run::Over, Vec::new()));
            guest.done = false;
        }
    }
    fn plays(&mut self, party: Party) -> Option<Vec<u8>> {
        Some(std::mem::take(&mut self.all.get_mut(&party)?.next))
    }
    fn replied(&mut self, round: usize, to: Party, common: &mut Arc<Vec<u8>>, private: &mut Vec<u8>) {
        if let Some(guest) = self.all.get_mut(&to) {
            assert_eq!(guest.step(common, private), Ok(()), "{to:?} refused the reply to round {round}");
        }
    }
}

fn seeds() -> [[u8; 64]; 2] {
    [harness::seed::fresh(), harness::seed::fresh()]
}

fn prepare(_: Party, guest: &mut Guest, task: &[u8]) -> Result<(Run, Vec<u8>), Abort> {
    let (run, first) = Prepare::start(guest.share.as_ref().ok_or(Abort::Task)?, task, &seeds()[0])?;
    Ok((Run::Batch(run), first))
}

fn signs(
    group: &mut Group,
    all: &mut BTreeMap<Party, Guest>,
    key: &GroupKey,
    set: &[u8],
    packing: Option<[u8; 2]>,
) {
    let (message, meter) = (Message::new(b"", b"text").unwrap(), &mut Meter::new(group.nodes.len()));
    let kept = Kept::new(group.committee.hash(), *key.key_hash(), group.committee.title());
    group.nodes.iter_mut().for_each(|node| _ = node.signer.approve(key, &kept, &message));
    loop {
        let guests = &mut Guests { all, start: &prepare };
        let mut batch = group.preprocess(meter, key, set, 4, packing, guests).unwrap();
        let start: Start = &|_, guest, request| {
            let (run, first) = guest.batch.as_mut().ok_or(Abort::Task)?.sign(request, message.as_bytes())?;
            Ok((Run::Sign(run), first))
        };
        let signed = group.sign(meter, &mut batch, 4, &message, &mut Guests { all, start }).unwrap();
        if let Some(signature) = signed.first() {
            return assert_verifies(key, b"", b"text", signature);
        }
    }
}

fn short(group: &Group) -> Short {
    Short::read(group.committee.as_bytes()).expect("one form of a committee")
}

/// A key at 3 of 5, on which parties 1 and 4 are guests.
fn keyed() -> (Group, GroupKey, BTreeMap<Party, Guest>) {
    let mut old = Group::replayable(3, 5, "old");
    let (from, all) =
        (short(&old), &mut BTreeMap::from([1, 4].map(|i| (Party::Old(i), Guest::new("old", i)))));
    let start: Start = &|_, guest, task| {
        let (run, first) = KeyGen::start(&from, &guest.kem, task, &seeds())?;
        Ok((Run::Key(run), first))
    };
    let reports = loop {
        match old.generate(&mut Meter::new(5), &mut Guests { all, start }) {
            Ok(reports) => break reports,
            Err(failure) => assert_eq!(failure.error, Error::KeyRefused),
        }
    };
    let key = old.certify(&reports, None);
    (old, key, std::mem::take(all))
}

type Found = (Vec<u8>, Vec<(u8, u8)>);

/// The names and pairs that the coordinator finds after each batch, one for each lie.
fn found(set: &[u8], packing: Option<[u8; 2]>, lies: &[(usize, u8, usize)]) -> Vec<Found> {
    let (mut group, key, mut all) = keyed();
    let mut spoil = |&(round, party, place): &(usize, u8, usize)| {
        let tap = &mut Spoiled(Guests { all: &mut all, start: &prepare }, round, party, place);
        let failed = group.preprocess(&mut Meter::new(5), &key, set, 4, packing, tap);
        let found = failed.err().expect("the batch fails").finding;
        assert_eq!(found.silent, []);
        (found.cheaters, found.pairs)
    };
    lies.iter().map(&mut spoil).collect()
}

#[test]
fn the_replay_reads_the_disclosures_of_guests() {
    let lies = [(6, 2, 200), (12, 2, 200), (6, 4, 200)];
    assert_eq!(found(&[1, 2, 4], None, &lies), [2, 2, 4].map(|cheater| (vec![cheater], vec![])));
    let lies = [(5, 2, 400), (5, 4, 400)];
    assert_eq!(found(&[1, 2, 3, 4, 5], Some([2, 3]), &lies), [2, 4].map(|cheater| (vec![cheater], vec![])));
}

/// The last tag of party 2 goes to party 4, and that of party 4 to party 2.
#[test]
fn the_complaint_of_a_guest_and_one_on_a_guest_give_their_pair() {
    assert_eq!(
        found(&[1, 2, 4], None, &[(17, 2, 1), (17, 4, 1)]),
        [(vec![], vec![(2, 4)]), (vec![], vec![(2, 4)])]
    );
}

#[test]
fn parties_of_both_libraries_work_together() {
    let (mut old, key, mut all) = keyed();
    let (mut new, all) = (old.replayable_later(3, 4, "new"), &mut all);
    let to = short(&new);
    signs(&mut old, all, &key, &[1, 2, 4], None);
    signs(&mut old, all, &key, &[1, 2, 3, 4, 5], Some([2, 3]));
    let shared = all[&Party::Old(1)].share.as_ref().unwrap().public.clone();
    all.insert(Party::New(2), Guest::new("new", 2));
    let start: Start = &|party, guest, task| {
        let (run, first) = match party {
            Party::Old(_) => Reshare::give(guest.share.as_ref().unwrap(), &to, &guest.kem, task, &seeds())?,
            Party::New(_) => Reshare::take(&shared, &to, &guest.kem, task, &seeds())?,
        };
        Ok((Run::Move(run), first))
    };
    let reports =
        old.reshare(&mut Meter::new(9), &key, &[1, 3, 4], &mut new, &mut Guests { all, start }).unwrap();
    let moved = new.certify(&reports, Some(&key));
    let all = &mut BTreeMap::from([(Party::Old(2), all.remove(&Party::New(2)).unwrap())]);
    signs(&mut new, all, &moved, &[1, 2, 3], None);
}
