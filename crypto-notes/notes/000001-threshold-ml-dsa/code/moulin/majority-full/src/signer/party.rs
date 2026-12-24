//! The process of one party. It holds the party's approvals and live runs, starts key generation, batches,
//! signing sessions and resharing, and turns each reply of the coordinator into the party's next message.
use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

use super::values::fill;
use super::{Committee, GroupKey, Holding, HostSeed, Kept, Message, Opening, Report, Reported};
use super::{Signed, Task, Title};
use crate::error::{Error, Refusal};
use crate::hash::{Digest, hash};
use crate::key_share;
use crate::link::same;
use crate::task::{self, Kind};
use crate::{Disk, End, Filled, Participant, Reply, Step};

/// A handle for a key generation, a batch, a resharing or a signing session. Only the `Signer` that gave it
/// takes it. File it under the marks of its run and signing session, since a reply under another handle can
/// end that run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Run(u64, crate::Run);

/// A batch that takes signing sessions. It lives in the process that made it, until `Signer::end` or an error
/// drops it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Batch(Run);

impl Batch {
    /// The handle of the batch's run.
    pub fn run(&self) -> Run {
        self.0
    }
}

/// What a reply led to.
#[derive(Debug, PartialEq, Eq)]
pub enum Next {
    /// Send this message to the coordinator, and give its reply to `Signer::step`. It is empty in a round in
    /// which the party has no field, and the round still awaits it.
    Send(Vec<u8>),
    /// The key is stored, and so is the mark that `Signer::vouch` asks for. Store this report, which comes
    /// once, and give it to users by a channel that proves the party and bypasses the coordinator.
    Report(Report),
    /// The batch takes signing sessions now.
    Ready(Batch),
    /// Send this message to the coordinator. It has no reply. It ends the signing session, or the batch where
    /// it is a helper's echo committed in a packed batch, after which the helper keeps nothing of the batch.
    /// A disclosure on End comes from `Signer::disclose`.
    Last(Vec<u8>),
    /// The signing session ended with nothing to send, since no attempt had a pick or was accepted. The batch
    /// goes on. The miss that a cheater can force comes after `Last`, where no signature then verifies.
    Missed,
    /// A tag was false, so the batch is dropped with its signing sessions. Send this message to the
    /// coordinator as a complaint.
    Complaint(Vec<u8>),
    /// An old party has reshared the key. Send this message to the coordinator. It ends the run and has no
    /// reply. Keep the old stored share: no report and no signature gives leave to erase it, and an erasure
    /// can lose the key.
    Reshared(Vec<u8>),
}

/// One party's process, with its approvals and its live runs. All of these end with the process. Never copy
/// its memory, and never feed a second `Signer` the same random bytes: a process that resumes twice can give
/// away the key.
///
/// Each share or padded value computed and sent after the commit point is formed twice, and some tests are
/// made twice. Most mismatches end the process with `SourceFailed`, but one in a share read from disk refuses
/// the share. This best effort against one passing fault misses a repeated one, and lies outside the proofs.
///
/// The host keeps duties that no call tests, which README.md lists. Batches need no approval, so the host
/// caps the runs that live and that start, and calls `end` on each run that the coordinator leaves. It
/// refuses input longer than `LONGEST`, and drops the `Signer` after a panic.
pub struct Signer {
    participant: Participant,
    /// A number that no other `Signer` of this process has.
    number: u64,
    committee: Digest,
    title: Title,
    /// The party's approvals of key generation that are left, counted here too so that a refusal can say why.
    key_generations: u64,
    /// The approved messages by approval hash, each with the stored share's name, and with what it signs if
    /// `vouch` gave it. The box leaves no unused byte beside `None`.
    messages: BTreeMap<Digest, (Digest, Option<Box<Holding>>)>,
}

type Started = Result<(crate::Run, Vec<u8>), End>;

fn approval(key_share: &Digest, message: &[u8]) -> Digest {
    hash("approval", &[key_share, message])
}

impl Signer {
    /// Starts a process. The source must give fresh, secret and uniform bytes that never repeat, also on a
    /// copy of the disk or the machine. It must report its failures, and keep any state behind a pointer and
    /// wipe it. A repeat costs this party at least, and beside f corrupt parties it can give away the key.
    /// The caller must test that the seed's key has the agreed party index, since key generation and
    /// resharing take the index at which that key stands in the committee.
    ///
    /// Each draw hashes 64 bytes of the source with the seed's hedge and a count, which starts at most three
    /// above `first_count` and rises by up to four. `first_count` must lie above all counts that an earlier
    /// process on this seed has used, so that a source that repeats or sticks gives no draw of an earlier
    /// start again. The start time in nanoseconds serves, on a clock that no copy or restore sets back.
    pub fn new<F: Filled>(
        seed: &HostSeed,
        committee: &Committee,
        disk: Arc<dyn Disk>,
        source: impl FnMut(&mut [u8]) -> F + Send + 'static,
        first_count: u64,
    ) -> Self {
        // The value takes old stack contents into its unused words, so it is built inside `clearing!`.
        clearing!(Self::on_seed(seed, committee, disk, source, first_count))
    }

    fn on_seed<F: Filled>(
        seed: &HostSeed,
        committee: &Committee,
        disk: Arc<dyn Disk>,
        mut source: impl FnMut(&mut [u8]) -> F + Send + 'static,
        first_count: u64,
    ) -> Self {
        let source = move |out: &mut [u8]| fill(out, &mut source);
        let participant = Participant::new(seed.bytes(), committee.as_bytes(), disk, source);
        let participant = participant.expect("the types hold a seed and a committee");
        static MADE: AtomicU64 = AtomicU64::new(0);
        // The signer is built on this cleared stack and then copied whole to the caller's place, so that its
        // unused words hold zeros and not what the caller's stack held. `black_box` keeps it from being built
        // in place.
        let signer = Self::on(participant, MADE.fetch_add(1, Relaxed), committee).counting_from(first_count);
        core::hint::black_box(&signer);
        signer
    }

    /// A process on its participant, under a number that no other `Signer` of this process has.
    fn on(participant: Participant, number: u64, committee: &Committee) -> Self {
        Self {
            participant,
            number,
            committee: committee.hash(),
            title: committee.title(),
            key_generations: 0,
            messages: BTreeMap::new(),
        }
    }

    /// Sets the least count that the next draw of the source may take.
    fn counting_from(mut self, calls: u64) -> Self {
        self.participant.count_from(calls);
        self
    }

    /// Approves one key generation on the committee. The word must come from the operator, and never from the
    /// coordinator. The operator must check the committee first, since whoever writes it chooses who holds
    /// the key. Only the end of the process takes an approval back, and each run counts toward a cap. It
    /// fails unless the committee given at the start has this hash and this title, and the disk lacks a
    /// stored share for it. That committee stays for the life of the process, so an approval keeps no hash.
    pub fn approve_key_generation(&mut self, committee: &[u8; 64], title: &Title) -> Result<(), Error> {
        if (&self.committee, &self.title) != (committee, title) {
            return Err(Error::NotMeant);
        }
        if !self.participant.approve_key_generation() {
            return Err(Error::KeyShareNameTaken);
        }
        self.key_generations += 1;
        Ok(())
    }

    /// The approvals of key generation that are left. They add up, and only a task or the end of the process
    /// spends them.
    pub fn key_generations_left(&self) -> u64 {
        self.key_generations
    }

    /// Approves a message under a key. The word must come from the operator or the application, and never
    /// from the coordinator. It stands until it is withdrawn, and the message may be signed even if the
    /// coordinator says that its signing session failed. It fails unless the party's own stored share of that
    /// name holds this key, with the three values that the approver kept. A host must never fill these in
    /// from the batch, the opening or the file.
    pub fn approve(&mut self, key: &GroupKey, kept: &Kept, message: &Message) -> Result<(), Error> {
        // No call gives such a `Message`. If one did, it could certify the key for another committee.
        if message.as_bytes().first() == Some(&key_share::HOLDS) {
            return Err(Error::KeyNotHeld);
        }
        let key = &key.again()?;
        self.holds(key)?;
        key.is(kept)?;
        self.enter(key.name(), message.as_bytes(), None);
        Ok(())
    }

    fn enter(&mut self, name: &Digest, message: &[u8], holding: Option<Holding>) {
        self.participant.approve(name, message);
        let holding = match holding {
            Some(holding) => Some(Box::new(holding)),
            None => None,
        };
        self.messages.insert(approval(name, message), (*name, holding));
    }

    /// The party's own stored share of the name that these bytes report, if it stands, with its report.
    fn own_key_share(&self, given: &[u8]) -> Option<(key_share::KeyShare, Vec<u8>)> {
        let read = key_share::Report::read(given)?;
        let key_share = self.participant.key_share(&read.committee, &read.name)?;
        let reported = key_share.reported();
        Some((key_share, reported))
    }

    /// The report that `own_key_share` gives, which the caller compares with these bytes. The stored share is
    /// dropped inside the caller's `clearing!`.
    fn own_report(&self, given: &[u8]) -> Option<Vec<u8>> {
        let (_, reported) = self.own_key_share(given)?;
        Some(reported)
    }

    /// As `own_key_share`, with the stored share's name and the three values that an approver keeps.
    fn own_kept(&self, given: &[u8]) -> Option<(Vec<u8>, Digest, Kept)> {
        let (own, reported) = self.own_key_share(given)?;
        let kept = Kept::new(own.committee.hash(), own.key.tr(), Title::from_bytes(*own.committee.title()));
        Some((reported, own.name, kept))
    }

    fn holds(&self, key: &Reported) -> Result<(), Error> {
        match clearing!(self.own_report(&key.report)) {
            Some(reported) if same(&reported, &key.report) => Ok(()),
            _ => Err(Error::KeyNotHeld),
        }
    }

    /// Approves the certificate of a report on the party's own stored share, and gives what it signs. The
    /// word must come from the operator or the application, and must not pass through the coordinator. The
    /// report may come from anyone, since a stored share has one report. Take the approval back once the
    /// certificate is held and no job on it may still ask, since each coordinator can open signing sessions
    /// on it until then. It fails unless the disk holds the report's stored share whole, with the three
    /// values of `Kept`, and the mark that `step` wrote when the last echo passed.
    pub fn vouch(&mut self, report: &Report, kept: &Kept) -> Result<Holding, Error> {
        let (name, own) = match clearing!(self.own_kept(&report.0)) {
            Some((reported, name, own)) if same(&reported, &report.0) => (name, own),
            _ => return Err(Error::KeyNotHeld),
        };
        if !same(kept.0.as_flattened(), own.0.as_flattened()) {
            return Err(Error::NotMeant);
        }
        if !self.participant.marked(&report.0) {
            return Err(Error::NoMark);
        }
        let message = key_share::holding(&report.0);
        self.enter(&name, &message, Some(Holding(message.clone())));
        Ok(Holding(message))
    }

    /// Takes back each approval of this message in the process, under each stored share and each key, and
    /// drops each live signing session on them with its attempts. It gives the names of these stored shares.
    /// The approvals of t - f parties can be enough, so withdraw at each process that holds it. It cannot
    /// undo a signing session whose first message has left. It takes a `Message`, or a key's `Holding`.
    pub fn withdraw(&mut self, message: &dyn Signed) -> Vec<[u8; 64]> {
        self.withdraw_bytes(message.bytes())
    }

    fn withdraw_bytes(&mut self, message: &[u8]) -> Vec<[u8; 64]> {
        let mut names = BTreeMap::new();
        let mut held = self.messages.iter();
        while let Some((_, (name, _))) = held.next() {
            names.insert(*name, ());
        }
        let mut listed = Vec::new();
        let mut names = names.iter();
        while let Some((name, _)) = names.next() {
            listed.push(*name);
        }
        self.take_back_names(&listed, message)
    }

    fn take_back_names(&mut self, names: &[[u8; 64]], message: &[u8]) -> Vec<[u8; 64]> {
        let mut taken = Vec::new();
        for i in 0..names.len() {
            if self.take_back(&names[i], message) {
                taken.push(names[i]);
            }
        }
        taken
    }

    /// Does the same as `withdraw` for each approval that `vouch` gave.
    pub fn withdraw_vouches(&mut self) -> Vec<[u8; 64]> {
        // Ordered by name, and by approval within a name, as a stable sort of the approvals by name would
        // give.
        let mut vouched = BTreeMap::new();
        let mut held = self.messages.iter();
        while let Some((approval, (name, holding))) = held.next() {
            if let Some(holding) = holding {
                vouched.insert((*name, *approval), holding.0.clone());
            }
        }
        let mut listed = Vec::new();
        let mut vouched = vouched.iter();
        while let Some(((name, _), holding)) = vouched.next() {
            listed.push((*name, holding.clone()));
        }
        self.take_back_each(&listed)
    }

    fn take_back_each(&mut self, listed: &[([u8; 64], Vec<u8>)]) -> Vec<[u8; 64]> {
        let mut taken = Vec::new();
        for i in 0..listed.len() {
            if self.take_back(&listed[i].0, &listed[i].1) {
                taken.push(listed[i].0);
            }
        }
        taken
    }

    fn take_back(&mut self, name: &[u8; 64], message: &[u8]) -> bool {
        self.participant.withdraw(name, message);
        self.messages.remove(&approval(name, message)).is_some()
    }

    /// Approves this many resharings of a key to a new committee, at the party's place in the key's
    /// committee. The approval must come from the operator, who trusts the key, and never from the
    /// coordinator. Approvals add up, and each run counts toward the caps on runs, which no call keeps. All
    /// operators of both committees must compare the word first, each on the title, committees and tr that it
    /// means. The approvals of t - f old parties can give the key to that committee, any coordinator that
    /// reaches the process can spend this one, and only the end of the process takes it back. It fails unless
    /// the party's own stored share of that name holds this key on the old committee whose hash the operator
    /// checked, the committees fit a resharing, the word is theirs and the count is not 0. No call can test
    /// that each operator gave the same word.
    pub fn approve_resharing(
        &mut self,
        key: &GroupKey,
        old: &[u8; 64],
        new: &Committee,
        word: &[u8; 64],
        runs: u64,
    ) -> Result<(), Error> {
        let key = &key.again()?;
        self.holds(key)?;
        if key.committee.hash() != *old {
            return Err(Error::NotMeant);
        }
        key.may_move(new, word)?;
        if runs == 0 {
            return Err(Error::BadResharing);
        }
        if self.participant.approve_resharing(key.name(), new.as_bytes(), runs) {
            Ok(())
        } else {
            Err(Error::BadCommittee)
        }
    }

    /// Approves this many resharings of a key that the operator trusts to the party's place in a new
    /// committee. No stored share tests the key file, so cheaters of another committee can give the new
    /// parties a key of their own under its name. It fails unless the key lies on the old committee whose
    /// hash the operator checked and did not take from the file, the committees and word fit, and the disk
    /// lacks a stored share for the new committee. It also fails while runs are left for this new committee
    /// under the key's name on another old committee or key. A task spends a run, so this test does not show
    /// that a file is true.
    pub fn approve_joining(
        &mut self,
        key: &GroupKey,
        old: &[u8; 64],
        new: &Committee,
        word: &[u8; 64],
        runs: u64,
    ) -> Result<(), Error> {
        let key = &key.again()?;
        if key.committee.hash() != *old {
            return Err(Error::NotMeant);
        }
        key.may_move(new, word)?;
        if runs == 0 {
            return Err(Error::BadResharing);
        }
        if self.participant.approve_joining(&key.report, key.committee.as_bytes(), new.as_bytes(), runs) {
            Ok(())
        } else if self.participant.lacks(&new.hash()) {
            Err(Error::OtherKeyFile)
        } else {
            Err(Error::KeyShareNameTaken)
        }
    }

    /// The approved resharings of a key to a new committee that are left, at the party's old place and at its
    /// new one.
    pub fn resharings_left(&self, key: &GroupKey, new: &Committee) -> [u64; 2] {
        self.participant.resharings_left(key.name(), &new.hash())
    }

    /// Starts a key generation, a batch or the party's old role in a resharing, and gives its first message.
    pub fn start(&mut self, task: &Task) -> Result<(Run, Vec<u8>), Error> {
        self.participant.sound()?;
        let started = self.participant.start(&task.0);
        self.started(task, false, started)
    }

    /// Starts the party's new role in a resharing, on a task from that party's link alone, and gives its
    /// first message.
    pub fn join(&mut self, task: &Task) -> Result<(Run, Vec<u8>), Error> {
        self.participant.sound()?;
        let started = self.participant.join(&task.0);
        self.started(task, true, started)
    }

    /// Whether the task is a resharing with no approved run left for this role, old or new.
    fn unapproved(&self, task: &task::Task, new: bool) -> bool {
        match (task.key_share, task.new) {
            (Some(key_share), Some(committee)) => {
                self.participant.resharings_left(&key_share, &committee)[new as usize] == 0
            }
            _ => false,
        }
    }

    fn started(&mut self, task: &Task, new: bool, started: Started) -> Result<(Run, Vec<u8>), Error> {
        let read = task::Task::read(&task.0);
        let refused = match started {
            Err(end) => matches!(Error::from(end), Error::TaskRefused(_)),
            Ok(_) => false,
        };
        let keygen = match &read {
            Some(task) => task.kind == Kind::KeyGeneration,
            None => false,
        };
        if refused {
            return Err(Error::TaskRefused(match read {
                None => Refusal::Form,
                Some(task) if keygen && task.committee != self.committee => Refusal::OtherCommittee,
                Some(_) if keygen && self.key_generations == 0 => Refusal::NotApproved,
                Some(task) if !new && !keygen && self.participant.lacks(&task.committee) => {
                    Refusal::NoKeyShare
                }
                Some(task) if self.unapproved(&task, new) => Refusal::NotApproved,
                Some(_) => Refusal::Other,
            }));
        }
        // A task that passes its test spends the approval, also if the first step then fails.
        if keygen {
            self.key_generations = self.key_generations.saturating_sub(1);
        }
        match started {
            Ok((run, message)) => Ok((Run(self.number, run), message)),
            Err(end) => Err(end.into()),
        }
    }

    /// The name of the stored share and the bytes of the message that an opening asks for, so that an
    /// application can decide. The coordinator picks the stored share of a batch. So an application approves
    /// pairs of key file and message that it chose, compares the name with that of its own key file, and
    /// never picks the key by the name that this call gives. An application that approves what the
    /// coordinator shows it lets the coordinator pick the message.
    pub fn asked<'a>(&self, batch: Batch, opening: &'a Opening) -> Option<([u8; 64], &'a [u8])> {
        self.participant.asked(self.own(batch.0).ok()?, &opening.0)
    }

    /// The count of attempts of a batch that no signing session has taken. A host ends a batch once it is 0
    /// and no signing session of it lives.
    pub fn attempts_left(&self, batch: Batch) -> usize {
        match self.own(batch.0) {
            Ok(run) => self.participant.attempts_left(run),
            Err(_) => 0,
        }
    }

    /// Starts a signing session on a batch, and gives its first message. An opening whose message has no
    /// approval gives `Unapproved`, and one whose attempts are not free gives `SigningRefused`. These errors
    /// and `NoSuchRun` change nothing, and any other drops the batch.
    pub fn open_signing(&mut self, batch: Batch, opening: &Opening) -> Result<(Run, Vec<u8>), Error> {
        // A failed process has dropped its batches, and must say why.
        self.participant.sound()?;
        let (key_share, message) = self.asked(batch, opening).ok_or(Error::NoSuchRun)?;
        if !self.messages.contains_key(&approval(&key_share, message)) {
            return Err(Error::Unapproved);
        }
        match self.participant.signing(self.own(batch.0)?, &opening.0)? {
            (run, Step::Send(message)) => Ok((Run(self.number, run), message)),
            _ => unreachable!("a signing session starts with a message"),
        }
    }

    /// Takes the coordinator's reply to the run's last message. Any error but `NoSuchRun` drops the run, and
    /// in a signing session its batch with all its attempts and signing sessions.
    pub fn step(&mut self, run: Run, reply: Reply) -> Result<Next, Error> {
        Ok(match self.participant.step(self.own(run)?, reply)? {
            Step::Send(message) => Next::Send(message),
            Step::Report(report) => {
                if !self.participant.mark(&report) {
                    return Err(Error::MarkNotStored);
                }
                Next::Report(Report(report))
            }
            Step::Ready => Next::Ready(Batch(run)),
            Step::Last(message) => Next::Last(message),
            Step::Rejected => Next::Missed,
            Step::Complaint(message) => Next::Complaint(message),
            Step::Listen => Next::Send(Vec::new()),
            Step::Reshared(message) => Next::Reshared(message),
        })
    }

    /// Takes the coordinator's End on the run that awaits a reply. A batch between its run identifier and its
    /// commit point gives its disclosure for the coordinator and is erased. Each other run is dropped with
    /// `EndRefused`, and a signing session with its batch. `NoSuchRun` changes nothing.
    pub fn disclose(&mut self, run: Run) -> Result<Vec<u8>, Error> {
        Ok(self.participant.disclose(self.own(run)?)?)
    }

    /// Drops a run that the coordinator has left: a batch with its attempts and signing sessions, or one
    /// signing session with its attempts.
    pub fn end(&mut self, run: Run) {
        if let Ok(run) = self.own(run) {
            self.participant.end(run);
        }
    }

    fn own(&self, run: Run) -> Result<crate::Run, Error> {
        if run.0 == self.number { Ok(run.1) } else { Err(Error::NoSuchRun) }
    }
}
