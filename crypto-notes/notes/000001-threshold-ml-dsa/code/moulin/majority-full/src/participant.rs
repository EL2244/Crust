//! The process of one party. It holds the party's approvals and live runs, admits a task only if it passes
//! its tests, and steps each key generation, batch, resharing and signing session on the coordinator's
//! replies.
use std::collections::BTreeMap;
use std::sync::Arc;

use crate::batch::{self, Ready};
use crate::hash::{Digest, hash, spans};
use crate::key_share::{Committee, KeyShare, key_hash};
use crate::link::{Got, Reply, Stand};
use crate::packed::shape::packs;
use crate::quorum::least_set;
use crate::resharing::approval;
use crate::resharing::approval::{Approvals, Joining};
use crate::secret::Secret;
use crate::task::{Kind, Task, batch_attempts};
use crate::{End, Test, check};

pub mod host;
mod runs;

use host::Chain;
pub use host::{Host, host_key};
use runs::{Done, Duty};

/// The party's disk, which the caller provides. A stored share holds a share and pairwise keys, so a party
/// counts as corrupt once another party can read or write its disk. A stored share lies under the hash of its
/// committee, so a committee takes one stored share. The coordinator picks such names, so a name is 64 opaque
/// bytes and never a path. The mark on a sharing whose last echo has passed is a further file of 65 bytes,
/// under a name of its own. It is equal at all parties, and only the party itself may write it.
///
/// Give each party a disk of its own, since a process serves every stored share whose committee does not list
/// its host key. Never erase a stored share or restore an older copy of the disk: the key is lost once fewer
/// than T stored shares remain. Do not parse a stored share or keep a copy of its bytes, which would outlive
/// their wiping.
pub trait Disk: Send + Sync {
    /// The bytes under this name, whole or damaged, if any. A damaged stored share still takes its name
    /// (`Test::FreeName`).
    fn read(&self, name: &[u8; 64]) -> Option<Secret<Vec<u8>>>;
    /// Whether the disk is known to hold nothing under this name. It is false if the disk cannot tell.
    fn lacks(&self, name: &[u8; 64]) -> bool;
    /// Writes a stored share or a mark durably under a new name, whole or not at all. It returns true only
    /// once the bytes and the name are durable and read back, since the party then goes on as if they stand.
    /// After a failed write the party must not run again until its disk is checked. It must refuse a name
    /// that is taken, or a share is lost.
    fn create(&self, name: &[u8; 64], bytes: &[u8]) -> bool;
}

/// What a random source returns. A source that can fail returns a `Result`. A source that cannot fill its
/// whole buffer must say so or not return, since zeros in a mask can show a share. The unit `()` counts as
/// filled.
pub trait Filled {
    /// Whether the source filled the whole buffer.
    fn filled(self) -> bool;
}

impl Filled for () {
    fn filled(self) -> bool {
        true
    }
}

impl<E> Filled for Result<(), E> {
    fn filled(self) -> bool {
        self.is_ok()
    }
}

/// What a run reads beside its task.
#[allow(clippy::large_enum_variant)]
enum Need {
    Key(Committee),
    Batch(KeyShare),
    Reshare(KeyShare, Committee),
    Join(Joining),
}

/// A handle for a key generation, a batch, a resharing or a signing session of this process.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Run(pub(crate) u64);

/// What a reply led to.
#[derive(Debug, PartialEq, Eq)]
pub enum Step {
    /// The next message for the coordinator.
    Send(Vec<u8>),
    /// A key generation or resharing is over, and this is the report for users of the key.
    Report(Vec<u8>),
    /// The batch is ready and takes signing sessions now.
    Ready,
    /// The last message of a signing session (the shares of z), of a disclosure on End, or of a helper's echo
    /// committed in a packed batch. It has no reply.
    Last(Vec<u8>),
    /// The signing session is over with no message, since no attempt has a pick or none was accepted.
    Rejected,
    /// The tag test (`Test::EchoTag`) failed in a batch or a signing session on the tag of the party that
    /// this message identifies. The batch is dropped.
    Complaint(Vec<u8>),
    /// The party has no field in this round, and takes the next reply with `Participant::step`.
    Listen,
    /// An old party of a resharing has sent its last message, which has no reply.
    Reshared(Vec<u8>),
}

pub struct Participant {
    host: Host,
    committee: Committee,
    /// The unused approvals of key generation, and the approved messages.
    key_generations: u64,
    messages: BTreeMap<Digest, ()>,
    /// The approval on which each live signing session started.
    signings: BTreeMap<Run, Digest>,
    resharings: Approvals,
    /// Each chain of steps that waits for a reply, with the run that it belongs to and the round that the
    /// reply must close. A signing session belongs to its batch.
    waiting: BTreeMap<Run, (Run, usize, Chain<Done>)>,
    ready: BTreeMap<Run, Ready>,
    started: u64,
}

/// The position of a party among the parties of a task.
fn place_of(parties: &[u8], party: u8) -> Option<usize> {
    for place in 0..parties.len() {
        if parties[place] == party {
            return Some(place);
        }
    }
    None
}

impl Participant {
    /// Starts a process on the seed of its host key followed by the hedge, 64 bytes each, and on the
    /// operators' committee. The source must give fresh random bytes at each call. None if the seed has
    /// another length or the bytes are not a committee.
    pub fn new<F: Filled>(
        seed: &[u8],
        committee: &[u8],
        disk: Arc<dyn Disk>,
        source: impl FnMut(&mut [u8]) -> F + Send + 'static,
    ) -> Option<Self> {
        Self::on(Host::new(seed, disk, source)?, committee)
    }

    /// A process on its host and on the operators' committee. None if the bytes are not a committee.
    fn on(host: Host, committee: &[u8]) -> Option<Self> {
        let committee = Committee::read(committee)?;
        let (messages, signings, waiting, ready) =
            (BTreeMap::new(), BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
        let resharings = Approvals::default();
        Some(Self {
            host,
            committee,
            key_generations: 0,
            messages,
            signings,
            resharings,
            waiting,
            ready,
            started: 0,
        })
    }

    /// Sets the least count that the next stream of the source may take.
    pub fn count_from(&mut self, calls: u64) {
        self.host.count_from(calls);
    }

    /// Whether the disk is known to hold no stored share under this committee hash.
    pub(crate) fn lacks(&self, committee: &Digest) -> bool {
        self.host.lacks(committee)
    }

    /// Writes the mark on the sharing of a report that a run of this process has just given, if its share stands.
    pub(crate) fn mark(&self, report: &[u8]) -> bool {
        clearing!(self.host.mark(report))
    }

    /// Whether the disk holds the mark on the sharing of this report.
    pub(crate) fn marked(&self, report: &[u8]) -> bool {
        self.host.marked(report)
    }

    /// Approves one key generation on the operators' committee. It returns false unless the disk lacks a
    /// stored share of that committee.
    pub fn approve_key_generation(&mut self) -> bool {
        if !self.host.lacks(&self.committee.hash()) {
            return false;
        }
        self.key_generations += 1;
        true
    }

    /// Approves a message M', formatted as for Sign_internal, under the stored share of this name.
    pub fn approve(&mut self, key_share: &[u8; 64], message: &[u8]) {
        self.messages.insert(hash("approval", &[key_share, message]), ());
    }

    /// Approves this many resharings of the stored share of this name to a new committee, for the party's
    /// role as an old party. The number adds to what is left for the same pair of committees. It returns
    /// false if the bytes are not a committee or the number is 0.
    pub fn approve_resharing(&mut self, key_share: &[u8; 64], new: &[u8], runs: u64) -> bool {
        self.resharings.reshare(key_share, new, runs)
    }

    /// The same for the party's role as a new party. The report gives the stored share's name, rho and t. It
    /// returns false if the bytes are not committees, or the report is not for the old committee, or
    /// resharings under its name to this new committee are left for another old committee or key, and unless
    /// the number is at least 1 and the disk lacks a stored share of the new committee.
    pub fn approve_joining(&mut self, report: &[u8], old: &[u8], new: &[u8], runs: u64) -> bool {
        let taken = match Committee::read(new) {
            Some(committee) => !self.host.lacks(&committee.hash()),
            None => true,
        };
        !taken && self.resharings.join(report, old, new, runs)
    }

    /// The approved resharings of this stored share to the committee of this hash that are left, as old party
    /// and as new party.
    pub fn resharings_left(&self, key_share: &[u8; 64], new: &[u8; 64]) -> [u64; 2] {
        self.resharings.left(key_share, new)
    }

    /// Takes back an approval of a message, and drops each signing session on it with that session's
    /// attempts.
    pub fn withdraw(&mut self, key_share: &[u8; 64], message: &[u8]) {
        let approval = hash("approval", &[key_share, message]);
        self.messages.remove(&approval);
        let mut gone = Vec::new();
        let mut chains = self.waiting.iter();
        while let Some((run, _)) = chains.next() {
            if self.signings.get(run) == Some(&approval) {
                gone.push(*run);
            }
        }
        self.forget(&gone);
    }

    /// Drops the chains of these runs.
    fn forget(&mut self, runs: &[Run]) {
        for i in 0..runs.len() {
            self.waiting.remove(&runs[i]);
        }
    }

    /// Starts a run on a task and returns its first message. In a resharing it starts the party's role as an
    /// old party.
    pub fn start(&mut self, task: &[u8]) -> Result<(Run, Vec<u8>), End> {
        clearing!(self.open(task, false))
    }

    /// Starts the party's role as a new party in a resharing.
    pub fn join(&mut self, task: &[u8]) -> Result<(Run, Vec<u8>), End> {
        clearing!(self.open(task, true))
    }

    fn open(&mut self, task: &[u8], new: bool) -> Result<(Run, Vec<u8>), End> {
        self.sound()?;
        let admitted = match Task::read(task) {
            Some(task) => self.admit(task, new),
            None => None,
        };
        let in_order = match &admitted {
            Some(admitted) => admitted.3,
            None => false,
        };
        check(Test::TaskForm, in_order)?;
        let (task, place, need, _) = admitted.ok_or(End::NoRun)?;
        self.spend(&task, new);
        // The boxes of a run keep unused bytes of the stack, so they are built in a separate call, apart from
        // what the admission left there.
        clearing!(self.build(task, place, need))
    }

    fn build(&mut self, task: Task, place: usize, need: Need) -> Result<(Run, Vec<u8>), End> {
        let duty = match need {
            Need::Key(committee) => Duty::Key { task, place, committee },
            Need::Batch(key_share) => Duty::Batch { task, place, key_share },
            Need::Reshare(key_share, new) => Duty::Reshare { task, place, key_share, new },
            Need::Join(joining) => Duty::Join { task, place, joining },
        };
        let chain = Chain::new(&self.host, duty);
        match self.begin(None, chain)? {
            (run, Step::Send(message)) => Ok((run, message)),
            _ => unreachable!("each run starts with a message"),
        }
    }

    /// Spends one approved run of the task's kind, if that kind spends approvals and one is left.
    fn spend(&mut self, task: &Task, new: bool) {
        match task.kind {
            Kind::KeyGeneration => self.key_generations = self.key_generations.saturating_sub(1),
            Kind::Batch | Kind::Packed => {}
            Kind::Resharing => self.resharings.spend(task, new),
        }
    }

    /// The party's position in the run and its duty, if the task names them, and whether the rest of the task
    /// is in order.
    fn admit(&self, task: Task, new: bool) -> Option<(Task, usize, Need, bool)> {
        let duty = match (task.kind, new) {
            (Kind::KeyGeneration, false) => Need::Key(self.committee.clone()),
            (Kind::Batch | Kind::Packed, false) => {
                Need::Batch(self.key_share(&task.committee, &task.key_share?)?)
            }
            (Kind::Resharing, false) => {
                let key_share = self.key_share(&task.committee, &task.key_share?)?;
                Need::Reshare(key_share, self.resharings.reshared_to(&task)?)
            }
            (Kind::Resharing, true) => Need::Join(self.resharings.joined(&task)?),
            _ => return None,
        };
        // The committee of S, this party's index in it, and the tests for this kind of run.
        let (committee, party, fits) = match &duty {
            Need::Key(committee) => {
                let whole = task.parties.len() == committee.n() && task.attempts == 0;
                (committee, self.party(committee)?, whole && self.lacks(&committee.hash()))
            }
            Need::Batch(key_share) => {
                (&key_share.committee, key_share.party, task.names(&key_hash(&key_share.key)))
            }
            Need::Reshare(KeyShare { committee, party, key, .. }, new) => {
                // An old party makes pairwise keys, so its own host key must stand at its index.
                let own = self.party(committee) == Some(*party);
                (committee, *party, own && approval::in_order(&task, committee, new, key))
            }
            Need::Join(Joining { old, new, key }) => {
                (old, self.party(new)?, approval::in_order(&task, old, new, key) && self.lacks(&new.hash()))
            }
        };
        let place =
            if new { task.parties.len() + party as usize - 1 } else { place_of(&task.parties, party)? };
        // No schedule exists for other numbers of attempts and no deal for fewer parties than dealers, so
        // such a run is refused here and not only by `Test::TaskForm`.
        let planned = !task.kind.is_batch() || batch_attempts(task.attempts.into());
        // A packed batch's shape must fit S and the committee, or no deal of that shape exists (see `packs`).
        let (k, w) = (task.k as usize, task.w as usize);
        let least = least_set(committee);
        let planned =
            planned && (task.kind != Kind::Packed || packs(task.parties.len(), committee.f(), least, k, w));
        if !(committee.holds(&task.parties) && planned && task.parties.len() > 2 * committee.f()) {
            return None;
        }
        // The size of S is tested before the size of the deal is formed.
        let fits = fits
            && task.parties.len() >= least
            && (!task.kind.is_batch() || batch::carried(&task, committee));
        let in_order = fits && task.committee == committee.hash();
        let approved = match task.kind {
            Kind::KeyGeneration => self.key_generations > 0,
            Kind::Batch | Kind::Packed => true,
            Kind::Resharing => self.resharings.runs(&task, new) > 0,
        };
        Some((task, place, duty, in_order && approved))
    }

    /// The name of the stored share and the message M' that a signing session's opening on this batch asks
    /// for, so that an application can decide whether it approves.
    pub fn asked<'a>(&self, batch: Run, request: &'a [u8]) -> Option<([u8; 64], &'a [u8])> {
        let parts = spans(request, 3)?;
        let (rid, message) = (parts[0].of(request), parts[2].of(request));
        Some((self.batch(batch, rid)?.key_share, message))
    }

    /// The number of attempts of a ready batch that are neither void nor used.
    pub fn attempts_left(&self, batch: Run) -> usize {
        match self.ready.get(&batch) {
            Some(ready) => ready.attempts.left().len(),
            None => 0,
        }
    }

    /// The batch of this handle, if it is ready and has this run identifier.
    fn batch(&self, run: Run, rid: &[u8]) -> Option<&Ready> {
        let ready = self.ready.get(&run)?;
        if ready.base.rid == rid { Some(ready) } else { None }
    }

    /// Starts a signing session on the coordinator's opening for this batch, and returns its first step. An
    /// opening with another run identifier than the batch's changes nothing, and neither does one that fails
    /// `Test::FreshAttempts`.
    pub fn signing(&mut self, batch: Run, request: &[u8]) -> Result<(Run, Step), End> {
        self.sound()?;
        clearing!(self.open_signing(batch, request))
    }

    fn open_signing(&mut self, batch: Run, request: &[u8]) -> Result<(Run, Step), End> {
        let parts = spans(request, 3).ok_or(End::NoRun)?;
        let (rid, attempts, message) = (parts[0].of(request), parts[1].of(request), parts[2].of(request));
        let ready = match self.ready.get_mut(&batch) {
            Some(ready) if ready.base.rid == rid => ready,
            _ => return Err(End::NoRun),
        };
        let approval = hash("approval", &[&ready.key_share, message]);
        let approved = self.messages.contains_key(&approval);
        let signing = ready.attempts.take(approved, attempts, message)?;
        let duty = Duty::Signing { base: ready.base.signing(attempts, message), signing };
        let started = self.begin(Some(batch), Chain::new(&self.host, duty))?;
        self.signings.insert(started.0, approval);
        self.prune_signings();
        Ok(started)
    }

    /// Forgets the signing sessions whose chains are gone.
    fn prune_signings(&mut self) {
        let mut gone = Vec::new();
        let mut signings = self.signings.iter();
        while let Some((run, _)) = signings.next() {
            if !self.waiting.contains_key(run) {
                gone.push(*run);
            }
        }
        self.forget_signings(&gone);
    }

    fn forget_signings(&mut self, runs: &[Run]) {
        for i in 0..runs.len() {
            self.signings.remove(&runs[i]);
        }
    }

    fn begin(&mut self, batch: Option<Run>, steps: Chain<Done>) -> Result<(Run, Step), End> {
        self.started += 1;
        let run = Run(self.started);
        Ok((run, self.advance(run, batch.unwrap_or(run), steps, 1, None)?))
    }

    /// Takes the next reply of a run or a signing session. A reply out of turn changes nothing.
    pub fn step(&mut self, run: Run, reply: Reply) -> Result<Step, End> {
        self.sound()?;
        if let Some(waiting) = self.waiting.get(&run) {
            if waiting.1 != reply.round {
                return Err(End::NoRun);
            }
        }
        let (owner, round, steps) = self.waiting.remove(&run).ok_or(End::NoRun)?;
        self.advance(run, owner, steps, round + 1, Some(Some(reply)))
    }

    /// Takes the coordinator's End, which ends the run. A batch whose run identifier is formed and which has
    /// not formed the echo committed returns its disclosure, and every other run ends at `Test::EndAllowed`.
    pub fn disclose(&mut self, run: Run) -> Result<Vec<u8>, End> {
        self.sound()?;
        let (owner, round, steps) = self.waiting.remove(&run).ok_or(End::NoRun)?;
        match self.advance(run, owner, steps, round, Some(None))? {
            Step::Last(disclosed) => Ok(disclosed),
            _ => unreachable!("End ends the run"),
        }
    }

    /// The process's own stored share of this name, as `Test::TaskForm` reads it.
    pub(crate) fn key_share(&self, committee: &Digest, name: &Digest) -> Option<KeyShare> {
        let key_share = clearing!(self.read_key_share(committee, name))?;
        if self.owns(&key_share) { Some(key_share) } else { None }
    }

    /// The stored share under the hash of this committee, if the disk holds it whole and it has this name.
    fn read_key_share(&self, committee: &Digest, name: &Digest) -> Option<KeyShare> {
        KeyShare::read(name, &self.host.read(committee)?)
    }

    /// Whether a stored share belongs to no other party. A host key that has changed is no party of the
    /// committee, and its stored shares serve.
    fn owns(&self, key_share: &KeyShare) -> bool {
        match self.party(&key_share.committee) {
            Some(party) => party == key_share.party,
            None => true,
        }
    }

    /// The index of this process's host key in a committee.
    fn party(&self, committee: &Committee) -> Option<u8> {
        committee.party(&self.host.own_key())
    }

    /// Fails with `End::Source` once the source has failed, and then drops every run, so nothing formed on a
    /// failed source leaves.
    pub(crate) fn sound(&mut self) -> Result<(), End> {
        // This call follows each step, so nothing leaves past the mark of a guard.
        if crate::guard::clear().is_err() {
            self.host.fail();
        }
        if self.host.sound().is_err() {
            self.waiting = BTreeMap::new();
            self.ready = BTreeMap::new();
            return Err(End::Source);
        }
        Ok(())
    }

    /// Runs the steps on an input, after which they wait for the reply to the next round.
    fn advance(
        &mut self,
        run: Run,
        owner: Run,
        mut steps: Chain<Done>,
        next: usize,
        got: Option<Got>,
    ) -> Result<Step, End> {
        self.sound()?;
        let stand = steps.run(&mut self.host, got);
        let left = match steps.left() {
            Some(Some(left)) => Some(Secret::new(left)),
            _ => None,
        };
        // A guard that finds a fault of the machine ends all runs of the process, as a failed source does.
        if matches!(stand, Err(End::Source)) {
            self.host.fail();
        }
        if let Err(end) = self.sound() {
            // Nothing leaves. `unmarked` or `left` wipes a message behind a mark, and this one of a failed source.
            if let Ok(
                Stand::Waiting(Some(held))
                | Stand::Done(Done::Signing(Some(held)) | Done::Reshared(held) | Done::Helped(held)),
            ) = stand
            {
                drop(Secret::new(held));
            }
            return Err(end);
        }
        if stand.is_err() {
            self.drop_steps(owner);
        }
        // The steps are erased before the disclosure or complaint that they left goes out.
        if let (Err(end @ (End::Disclosed | End::Failed(Test::EchoTag))), Some(mut left)) = (&stand, left) {
            drop(steps);
            let left = core::mem::take(&mut *left);
            return Ok(if *end == End::Disclosed { Step::Last(left) } else { Step::Complaint(left) });
        }
        Ok(match stand? {
            Stand::Waiting(message) => {
                self.waiting.insert(run, (owner, next, steps));
                match message {
                    Some(message) => Step::Send(message),
                    None => Step::Listen,
                }
            }
            Stand::Done(Done::Key(report)) => {
                self.drop_steps(owner);
                Step::Report(report)
            }
            Stand::Done(Done::Batch(ready)) => {
                self.ready.insert(run, *ready);
                Step::Ready
            }
            Stand::Done(Done::Signing(last)) => match last {
                Some(last) => Step::Last(last),
                None => Step::Rejected,
            },
            // The echo reshared is the last message of its run, which ends as on a drop.
            Stand::Done(Done::Reshared(last)) => {
                self.drop_steps(owner);
                Step::Reshared(last)
            }
            // A helper's echo committed is the last message of its batch, which ends as on a drop.
            Stand::Done(Done::Helped(last)) => {
                self.drop_steps(owner);
                Step::Last(last)
            }
        })
    }

    /// Drops the steps of a run with all its attempts and signing sessions, or of one signing session with
    /// its attempts.
    fn drop_steps(&mut self, run: Run) {
        let mut gone = Vec::new();
        let mut chains = self.waiting.iter();
        while let Some((chain, (owner, ..))) = chains.next() {
            if *chain == run || *owner == run {
                gone.push(*chain);
            }
        }
        self.forget(&gone);
        self.ready.remove(&run);
    }

    /// The caller ends a run or a signing session that the coordinator has abandoned, and a batch that is
    /// used up.
    pub fn end(&mut self, run: Run) {
        self.drop_steps(run);
    }
}
