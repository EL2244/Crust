//! The coordinator as it acts when it follows the protocol: it lists, sums and forwards the parties' fields,
//! makes each public test before it replies, and says what a failed batch or signing session has shown. Its
//! handling of complaints follows Algorithm 9 of specs/moulin-majority.md, whose deadlines the caller keeps.
use core::ops::Range;
use std::sync::Arc;

use crate::engine::Data;
use crate::field::Fp;
use crate::fips::PublicKey;
use crate::hash::{Digest, encode, hash};
use crate::identify::Misfit;
use crate::key_share::{Committee, Report, key_hash};
use crate::link::{Received, Reply, Stand};
use crate::packed::deal::{Decoded, decode_entry};
use crate::packed::given::{fold_entry, unread};
use crate::packed::routes;
use crate::plan::Finding;
use crate::prep::Running;
use crate::quorum::Quorum;
use crate::replay::{InTurn, Inquiry, Log, Sides, untagged};
use crate::signing::{self, Attempts, Signing};
use crate::task::{Kind, Task, counted};
use crate::wire::{Field, Route, TAG, Vector, fits, len, readers, senders};
use crate::{End, batch, key, resharing};
use channel::{Channel, Course, Flag};

pub mod channel;

/// What the coordinator's steps give for a round: its fields, the coordinator's own entries, whether it is a
/// last round, whose messages get no reply, and whether it comes before the commit point of a batch, so that
/// a replay reads it.
pub struct Outbound {
    pub fields: Vec<Field>,
    pub data: Data,
    pub last: bool,
    pub logged: bool,
    /// Whether the run goes on among the signers W alone, as a packed batch does after its commit point.
    pub kept: bool,
}

/// What a complete round brings the coordinator's steps: the common part of the reply, and what the
/// coordinator alone holds of each field.
pub struct Inbound {
    pub common: Arc<Vec<u8>>,
    pub held: Vec<Vec<Vec<u8>>>,
}

/// The coordinator's side of the steps of a run. It names the fields of each round, reads the common part of
/// each reply, and keeps the run identifier and the transcript hash as the parties do.
pub struct Relay {
    channel: Channel,
    pub quorum: Arc<Quorum>,
    pub rid: Digest,
    pub digest: Digest,
    logged: bool,
    /// Whether a packed batch has passed its commit point, after which its rounds go to the signers W alone.
    kept: bool,
    /// What the tests of the steps have found.
    found: Finding,
}

impl Relay {
    pub fn new(channel: Channel, quorum: Arc<Quorum>, rid: Digest, digest: Digest) -> Self {
        Self { channel, quorum, rid, digest, logged: false, kept: false, found: nothing() }
    }

    /// The first round of a run, whose first field lists the nonces. Its reply fixes `rid` and the first
    /// transcript hash.
    pub async fn open(&mut self, task: &Task, fields: Vec<Field>) -> Result<Received, End> {
        self.logged = task.kind.is_batch();
        let received = self.schedule(fields, Data::new(), false).await?;
        self.rid = task.rid(received.common(0));
        self.digest = received.digest(&self.rid);
        Ok(received)
    }

    async fn schedule(&mut self, fields: Vec<Field>, data: Data, last: bool) -> Result<Received, End> {
        let outbound = Outbound { fields: fields.clone(), data, last, logged: self.logged, kept: self.kept };
        let inbound = self.channel.trade(outbound).await?;
        Ok(Received::of_coordinator(fields, inbound.common, inbound.held, self.quorum.clone()))
    }

    /// A round whose reply's common part enters the transcript hash. `data` holds the coordinator's entry at
    /// the place of each field that it adds. The reply leaves only once the steps wait again or end well, so
    /// every test on the round comes first.
    pub async fn exchange_with(&mut self, fields: Vec<Field>, data: Data) -> Result<Received, End> {
        let received = self.schedule(fields, data, false).await?;
        self.digest = received.digest(&self.digest);
        Ok(received)
    }

    /// The same for a round to which the coordinator adds nothing.
    pub async fn exchange(&mut self, fields: Vec<Field>) -> Result<Received, End> {
        self.exchange_with(fields, Data::new()).await
    }

    /// The round of the echo *committed*. From its start the coordinator sends no `End`. In a packed batch
    /// the run then goes on among the signers W alone, and each later round tells the coordinator's side so.
    pub async fn commit(&mut self) -> Result<(), End> {
        self.logged = false;
        self.exchange(crate::packed::commit::committed(&self.quorum)).await?;
        if self.quorum.kind == Kind::Packed {
            (self.quorum, self.kept) = (Arc::new(crate::packed::commit::kept(&self.quorum)), true);
        }
        Ok(())
    }

    /// A last round, whose messages get no reply.
    pub async fn last(&mut self, fields: Vec<Field>) -> Result<Received, End> {
        self.schedule(fields, Data::new(), true).await
    }

    /// Notes the parties at these places as identified cheaters. The steps then end the run.
    pub fn name(&mut self, places: &[usize]) {
        for k in 0..places.len() {
            self.found.cheaters.push(self.quorum.point(places[k]));
        }
    }

    /// Notes the shares of a failed test of fit after the commit point, for the decoding of an inconsistent
    /// list.
    pub fn misfit(&mut self, misfit: Misfit) {
        self.found.misfit = Some(misfit);
    }

    /// Hands what the tests have found to the coordinator.
    fn leave(&mut self) {
        let found = core::mem::replace(&mut self.found, nothing());
        self.channel.leave(found);
    }
}

impl Running for Relay {
    fn rid(&self) -> Digest {
        self.rid
    }

    fn quorum(&self) -> &Arc<Quorum> {
        &self.quorum
    }

    async fn carry(&mut self, fields: Vec<Field>, data: Data) -> Result<Received, End> {
        self.exchange_with(fields, data).await
    }
}

/// A finding that holds nothing.
pub fn nothing() -> Finding {
    Finding { cheaters: Vec::new(), pairs: Vec::new(), silent: Vec::new(), misfit: None }
}

/// Adds what the tests of the steps found, which is cheaters or an inconsistent list.
fn join(found: &mut Finding, more: Finding) {
    found.cheaters.extend_from_slice(&more.cheaters);
    if more.misfit.is_some() {
        found.misfit = more.misfit;
    }
}

/// What a run or a signing session at the coordinator starts from.
#[allow(clippy::large_enum_variant)]
pub enum Job {
    Key(Task, Committee),
    /// A batch, with the key and the first and second salt.
    Batch(Task, Committee, PublicKey, [Digest; 2]),
    Resharing(Task),
    Signing(Signing),
}

async fn carry(relay: &mut Relay, job: Job) -> Result<Finished, End> {
    match job {
        Job::Key(task, committee) => key::carry(relay, task, committee).await,
        Job::Batch(task, committee, key, fresh) => {
            batch::carry_on(relay, &task, &committee, key, fresh).await
        }
        Job::Resharing(task) => resharing::carry(relay, task).await,
        Job::Signing(signing) => Ok(Finished::Signing(signing::carry_on(relay, signing).await?)),
    }
}

/// Runs the steps of a job, which leave what their tests found as they end.
pub async fn run(relay: &mut Relay, job: Job) -> Result<Finished, End> {
    let done = carry(relay, job).await;
    relay.leave();
    done
}

/// Where a run stands at the coordinator.
#[derive(Debug, PartialEq, Eq)]
pub enum Turn {
    /// The coordinator waits for one message from each party that is still in the run.
    Round,
    /// A key generation or resharing is over, and its stored share is written.
    Stored,
    /// The batch is ready for signing sessions.
    Ready,
    /// The signing session is over. It gives each signature that verification accepts, in the order of the
    /// attempts, and possibly none.
    Signed(Vec<Vec<u8>>),
}

#[allow(clippy::large_enum_variant)]
pub enum Finished {
    /// A key generation or resharing, with the name of the stored share.
    Key(Digest),
    /// A batch, with the run identifier, the transcript hash after the key's entry, and the attempts.
    Batch(Digest, Digest, Attempts),
    /// A signing session, with each signature that verification accepts.
    Signing(Vec<Vec<u8>>),
}

/// A ready batch at the coordinator: the run identifier, the transcript hash after the key's entry, and the
/// attempts.
struct Ready {
    rid: Digest,
    digest: Digest,
    attempts: Attempts,
}

/// One key generation, batch, resharing or signing session at the coordinator.
pub struct Coordinator {
    quorum: Arc<Quorum>,
    /// The parties of the task's S, also in a signing session of a packed batch. A packed batch narrows
    /// `quorum` to the signers at its commit point, yet a signer may still complain of a helper after it, so
    /// `blame` reads a complaint on the task's S for the batch's life.
    whole: Arc<Quorum>,
    steps: Option<Course>,
    round: Option<Round>,
    /// The end that the steps have reached, until `turn` gives it.
    done: Option<Turn>,
    ready: Option<Ready>,
    /// The name of the stored share that a key generation or resharing made.
    name: Option<Digest>,
    /// Whether the messages of the open round get no reply.
    last: bool,
    /// The number of rounds that have opened.
    opened: usize,
    /// The places that take the replies to the last complete round, if that round has replies.
    readers: Range<usize>,
    /// What a replay reads of a batch, up to the commit point. `inquiry` then collects the disclosures that
    /// follow `End`.
    log: Option<Log>,
    inquiry: Option<Inquiry>,
    found: Finding,
    /// The places that have complained or sent a malformed message. Each is noted once.
    noted: Vec<usize>,
    /// Whether the batch or one of its signing sessions has failed. A batch shares this flag with its signing
    /// sessions.
    failed: Flag,
}

impl Coordinator {
    /// A run or a signing session on these steps.
    fn new(quorum: Arc<Quorum>, steps: Course, log: Option<Log>, failed: Flag) -> Self {
        Self {
            whole: quorum.clone(),
            quorum,
            steps: Some(steps),
            round: None,
            done: None,
            ready: None,
            name: None,
            last: false,
            opened: 0,
            readers: 0..0,
            log,
            inquiry: None,
            found: nothing(),
            noted: Vec::new(),
            failed,
        }
    }

    /// A run, which has no run identifier and no transcript hash yet.
    fn of(quorum: Arc<Quorum>, job: Job, log: Option<Log>) -> Self {
        let steps = Course::new(quorum.clone(), [[0; 64]; 2], job);
        Self::new(quorum, steps, log, Flag::new())
    }

    /// Opens a key generation on all parties of the committee, and gives the task for them. `None` if the
    /// bytes are no committee.
    pub fn key_generation(committee: &[u8]) -> Option<(Self, Vec<u8>)> {
        let committee = Committee::read(committee)?;
        let mut parties = Vec::new();
        for place in 0..committee.n() {
            parties.push(place as u8 + 1);
        }
        let (kind, hash) = (Kind::KeyGeneration, committee.hash());
        let (key_share, w) = (None, parties.len() as u8);
        let task =
            Task { kind, attempts: 0, committee: hash, parties, key_share, new: None, key: None, k: 1, w };
        let (quorum, bytes) = (Arc::new(Quorum::of(&task, &committee, None)), task.write());
        Some((Self::of(quorum, Job::Key(task, committee), None), bytes))
    }

    /// Opens a batch on parties in rising order for a reported key, and gives the task. The batch has this
    /// many attempts, or fewer if batch::carried refuses the task. In that case the count drops by 4 at a
    /// time, but not below 4. `fresh` holds the first salt and then the second salt. Both must stay unknown
    /// to the parties until their replies leave. Gives `None` if the bytes are no committee or no report, or
    /// if a batch cannot have this many attempts.
    pub fn batch(
        report: &[u8],
        committee: &[u8],
        parties: &[u8],
        attempts: u8,
        fresh: [Digest; 2],
    ) -> Option<(Self, Vec<u8>)> {
        Self::batch_of(report, committee, parties, attempts, [1, parties.len() as u8], fresh)
    }

    /// Opens a packed batch as `batch` does, whose polynomials pack k values, with k at least 2, and whose w
    /// parties of least index are the signers that keep the outputs. `None` also if the test of the task's
    /// form refuses k and w on these parties. The plan's `widen` gives the parties, k and w.
    pub fn packed(
        report: &[u8],
        committee: &[u8],
        parties: &[u8],
        attempts: u8,
        [k, w]: [u8; 2],
        fresh: [Digest; 2],
    ) -> Option<(Self, Vec<u8>)> {
        if k < 2 {
            return None;
        }
        Self::batch_of(report, committee, parties, attempts, [k, w], fresh)
    }

    /// A plain batch if k is 1, and else a packed batch.
    fn batch_of(
        report: &[u8],
        committee: &[u8],
        parties: &[u8],
        attempts: u8,
        [k, w]: [u8; 2],
        fresh: [Digest; 2],
    ) -> Option<(Self, Vec<u8>)> {
        let committee = Committee::read(committee)?;
        if !crate::task::batch_attempts(attempts as usize) {
            return None;
        }
        let Report { committee: hash, name, key, .. } = Report::on(&committee, report)?;
        let kind = if k > 1 { Kind::Packed } else { Kind::Batch };
        let least = crate::quorum::least_set(&committee);
        let fits = crate::packed::shape::packs(parties.len(), committee.f(), least, k as usize, w as usize);
        if kind == Kind::Packed && !fits {
            return None;
        }
        let (parties, key_share) = (parties.to_vec(), Some(name));
        let mut task = Task {
            kind,
            attempts,
            committee: hash,
            parties,
            key_share,
            new: None,
            key: Some(key_hash(&key)),
            k,
            w,
        };
        while task.attempts > 4 && !batch::carried(&task, &committee) {
            task.attempts -= 4;
        }
        let (quorum, bytes) = (Arc::new(Quorum::of(&task, &committee, None)), task.write());
        let log = Log::new(task.clone(), quorum.clone(), committee.params());
        Some((Self::of(quorum, Job::Batch(task, committee, key, fresh), Some(log)), bytes))
    }

    /// Opens a resharing of a reported key from the parties S of its committee to a new committee, and gives
    /// the task for all parties. `None` if the bytes are no report or no committees.
    pub fn resharing(report: &[u8], committee: &[u8], parties: &[u8], new: &[u8]) -> Option<(Self, Vec<u8>)> {
        let committee = Committee::read(committee)?;
        let new = Committee::read(new)?;
        let Report { name, key, .. } = Report::on(&committee, report)?;
        let task = resharing::task(committee.hash(), parties, name, &key, &new);
        let (quorum, bytes) = (Arc::new(Quorum::of(&task, &committee, Some(&new))), task.write());
        Some((Self::of(quorum, Job::Resharing(task), None), bytes))
    }

    /// The numbers of the attempts that a ready batch has left.
    pub fn attempts(&self) -> Vec<u8> {
        match &self.ready {
            Some(ready) => ready.attempts.left(),
            None => Vec::new(),
        }
    }

    /// Opens a signing session of a batch that is ready and has not failed, and gives the request for its
    /// parties.
    pub fn signing(&mut self, attempts: &[u8], message: &[u8]) -> Result<(Self, Vec<u8>), End> {
        if self.failed.raised() {
            return Err(End::NoRun);
        }
        let Some(ready) = &mut self.ready else { return Err(End::NoRun) };
        let attempts = counted(attempts);
        let signing = ready.attempts.take(true, &attempts, message)?;
        let start = [ready.rid, hash("sign", &[&ready.digest[..], &attempts, message])];
        let opening = encode(&[&ready.rid[..], &attempts, message]).to_vec();
        let steps = Course::new(self.quorum.clone(), start, Job::Signing(signing));
        let mut online = Self::new(self.quorum.clone(), steps, None, self.failed.share());
        // A signer may complain of a helper in a signing session too, so the session keeps the batch's whole
        // S for its complaints.
        online.whole = self.whole.clone();
        Ok((online, opening))
    }

    /// Where the run stands. The caller calls it first, before it sends the opening, and again after it has
    /// sent each reply. It gives an end once.
    pub fn turn(&mut self) -> Result<Turn, End> {
        self.end_with_batch();
        if self.opened == 0 && self.steps.is_some() {
            self.run_on(None)?;
        }
        if self.round.is_some() && self.steps.is_some() {
            Ok(Turn::Round)
        } else {
            self.done.take().ok_or(End::NoRun)
        }
    }

    /// Ends a signing session whose batch has failed elsewhere, on a late complaint or in another session. It
    /// then takes no message and shows nothing, so that one failure gives one finding.
    fn end_with_batch(&mut self) {
        if self.failed.raised_apart() {
            (self.steps, self.round, self.found) = (None, None, nothing());
        }
    }

    /// Runs the steps on to the next round or to their end.
    fn run_on(&mut self, inbound: Option<Inbound>) -> Result<(), End> {
        let mut steps = self.steps.take().ok_or(End::NoRun)?;
        let stand = steps.run(inbound);
        join(&mut self.found, steps.left());
        match stand? {
            Stand::Waiting(outbound) => {
                self.steps = Some(steps);
                self.schedule(outbound);
            }
            Stand::Done(Finished::Key(name)) => {
                self.name = Some(name);
                self.done = Some(Turn::Stored);
            }
            Stand::Done(Finished::Batch(rid, digest, attempts)) => {
                self.ready = Some(Ready { rid, digest, attempts });
                self.done = Some(Turn::Ready);
            }
            Stand::Done(Finished::Signing(signatures)) => self.done = Some(Turn::Signed(signatures)),
        }
        Ok(())
    }

    /// Opens the round that the steps wait for.
    fn schedule(&mut self, outbound: Outbound) {
        let Outbound { fields, data, last, logged, kept } = outbound;
        self.last = last;
        if kept && self.quorum.kind == Kind::Packed {
            self.quorum = Arc::new(crate::packed::commit::kept(&self.quorum));
        }
        if !logged {
            self.log = None;
        }
        if let Some(log) = &mut self.log {
            log.open(&fields);
        }
        self.round = Some(Round::new(fields, data, self.quorum.clone()));
        self.opened += 1;
    }

    /// The name of the stored share that a key generation or resharing made, once the echo *stored* has been
    /// received.
    pub fn name(&self) -> Option<Digest> {
        self.name
    }

    /// The parties of the run.
    pub fn quorum(&self) -> &Quorum {
        &self.quorum
    }

    /// The number of the last round that has opened. The transport sends it with the opening or the reply
    /// that asks for this round, and marks the answer with it.
    pub fn round(&self) -> usize {
        self.opened
    }

    /// The places whose message the open round lacks, or whose disclosure has not come after `End`.
    pub fn owing(&self) -> Vec<usize> {
        if self.failed.raised_apart() {
            return Vec::new();
        }
        if let Some(inquiry) = &self.inquiry {
            return inquiry.owing();
        }
        match &self.round {
            Some(round) => round.owing(),
            None => Vec::new(),
        }
    }

    /// The places that take the replies that `take` gave last, unless it gave an empty list. In a resharing S
    /// takes none once it has sent its last message.
    pub fn readers(&self) -> Range<usize> {
        self.readers.start..self.readers.end
    }

    /// Takes the message of the party at this place of the run. The last message of the round gives the
    /// replies, one for each place. A place that gets nothing of the round gets an empty reply, which its
    /// party does not take. The last round of a signing session gives an empty list. If a test fails, no
    /// reply leaves and the run is over. A message that no round awaits changes nothing. In a batch or a
    /// signing session a complaint gives a dispute pair and a malformed message identifies its sender as a
    /// cheater, and the run ends once all parties have answered. In key generation and resharing the
    /// coordinator only refuses such a message.
    pub fn take(&mut self, place: usize, message: &[u8]) -> Result<Option<Vec<Reply>>, End> {
        self.end_with_batch();
        let mut round = self.round.take().ok_or(End::NoRun)?;
        let taken = round.take(place, message);
        // A replay forms no message for a party that has no field in the round, so the log holds none.
        if taken.is_ok()
            && round.sends(place)
            && let Some(log) = &mut self.log
        {
            log.sent(place, untagged(&round.fields, &self.quorum, place, message));
        }
        if taken.is_ok() && round.whole() {
            return Ok(Some(self.receive(round)?));
        }
        self.round = Some(round);
        match taken {
            Ok(()) => Ok(None),
            Err(End::BadMessage) if self.quorum.kind.is_batch() => self.note(place, message),
            Err(end) => Err(end),
        }
    }

    /// Forms the replies of a complete round, and gives them once the steps have made their tests.
    fn receive(&mut self, round: Round) -> Result<Vec<Reply>, End> {
        if self.steps.is_none() {
            return Err(End::BadMessage);
        }
        let (readers, last) = (self.quorum.places(readers(&round.fields)), self.last);
        let told = round.told();
        // A test of a packed batch's reply can fail before the steps read the round. Each message is in the
        // log already.
        let (inbound, replies) = match round.replies(self.opened) {
            Ok(formed) => formed,
            Err(end) => {
                self.steps = None;
                return Err(self.fail(end));
            }
        };
        if let Some(log) = &mut self.log {
            log.received(&inbound, told, &replies);
        }
        if let Err(end) = self.run_on(Some(inbound)) {
            return Err(self.fail(end));
        }
        self.readers = readers;
        Ok(if last { Vec::new() } else { replies })
    }

    /// Ends the run on a failed test, and opens the inquiry of a batch that failed before its commit point
    /// with no cheater identified.
    fn fail(&mut self, end: End) -> End {
        self.failed.raise();
        self.inquiry = match self.log.take() {
            Some(log) if self.opened > 1 && self.found.cheaters.is_empty() => Some(Inquiry::new(log)),
            _ => None,
        };
        end
    }

    /// Ends the run on an answer that is no message of the round. Other answers may still come.
    fn note(&mut self, place: usize, answer: &[u8]) -> Result<Option<Vec<Reply>>, End> {
        if self.noted.contains(&place) {
            return Err(End::NoRun);
        }
        self.noted.push(place);
        (self.steps, self.done, self.ready, self.log) = (None, None, None, None);
        self.failed.raise();
        blame(&self.whole, place, answer, &mut self.found);
        let mut round = self.round.take().ok_or(End::BadMessage)?;
        round.taken[place] = true;
        if round.whole() {
            return Err(End::BadMessage);
        }
        self.round = Some(round);
        Ok(None)
    }

    /// Whether a test has failed after round 1 and before the commit point of a batch with no finding, so
    /// that `End` goes to each party in place of the reply.
    pub fn asks_disclosure(&self) -> bool {
        self.inquiry.is_some()
    }

    /// Takes the disclosure of the party at this place. One that nothing awaits changes nothing.
    pub fn take_disclosure(&mut self, place: usize, disclosure: &[u8]) -> Result<(), End> {
        match &mut self.inquiry {
            Some(inquiry) => inquiry.take(place, disclosure),
            None => Err(End::NoRun),
        }
    }

    /// Takes a complaint in a round of a batch or of a signing session, and ends the batch. It gives
    /// `BadMessage` once all parties have answered. While an inquiry is open, `take_disclosure` takes it.
    pub fn take_complaint(&mut self, place: usize, complaint: &[u8]) -> Result<(), End> {
        self.end_with_batch();
        if self.opened == 0 || !self.quorum.kind.is_batch() || place >= self.quorum.len() {
            return Err(End::NoRun);
        }
        if self.inquiry.is_some() {
            return self.take_disclosure(place, complaint);
        }
        // A round that closed on a noted answer takes complaints of parties that are not yet noted until the
        // finding is taken. Else a test has failed, or the last reply is formed and `take_last` of the batch
        // takes the complaints on it.
        if self.round.is_none() && self.noted.is_empty() {
            return Err(End::NoRun);
        }
        // A helper sends nothing after its echo *committed*, so once the round of that echo has taken its
        // message, a complaint of that helper is dropped. That round alone takes a helper's message and gives
        // it no reply, and after it `quorum` holds the signers alone.
        let mut committed = false;
        if let Some(round) = &self.round {
            let readers = self.quorum.places(readers(&round.fields));
            let unread = place < readers.start || place >= readers.end;
            committed = place < round.taken.len() && round.taken[place] && unread;
        }
        if self.quorum.is_helper(place) && committed {
            return Err(End::NoRun);
        }
        self.note(place, complaint)?;
        Ok(())
    }

    /// Takes a complaint on the last reply of a ready batch or of one of its signing sessions. It counts only
    /// as a dispute pair, and then ends the batch, which takes further complaints on the same reply. A
    /// first complaint changes nothing once a signing session has failed.
    pub fn take_last(&mut self, place: usize, complaint: &[u8]) -> Result<(), End> {
        if place >= self.quorum.len() || (self.noted.is_empty() && self.failed()) {
            return Err(End::NoRun);
        }
        let mut shown = nothing();
        blame(&self.whole, place, complaint, &mut shown);
        if shown.pairs.is_empty() {
            return Err(End::NoRun);
        }
        // A session on another thread may have failed since the test above, and it then gives the finding.
        if self.noted.is_empty() {
            self.failed.raise();
            if self.failed.raised_apart() {
                return Err(End::NoRun);
            }
        }
        self.note(place, complaint)?;
        Ok(())
    }

    /// Whether the batch or one of its signing sessions has failed.
    pub fn failed(&self) -> bool {
        self.failed.raised()
    }

    /// Whether a complaint or a malformed message has come.
    pub fn noted(&self) -> bool {
        !self.noted.is_empty()
    }

    /// What has been noted since the last call. Further complaints may come.
    pub fn found(&mut self) -> Finding {
        core::mem::replace(&mut self.found, nothing())
    }

    /// Ends the run and says what it has shown: cheaters, dispute pairs, silent parties, an inconsistent
    /// list, or what the disclosures and the replay give. At a deadline each party that still owes a message
    /// or a disclosure is silent. Key generation and resharing show nothing.
    pub fn finding(&mut self, late: bool) -> Finding {
        self.finding_on(late, &InTurn)
    }

    /// The same, with this way to run the replays.
    fn finding_on<S: Sides>(&mut self, late: bool, sides: &S) -> Finding {
        // The flag is raised first, so that of two holders on two threads one alone gives the finding.
        if !self.owing().is_empty() {
            self.failed.raise();
        }
        self.end_with_batch();
        let owing = self.owing();
        let mut found = self.found();
        if let Some(inquiry) = self.inquiry.take() {
            found = inquiry.finding(sides);
        }
        if late {
            for k in 0..owing.len() {
                found.silent.push(self.quorum.point(owing[k]));
            }
        }
        (self.steps, self.round, self.done, self.ready, self.log, self.opened) =
            (None, None, None, None, None, 0);
        if self.quorum.kind.is_batch() { found } else { nothing() }
    }
}

/// Notes an answer that is no message of its round. A complaint that names another party of S gives a dispute
/// pair, and anything else identifies the sender as a cheater.
pub fn blame(quorum: &Quorum, place: usize, answer: &[u8], found: &mut Finding) {
    let own = quorum.point(place);
    if answer.len() == 1 && answer[0] != own && quorum.old.contains(&answer[0]) {
        let other = answer[0];
        found.pairs.push(if own < other { (own, other) } else { (other, own) });
    } else {
        found.cheaters.push(own);
    }
}

/// A reply that holds nothing.
pub fn blank(round: usize) -> Reply {
    Reply { common: Arc::new(Vec::new()), private: Vec::new(), round }
}

/// What the coordinator has gathered of one field.
enum Gathered {
    /// Each party's bytes.
    Entries(Vec<Vec<u8>>),
    /// One sum for each vector.
    Sums(Vec<Vec<u64>>),
    /// A field of a packed batch's route that holds no deals or no tables for the coordinator. The
    /// coordinator refuses it and keeps none of its bytes.
    Revealed,
    /// The slot values of a `Give` field, with each party's values folded in as its message arrived, and the
    /// coordinator's own entry. The coordinator keeps no message of the field.
    Read(Vec<Fp>, Vec<u8>),
    /// A `Pack` field's entries for the coordinator and their covers, decoded from each dealer's message as
    /// it arrived.
    Decoded(Decoded),
}

/// The messages of one round, as they come.
pub struct Round {
    fields: Vec<Field>,
    quorum: Arc<Quorum>,
    gathered: Vec<Gathered>,
    /// Whether each place has sent its message or has left the run.
    taken: Vec<bool>,
}

impl Round {
    pub fn new(fields: Vec<Field>, mut data: Data, quorum: Arc<Quorum>) -> Self {
        let mut gathered = Vec::new();
        for i in 0..fields.len() {
            let own = if i < data.len() { core::mem::replace(&mut data[i], Vec::new()) } else { Vec::new() };
            gathered.push(Gathered::new(&fields[i], own, quorum.len()));
        }
        // Each party that is still in the run sends, and one with no field sends the empty message. Only the
        // old parties of a resharing stand before the senders, once they have sent their last message.
        let (senders, mut taken) = (quorum.places(senders(&fields)), Vec::new());
        for place in 0..quorum.len() {
            taken.push(place < senders.start);
        }
        Self { fields, quorum, gathered, taken }
    }

    /// Whether the place has a field in this round.
    fn sends(&self, place: usize) -> bool {
        self.quorum.has(senders(&self.fields), place)
    }

    fn whole(&self) -> bool {
        for place in 0..self.taken.len() {
            if !self.taken[place] {
                return false;
            }
        }
        true
    }

    /// The places whose message has not come.
    fn owing(&self) -> Vec<usize> {
        let mut owing = Vec::new();
        for place in 0..self.taken.len() {
            if !self.taken[place] {
                owing.push(place);
            }
        }
        owing
    }

    pub fn take(&mut self, place: usize, message: &[u8]) -> Result<(), End> {
        if place >= self.taken.len() || self.taken[place] {
            return Err(End::NoRun);
        }
        let mut form = Vec::new();
        for i in 0..self.fields.len() {
            form.extend_from_slice(&self.fields[i].sent_in(&self.quorum, place));
        }
        if !fits(&form, message) {
            return Err(End::BadMessage);
        }
        self.taken[place] = true;
        let mut at = 0;
        for i in 0..self.fields.len() {
            if self.fields[i].sends(&self.quorum, place) {
                let length = len(&self.fields[i].sent_in(&self.quorum, place));
                self.gathered[i].take(&self.fields[i], place, &message[at..at + length]);
                at += length;
            }
        }
        Ok(())
    }

    /// The number of the first field that goes to the coordinator alone, entry by entry.
    fn told(&self) -> Option<usize> {
        for i in 0..self.fields.len() {
            if matches!(self.fields[i].route(), Route::Told) {
                return Some(i);
            }
        }
        None
    }

    /// An empty private part for each place, with room for its deal strings only or for all that it gets.
    fn rooms(&self, strings: bool) -> Vec<Vec<u8>> {
        let mut rooms = Vec::new();
        for place in 0..self.quorum.len() {
            let mut room = 0;
            for i in 0..self.fields.len() {
                if !strings || matches!(self.fields[i].route(), Route::Dealt | Route::Pack) {
                    room += len(&self.fields[i].private_in(&self.quorum, place));
                }
            }
            rooms.push(Vec::with_capacity(room));
        }
        rooms
    }

    /// Only the private part of each place's reply, for a replay: the strings of a deal and the sums of a
    /// packed deal.
    pub fn strings(mut self) -> Vec<Vec<u8>> {
        let mut private = self.rooms(true);
        for i in 0..self.fields.len() {
            let gathered = core::mem::replace(&mut self.gathered[i], Gathered::Sums(Vec::new()));
            match (gathered, self.fields[i].route()) {
                (Gathered::Entries(entries), Route::Dealt) => {
                    hand_out(&self.fields[i], &self.quorum, entries, &mut Vec::new(), &mut private);
                }
                (Gathered::Decoded(dealt), Route::Pack) => {
                    if let Some(deals) = &self.fields[i].packing.deals {
                        routes::sums_again_decoded(deals, &dealt, &mut private);
                    }
                }
                _ => {}
            }
        }
        private
    }

    fn replies(mut self, round: usize) -> Result<(Inbound, Vec<Reply>), End> {
        let (mut common, mut private, mut held) = (Vec::new(), self.rooms(false), Vec::new());
        for i in 0..self.fields.len() {
            let gathered = core::mem::replace(&mut self.gathered[i], Gathered::Sums(Vec::new()));
            held.push(gathered.reply(&self.fields[i], &self.quorum, &mut common, &mut private)?);
        }
        let (common, readers, mut replies) =
            (Arc::new(common), self.quorum.places(readers(&self.fields)), Vec::new());
        for place in 0..private.len() {
            if place < readers.start || place >= readers.end {
                replies.push(blank(round));
            } else {
                let private = core::mem::replace(&mut private[place], Vec::new());
                replies.push(Reply { common: common.clone(), private, round });
            }
        }
        Ok((Inbound { common, held }, replies))
    }
}

impl Gathered {
    /// What the coordinator holds of a field before any message, with its own entry if it adds the field.
    fn new(field: &Field, own: Vec<u8>, parties: usize) -> Self {
        match field.route() {
            Route::Summed | Route::Kept => {
                let mut sums = Vec::new();
                for k in 0..field.entry.len() {
                    sums.push(vec![0; field.entry[k].count]);
                }
                Self::Sums(sums)
            }
            Route::Added => Self::Entries(vec![own]),
            Route::Give => match &field.packing.gives {
                Some(gives) => Self::Read(unread(gives, &field.packing.reveals), own),
                None => Self::Revealed,
            },
            Route::Pack => match &field.packing.deals {
                Some(deals) => Self::Decoded(Decoded::room(deals)),
                None => Self::Revealed,
            },
            _ => Self::Entries(vec![Vec::new(); parties]),
        }
    }

    /// Takes the bytes of the field in the message of a place, after they have passed their test of form.
    fn take(&mut self, field: &Field, place: usize, bytes: &[u8]) {
        let entry = &field.entry;
        match self {
            Self::Entries(entries) => entries[place] = bytes.to_vec(),
            Self::Revealed => {}
            Self::Sums(sums) => {
                let mut at = 0;
                for k in 0..entry.len() {
                    add(&mut sums[k], entry[k], &bytes[at..at + entry[k].len()]);
                    at += entry[k].len();
                }
            }
            Self::Read(read, _) => {
                if let Some(gives) = &field.packing.gives {
                    let count = read.len() / gives.shape().k();
                    fold_entry(gives, count, place, bytes, read);
                }
            }
            Self::Decoded(dealt) => {
                if let Some(deals) = &field.packing.deals {
                    decode_entry(deals, place, bytes, dealt);
                }
            }
        }
    }

    /// Puts the field into the parts of the reply, and gives what the coordinator alone holds of it. Only a
    /// route of a packed batch can fail here, on a test that the coordinator makes as it forms the reply.
    fn reply(
        self,
        field: &Field,
        quorum: &Quorum,
        common: &mut Vec<u8>,
        private: &mut [Vec<u8>],
    ) -> Result<Vec<Vec<u8>>, End> {
        Ok(match (self, field.route()) {
            // A field of either packed route that holds no deals or no tables for the coordinator is refused.
            (Self::Revealed, _) => return Err(End::BadMessage),
            (Self::Read(read, own), _) => match &field.packing.gives {
                Some(gives) => return routes::reply_read(field, gives, read, &own, common, private),
                None => return Err(End::BadMessage),
            },
            (Self::Decoded(dealt), _) => match &field.packing.deals {
                Some(deals) => routes::reply_decoded(deals, &dealt, private),
                None => return Err(End::BadMessage),
            },
            (Self::Entries(entries), Route::Told) => entries,
            (Self::Entries(entries), Route::Added) => {
                assert!(
                    fits(&field.entry, &entries[0]),
                    "the coordinator's own entry has the form of its field"
                );
                // All messages of the round are in, so a salt need stay secret no longer. The images are public.
                opened_slice!(&entries[0]);
                common.extend_from_slice(&entries[0]);
                Vec::new()
            }
            (Self::Entries(entries), _) => hand_out(field, quorum, entries, common, private),
            (Self::Sums(sums), Route::Kept) => {
                let mut kept = Vec::new();
                write_sums(&field.entry, &sums, &mut kept);
                vec![kept]
            }
            (Self::Sums(sums), _) => {
                write_sums(&field.entry, &sums, common);
                vec![Vec::new()]
            }
        })
    }
}

/// Adds the values of a vector to their sums, modulo its modulus.
fn add(sums: &mut [u64], vector: Vector, bytes: &[u8]) {
    let (values, modulus) = (vector.read_words(bytes), vector.modulus);
    for k in 0..values.len() {
        let sum = sums[k] + values[k];
        sums[k] = if sum >= modulus { sum - modulus } else { sum };
    }
}

fn write_sums(entry: &[Vector], sums: &[Vec<u64>], out: &mut Vec<u8>) {
    for k in 0..entry.len() {
        entry[k].write_words(out, &sums[k]);
    }
}

/// Lists and forwards the entries of a field. It gives back only the entries of the first round of OpenLong,
/// without their tags.
fn hand_out(
    field: &Field,
    quorum: &Quorum,
    mut entries: Vec<Vec<u8>>,
    common: &mut Vec<u8>,
    private: &mut [Vec<u8>],
) -> Vec<Vec<u8>> {
    let senders = quorum.places(field.from);
    for sender in senders.start..senders.end {
        // Deal strings take much memory with many parties, so each entry is dropped once it is forwarded.
        let mut entry = core::mem::replace(&mut entries[sender], Vec::new());
        let bare = entry.len() - field.tags_in(quorum, sender);
        match field.route() {
            Route::Direct | Route::Dealt => {
                hand(field, quorum, sender, &entry, len(field.entry_of(quorum, sender)), private);
            }
            Route::Spread(_) => {
                let (rows, each) = (field.spread(quorum, &entry[..bare]), field.symbols(quorum).len());
                hand_tags(field, quorum, sender, &rows, each, &entry[bare..], private);
                entry.truncate(bare);
                entries[sender] = entry;
            }
            Route::Echo(_) => {
                hand_tags(field, quorum, sender, &[], 0, &entry[bare..], private);
                common.extend_from_slice(&entry[..bare]);
            }
            Route::Listed => common.extend_from_slice(&entry),
            _ => {}
        }
    }
    entries
}

/// Forwards each piece of this length in a sender's entry to its receiver.
fn hand(field: &Field, quorum: &Quorum, sender: usize, entry: &[u8], length: usize, private: &mut [Vec<u8>]) {
    let (receivers, mut at) = (field.takers(quorum), 0);
    for place in receivers.start..receivers.end {
        if gets_piece(field, quorum, sender, place) {
            put(private, place, &entry[at..at + length]);
            at += length;
        }
    }
}

/// Whether a receiver gets a piece of the entry of a sender.
fn gets_piece(field: &Field, quorum: &Quorum, sender: usize, place: usize) -> bool {
    match field.route() {
        Route::Dealt => field.deals(quorum, sender, place),
        _ => place != sender,
    }
}

/// Appends bytes to the private part of a place.
fn put(private: &mut [Vec<u8>], place: usize, bytes: &[u8]) {
    private[place].extend_from_slice(bytes);
}

/// Forwards to each other receiver its row of this length, which is 0 in an echo, and its tag.
fn hand_tags(
    field: &Field,
    quorum: &Quorum,
    sender: usize,
    rows: &[u8],
    each: usize,
    tags: &[u8],
    private: &mut [Vec<u8>],
) {
    let (receivers, mut at) = (field.takers(quorum), 0);
    for place in receivers.start..receivers.end {
        if place != sender {
            put(private, place, &rows[each * place..each * (place + 1)]);
            put(private, place, &tags[at..at + TAG]);
            at += TAG;
        }
    }
}
