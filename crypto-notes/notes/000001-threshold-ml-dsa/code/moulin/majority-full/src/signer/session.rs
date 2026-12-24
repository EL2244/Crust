//! The coordinator's side of a run. The claims on the key hold even if the coordinator is corrupt. It holds
//! the first and second salt, which must stay secret until their replies are sent, or cheaters can spoil
//! attempts without being identified.
use core::ops::Range;

use super::values::salts;
use super::{Committee, Opening, Reported, Signature, Signed, Task};
use crate::coordinator::{blank, nothing};
use crate::error::Error;
use crate::{Coordinator, End, Filled, Finding, Reply, Turn};

/// A party of a run: one of S, or a new party of a resharing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Party {
    /// A party of S, by its index in the committee.
    Old(u8),
    /// A party of the new committee of a resharing, by its index there, from 1.
    New(u8),
}

/// One key generation, batch, resharing or signing session at the coordinator. It ends by giving `Out`.
///
/// After an error or a drop, parties may have stored the key share, new parties may hold it, and the message
/// may be signed.
///
/// A signing session ends once its batch has failed elsewhere. It then awaits nobody, takes nothing and shows
/// no finding, and the caller ends the run at the parties. One whose last round was whole still gives its
/// signatures.
pub struct Session<Out> {
    /// The coordinator, until a ready batch takes it over.
    coordinator: Option<Coordinator>,
    /// The parties of the run by place: S, and then the new parties of a resharing.
    places: Vec<Party>,
    out: core::marker::PhantomData<Out>,
}

/// What a session gives: the name of the new stored share, a ready batch, or the signatures of a signing
/// session. A corrupt party can force a miss. An outcome at the coordinator does not show that each party
/// passed the last step.
pub trait Outcome: Sized {
    #[doc(hidden)]
    fn of(turn: Turn, coordinator: &mut Option<Coordinator>, places: &[Party]) -> Result<Self, Error>;
}

impl Outcome for [u8; 64] {
    fn of(_: Turn, coordinator: &mut Option<Coordinator>, _: &[Party]) -> Result<Self, Error> {
        match coordinator {
            Some(coordinator) => coordinator.name().ok_or(Error::NoSuchRun),
            None => Err(Error::NoSuchRun),
        }
    }
}

/// The index of a party of S. A batch has no other parties.
fn old_index(party: Party) -> u8 {
    match party {
        Party::Old(index) => index,
        Party::New(_) => 0,
    }
}

impl Outcome for ReadyBatch {
    fn of(_: Turn, coordinator: &mut Option<Coordinator>, places: &[Party]) -> Result<Self, Error> {
        let coordinator = coordinator.take().ok_or(Error::NoSuchRun)?;
        // After its commit point a packed batch goes on among its signers W alone, which are the first places
        // of S.
        let mut parties = Vec::new();
        for place in 0..coordinator.quorum().len() {
            parties.push(old_index(places[place]));
        }
        Ok(Self { coordinator, parties })
    }
}

/// The first signature that the signing session gave, if any.
impl Outcome for Option<Signature> {
    fn of(turn: Turn, coordinator: &mut Option<Coordinator>, places: &[Party]) -> Result<Self, Error> {
        let signatures = <Vec<Signature>>::of(turn, coordinator, places)?;
        Ok(if signatures.is_empty() { None } else { Some(signatures[0].clone()) })
    }
}

/// Each signature that the signing session gave, in the order of its attempts. Each signs the session's
/// message.
impl Outcome for Vec<Signature> {
    fn of(turn: Turn, _: &mut Option<Coordinator>, _: &[Party]) -> Result<Self, Error> {
        let Turn::Signed(mut signed) = turn else { return Err(Error::NoSuchRun) };
        let mut signatures = Vec::new();
        for k in 0..signed.len() {
            signatures.push(Signature(core::mem::replace(&mut signed[k], Vec::new())));
        }
        Ok(signatures)
    }
}

/// These parties of S, as places of a run.
fn old(parties: &[u8]) -> Vec<Party> {
    let mut places = Vec::new();
    for k in 0..parties.len() {
        places.push(Party::Old(parties[k]));
    }
    places
}

/// Whether these are T or more parties of the committee, in rising order.
fn enough(committee: &Committee, parties: &[u8]) -> bool {
    if parties.len() < crate::quorum::least_set(&committee.0) || !committee.0.holds(parties) {
        return false;
    }
    for k in 1..parties.len() {
        if parties[k - 1] >= parties[k] {
            return false;
        }
    }
    true
}

/// The place of a party in a run.
fn place_of(places: &[Party], party: Party) -> Result<usize, Error> {
    for place in 0..places.len() {
        if places[place] == party {
            return Ok(place);
        }
    }
    Err(Error::NoSuchRun)
}

/// The parties at these places of a run.
fn parties_at(places: &[Party], chosen: &[usize]) -> Vec<Party> {
    let mut parties = Vec::new();
    for k in 0..chosen.len() {
        parties.push(places[chosen[k]]);
    }
    parties
}

impl Session<[u8; 64]> {
    /// Opens a key generation on all parties of the committee, and gives the task for each party.
    pub fn key_generation(committee: &Committee) -> Result<(Self, Task), Error> {
        let (coordinator, task) =
            Coordinator::key_generation(committee.as_bytes()).ok_or(Error::BadCommittee)?;
        let places = old(&coordinator.quorum().old);
        Ok((Self::open(coordinator, places)?, Task(task)))
    }
}

impl Session<ReadyBatch> {
    /// Opens a batch of 4 to 32 attempts, in fours, on T or more parties in rising order, and gives the task.
    /// It takes fewer attempts if the deal to so many parties would pass its cap. It draws 128 bytes in one
    /// call of the random source, and the first and second salt are the hashes of their halves. Parties that
    /// can guess them can spoil attempts without being identified.
    pub fn batch<F: Filled>(
        key: &Reported,
        parties: &[u8],
        attempts: u8,
        source: impl FnOnce(&mut [u8]) -> F,
    ) -> Result<(Self, Task), Error> {
        // The salts go to all parties, so they are hashes and show no byte of the source.
        let fresh = salts(source)?;
        Self::batch_on(key, parties, attempts, fresh)
    }

    /// Opens a packed batch as `batch` does, on the parties S, the packing factor and the number of signers
    /// that `Plan::widen` gives. Its polynomials pack that many values, at least 2, and its least parties up
    /// to the number of signers keep the outputs, while the others are helpers until the commit point.
    pub fn packed<F: Filled>(
        key: &Reported,
        parties: &[u8],
        attempts: u8,
        part: [u8; 2],
        source: impl FnOnce(&mut [u8]) -> F,
    ) -> Result<(Self, Task), Error> {
        // As in `batch`, the salts are hashes of the source's bytes.
        let fresh = salts(source)?;
        Self::packed_on(key, parties, attempts, part, fresh)
    }

    /// The same as `packed`, on the first and second salt. `part` holds the packing factor and then the
    /// number of signers.
    fn packed_on(
        key: &Reported,
        parties: &[u8],
        attempts: u8,
        part: [u8; 2],
        fresh: [[u8; 64]; 2],
    ) -> Result<(Self, Task), Error> {
        if !enough(&key.committee, parties) {
            return Err(Error::BadBatch);
        }
        let opened =
            Coordinator::packed(&key.report, key.committee.as_bytes(), parties, attempts, part, fresh);
        let (coordinator, task) = opened.ok_or(Error::BadBatch)?;
        Ok((Self::open(coordinator, old(parties))?, Task(task)))
    }

    /// The same as `batch`, on the first and second salt.
    fn batch_on(
        key: &Reported,
        parties: &[u8],
        attempts: u8,
        fresh: [[u8; 64]; 2],
    ) -> Result<(Self, Task), Error> {
        if !enough(&key.committee, parties) {
            return Err(Error::BadBatch);
        }
        let (coordinator, task) =
            Coordinator::batch(&key.report, key.committee.as_bytes(), parties, attempts, fresh)
                .ok_or(Error::BadBatch)?;
        Ok((Self::open(coordinator, old(parties))?, Task(task)))
    }
}

impl Session<[u8; 64]> {
    /// Opens a resharing of a key from T or more parties of its committee, in rising order, to all parties of
    /// a new committee, and gives the task for each party, old and new. A member who stays runs a second
    /// signer on a new seed.
    pub fn resharing(key: &Reported, parties: &[u8], new: &Committee) -> Result<(Self, Task), Error> {
        if !enough(&key.committee, parties) || !key.committee.may_reshare_to(new).is_ok() {
            return Err(Error::BadResharing);
        }
        let opened = Coordinator::resharing(&key.report, key.committee.as_bytes(), parties, new.as_bytes());
        let (coordinator, task) = opened.ok_or(Error::BadResharing)?;
        let mut places = old(parties);
        for place in 0..new.parties() {
            places.push(Party::New(place + 1));
        }
        Ok((Self::open(coordinator, places)?, Task(task)))
    }
}

impl<Out: Outcome> Session<Out> {
    fn open(mut coordinator: Coordinator, places: Vec<Party>) -> Result<Self, Error> {
        coordinator.turn()?;
        Ok(Self { coordinator: Some(coordinator), places, out: core::marker::PhantomData })
    }

    /// The parties of S, in rising order.
    pub fn parties(&self) -> Vec<u8> {
        let mut parties = Vec::new();
        for place in 0..self.places.len() {
            if let Party::Old(party) = self.places[place] {
                parties.push(party);
            }
        }
        parties
    }

    /// All parties of the run, S first.
    pub fn places(&self) -> &[Party] {
        &self.places
    }

    /// Takes the message of a party of S. The last message of a round gives a reply, to send whole, for each
    /// party that takes one: all of S, or the signers alone from the echo committed of a packed batch on.
    /// The list is empty if the round has no reply. Call `advance` then. A resharing takes its messages with
    /// `take_at`. Each error but `NoSuchRun` ends a batch or a signing session. Then ask for disclosures if
    /// `asks_disclosure` says so, and take the finding. A complaint is taken here too, in place of a message
    /// of the round. A party with no field in a round, such as one outside the dealers where they alone list
    /// their coins, sends the empty message, and the round awaits it.
    pub fn take(&mut self, party: u8, message: &[u8]) -> Result<Option<Vec<(u8, Reply)>>, Error> {
        let Some((readers, mut replies)) = self.replies(Party::Old(party), message)? else { return Ok(None) };
        let mut read = Vec::new();
        for place in readers.start..readers.end {
            if let Party::Old(party) = self.places[place] {
                read.push((party, core::mem::replace(&mut replies[place], blank(0))));
            }
        }
        Ok(Some(read))
    }

    /// Takes the message of a party, old or new. It gives what `take` gives, for each party that takes a
    /// reply. Old parties take none once they have reshared the key.
    pub fn take_at(&mut self, party: Party, message: &[u8]) -> Result<Option<Vec<(Party, Reply)>>, Error> {
        let Some((readers, mut replies)) = self.replies(party, message)? else { return Ok(None) };
        let mut read = Vec::new();
        for place in readers.start..readers.end {
            read.push((self.places[place], core::mem::replace(&mut replies[place], blank(0))));
        }
        Ok(Some(read))
    }

    /// The replies by place, with the range of places that take one.
    fn replies(&mut self, party: Party, message: &[u8]) -> Result<Option<(Range<usize>, Vec<Reply>)>, Error> {
        let place = place_of(&self.places, party)?;
        let Some(coordinator) = &mut self.coordinator else { return Err(Error::NoSuchRun) };
        let Some(replies) = coordinator.take(place, message)? else { return Ok(None) };
        Ok(Some((if replies.is_empty() { 0..0 } else { coordinator.readers() }, replies)))
    }

    /// Whether a test has failed after round 1 and before the commit point of a batch, with no cheater and no
    /// dispute pair. Then `End` goes to each party in place of the reply.
    pub fn asks_disclosure(&self) -> bool {
        match &self.coordinator {
            Some(coordinator) => coordinator.asks_disclosure(),
            None => false,
        }
    }

    /// Takes the disclosure of a party, after `End`.
    pub fn take_disclosure(&mut self, party: u8, disclosure: &[u8]) -> Result<(), Error> {
        let place = place_of(&self.places, Party::Old(party))?;
        let Some(coordinator) = &mut self.coordinator else { return Err(Error::NoSuchRun) };
        Ok(coordinator.take_disclosure(place, disclosure)?)
    }

    /// Takes a complaint, which ends a batch, or a signing session with its batch. `BadMessage` comes once
    /// all have answered, unless `asks_disclosure` holds. Outside a disclosure it gives `NoSuchRun` after a
    /// failed test. It does so after the last reply too, where `ReadyBatch::complaint` serves.
    pub fn take_complaint(&mut self, party: u8, complaint: &[u8]) -> Result<(), Error> {
        let place = place_of(&self.places, Party::Old(party))?;
        let Some(coordinator) = &mut self.coordinator else { return Err(Error::NoSuchRun) };
        Ok(coordinator.take_complaint(place, complaint)?)
    }

    /// Ends the run, and says what a batch or a signing session has shown, for the choice of the next set.
    /// After disclosures it replays the work of each party. At a deadline, which `late` says, each party that
    /// still owes an answer is silent. A signing session whose batch has failed elsewhere shows nothing. A
    /// finding holds only if the channels are authentic, and it binds nobody but this coordinator.
    pub fn finding(&mut self, late: bool) -> Finding {
        match &mut self.coordinator {
            Some(coordinator) => coordinator.finding(late),
            None => nothing(),
        }
    }

    /// The same, with the replay on several threads. The function gets the work, may call it on any number of
    /// threads, and returns once these calls have returned. Each call holds the memory of one party's batch.
    pub fn finding_by(&mut self, late: bool, side_by_side: impl Fn(&(dyn Fn() + Sync))) -> Finding {
        self.coordinator
            .as_mut()
            .map_or_else(Finding::default, |coordinator| coordinator.finding_by(late, &side_by_side))
    }

    /// Whether a complaint or a malformed message has come, so that the run has failed, even if parties still
    /// owe answers.
    pub fn noted(&self) -> bool {
        match &self.coordinator {
            Some(coordinator) => coordinator.noted(),
            None => false,
        }
    }

    /// The parties whose message or disclosure the run waits for now.
    pub fn owing(&self) -> Vec<Party> {
        match &self.coordinator {
            Some(coordinator) => parties_at(&self.places, &coordinator.owing()),
            None => Vec::new(),
        }
    }

    /// Moves the run on after the last message of a round. It gives `None` while the run goes on, and the
    /// outcome once, at the end.
    pub fn advance(&mut self) -> Result<Option<Out>, Error> {
        let Some(coordinator) = &mut self.coordinator else { return Err(Error::NoSuchRun) };
        match coordinator.turn()? {
            Turn::Round => Ok(None),
            turn => Ok(Some(Out::of(turn, &mut self.coordinator, &self.places)?)),
        }
    }
}

/// A batch that takes signing sessions, as the coordinator follows it. It does not show its key, and a name
/// binds nothing, so tie each signing session to the key file of its job, or the job ends under another key.
pub struct ReadyBatch {
    coordinator: Coordinator,
    parties: Vec<u8>,
}

impl ReadyBatch {
    /// The parties that go on with the batch after its commit point, in rising order.
    pub fn parties(&self) -> &[u8] {
        &self.parties
    }

    /// The dispute pair that the complaint of a party on the last reply of the batch or of a signing session
    /// gives. The batch has no attempts after it, its live signing sessions end with no finding, and it takes
    /// one complaint from each party. Bytes that name no other party of S, and a first complaint after a
    /// failed signing session, give `NoSuchRun` and change nothing.
    pub fn complaint(&mut self, party: u8, complaint: &[u8]) -> Result<Finding, Error> {
        let place = place_of(&old(&self.parties), Party::Old(party))?;
        match self.coordinator.take_last(place, complaint) {
            Err(End::NoRun) => Err(Error::NoSuchRun),
            _ => Ok(self.coordinator.found()),
        }
    }

    /// How many attempts the batch has left. It has none once a signing session has failed.
    pub fn attempts_left(&self) -> usize {
        if self.coordinator.failed() { 0 } else { self.coordinator.attempts().len() }
    }

    /// Opens a signing session on the next attempts of the batch, this many or all that are left, and gives
    /// the opening for each party. The attempts are used up whatever the session gives. The session gives its
    /// first signature with `Option<Signature>`, or all of them with `Vec<Signature>`. It takes a `Message`,
    /// or the key's `Holding`. A coordinator that chooses sets as in section 10 of specs/moulin-majority.md keeps
    /// one signing session live at a time, which this call does not test.
    pub fn signing<Out: Outcome>(
        &mut self,
        attempts: usize,
        message: &dyn Signed,
    ) -> Result<(Session<Out>, Opening), Error> {
        self.signing_on(attempts, message.bytes())
    }

    /// The same, on the bytes of the message.
    fn signing_on<Out: Outcome>(
        &mut self,
        attempts: usize,
        message: &[u8],
    ) -> Result<(Session<Out>, Opening), Error> {
        let left = self.coordinator.attempts();
        let count = if attempts < left.len() { attempts } else { left.len() };
        let (coordinator, opening) = self.coordinator.signing(&left[..count], message)?;
        Ok((Session::open(coordinator, old(&self.parties))?, Opening(opening)))
    }
}
