//! Sessions as state machines, and the two drivers that run them: a party, from bytes to bytes, and the coordinator.
use crate::channel::{Channel, Landed, Round, Wiped};
use crate::error::{Abort, check, due};
use crate::field::Fp;
use crate::gather::Gather;
use crate::secret::Secret;
use crate::wire::readers;

/// What a session does next.
pub enum Next {
    /// A round whose reply the session awaits.
    Round(Round),
    /// The same, once the party has stored these bytes.
    Store(Secret<Vec<u8>>, Round),
    /// A party's last message, which has no reply. The coordinator still reads what came.
    Last(Round),
    /// The session is over.
    Done,
}

/// One kind of session, whose steps parties and the coordinator share. Callers use it as a bound alone.
pub trait Session {
    /// What each step reads beside the reply.
    type Context;
    /// What a party holds at the end.
    type AtParty;
    /// What the coordinator holds at the end.
    type AtCoordinator;
    /// The session's channel.
    fn channel(&mut self) -> &mut Channel;
    /// Whether the context holds what a party's next step reads. Party::round tests it first, as another driver must.
    fn served(&self, _context: &Self::Context) -> bool {
        true
    }
    /// Takes the reply to the last round and moves on.
    fn step(&mut self, context: &Self::Context, landed: Landed) -> Result<Next, Abort>;
    /// The opened values and then each signer's values, from the sums of the engine's products.
    fn hand_out(&self, sums: &[u64]) -> Vec<Vec<Fp>>;
    /// A party's result.
    fn party_result(&mut self) -> Result<Self::AtParty, Abort>;
    /// The coordinator's result.
    fn coordinator_result(&mut self) -> Result<Self::AtCoordinator, Abort>;
}

/// What a party does after a reply.
pub enum Step<T> {
    /// It sends this message and awaits the reply.
    Send(Vec<u8>),
    /// It sends nothing in this round and awaits the reply.
    Listen,
    /// It first stores its share durably, as these bytes, then sends the message and awaits the reply. The stored
    /// share serves from then on, also if the reply fails.
    Store(Secret<Vec<u8>>, Vec<u8>),
    /// It sends its last message, which has no reply.
    Last(Vec<u8>),
    /// The session is over.
    Done(T),
}

/// One party in one session. Its secrets and the block of its state are erased when the session ends, by an abort too.
/// A context that fails Session::served ends nothing, and one that a step refuses ends the session.
pub struct Party<S> {
    session: Option<Wiped<S>>,
}

fn advance<S: Session>(
    session: &mut S,
    context: &S::Context,
    incoming: &[u8],
) -> Result<Step<S::AtParty>, Abort> {
    let landed = session.channel().receive(incoming)?;
    match session.step(context, landed)? {
        Next::Round(round) => match session.channel().send(round) {
            Some(message) => Ok(Step::Send(message)),
            None => Ok(Step::Listen),
        },
        Next::Store(bytes, round) => Ok(Step::Store(bytes, due(session.channel().send(round))?)),
        Next::Last(round) => Ok(Step::Last(session.channel().message(&round))),
        Next::Done => Ok(Step::Done(session.party_result()?)),
    }
}

/// Whether the party awaits a further reply.
fn goes_on<T>(step: &Result<Step<T>, Abort>) -> bool {
    matches!(step, Ok(Step::Send(_)) | Ok(Step::Listen) | Ok(Step::Store(_, _)))
}

impl<S: Session> Party<S> {
    /// The party with its first message.
    pub fn begin(session: S, first: Round) -> Result<(Self, Vec<u8>), Abort> {
        let mut session = Wiped::new(session);
        let message = due(session.channel().send(first))?;
        Ok((Self { session: Some(session) }, message))
    }

    fn served(&self, context: &S::Context) -> bool {
        match &self.session {
            Some(session) => session.served(context),
            None => true,
        }
    }

    /// Takes the coordinator's reply to the last round. A context that fails Session::served is refused
    /// before the reply is read, and the session goes on.
    pub fn round(&mut self, context: &S::Context, incoming: &[u8]) -> Result<Step<S::AtParty>, Abort> {
        ct::wiped!(1 << 18, {
            check(Abort::Task, self.served(context))?;
            let mut session = due(self.session.take())?;
            let step = advance(&mut *session, context, incoming);
            if goes_on(&step) {
                self.session = Some(session);
            }
            step
        })
    }
}

/// The replies to one round. Each is a common part, thinner for the new parties of a resharing, and a private part.
pub struct Replies {
    common: Vec<u8>,
    thin: Vec<u8>,
    private: Vec<Vec<u8>>,
    /// The place of the first new party.
    new: usize,
}

impl Replies {
    fn of(landed: &Landed, private: Vec<Vec<u8>>) -> Self {
        let thin = if landed.parties().new > 0 { landed.thinned() } else { Vec::new() };
        Self { common: landed.all_common().to_vec(), thin, private, new: landed.parties().signers.len() }
    }

    /// Whether all readers get the same bytes, the common part alone.
    pub fn alike(&self) -> bool {
        let mut alike = self.thin.is_empty();
        for i in 0..self.private.len() {
            alike &= self.private[i].is_empty();
        }
        alike
    }

    /// The common part as the party at this place reads it.
    pub fn common(&self, place: usize) -> &[u8] {
        if place >= self.new { &self.thin } else { &self.common }
    }

    /// The private part for the party at this place.
    pub fn private(&self, place: usize) -> &[u8] {
        if place < self.private.len() { &self.private[place] } else { &self.common[..0] }
    }

    /// The whole reply to the party at this place.
    pub fn to(&self, place: usize) -> Vec<u8> {
        let mut bytes = self.common(place).to_vec();
        bytes.extend_from_slice(self.private(place));
        bytes
    }
}

/// What the coordinator gives once a round is whole.
pub struct Turn<T> {
    /// The places that take a reply. After Step::Last at the signers only new parties take one.
    pub readers: Vec<usize>,
    /// The replies.
    pub replies: Replies,
    /// The result, if the session is over once the replies have left.
    pub done: Option<T>,
}

/// The coordinator of one session, as it acts when it follows the protocol. No party trusts it. Places number the
/// signers from 0 in rising order, and then the new parties of a resharing.
pub struct Coordinator<S> {
    session: S,
    gather: Option<Gather>,
    last: bool,
}

impl<S: Session> Coordinator<S> {
    /// The coordinator of a session whose first round is open.
    pub fn begin(mut session: S, first: Round) -> Self {
        let gather = Gather::new(first.fields, session.channel().parties.clone());
        Self { session, gather: Some(gather), last: false }
    }

    /// The places whose message the open round still lacks.
    pub fn owing(&self) -> Vec<usize> {
        match &self.gather {
            Some(gather) => gather.owing(),
            None => Vec::new(),
        }
    }

    /// Takes the message of the party at this place. A refused message changes nothing.
    pub fn take(&mut self, place: usize, message: &[u8]) -> Result<(), Abort> {
        match &mut self.gather {
            Some(gather) => gather.take(place, message),
            None => Err(Abort::OutOfTurn),
        }
    }

    /// Closes the round once all messages are in, gives the replies, and opens the next round.
    pub fn close(&mut self, context: &S::Context) -> Result<Turn<S::AtCoordinator>, Abort> {
        check(Abort::OutOfTurn, self.owing().is_empty())?;
        let gather = due(self.gather.take())?;
        let handed = self.session.hand_out(gather.products());
        let (landed, private) = gather.close(handed);
        let (readers, replies) = (self.readers(&landed), Replies::of(&landed, private));
        self.session.channel().absorb(&landed);
        let done = match self.session.step(context, landed)? {
            Next::Round(round) | Next::Store(_, round) => self.open(round, false),
            Next::Last(round) => self.open(round, true),
            Next::Done => Some(self.session.coordinator_result()?),
        };
        Ok(Turn { readers, replies, done })
    }

    fn readers(&self, landed: &Landed) -> Vec<usize> {
        if self.last {
            return Vec::new();
        }
        let (group, mut places) = (landed.parties().places(readers(landed.fields())), Vec::new());
        for place in group.start..group.end {
            places.push(place);
        }
        places
    }

    fn open(&mut self, round: Round, last: bool) -> Option<S::AtCoordinator> {
        self.gather = Some(Gather::new(round.fields, self.session.channel().parties.clone()));
        self.last = last;
        None
    }
}

#[cfg(test)]
mod tests;
