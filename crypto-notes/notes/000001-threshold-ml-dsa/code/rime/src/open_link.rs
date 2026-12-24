//! The face of the open form. A signer puts a frame before each reply, on the step that ran and the bytes that it
//! took. The coordinator hears replies on its own requests alone, keeps the list of parties, and holds one batch open
//! at a time. The steps inside (open.rs, judge.rs) read no frame.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::group::Group;
use crate::host::Step;
use crate::host::head;
use crate::judge::OpenSession;
use crate::link::Desk;
use crate::link::framed;
use crate::open;
use crate::open::OpenCommitted;
use crate::open::OpenOffer;
use crate::open::OpenRevealed;
use crate::params::Form;
use crate::session::Signer;

/// A party that holds a share of a key of the open form. Each step uses up its state, whatever the result.
pub struct OpenSigner {
    x: Box<Signer>,
}
/// A Reveal request with the state that it names, for the application to approve. Dropping it uses the state up.
pub struct OpenRequest {
    q: open::OpenRequest,
    head: Digest,
}
impl OpenRequest {
    /// The signer set, which Commit fixed.
    pub fn signers(&self) -> Parties {
        self.q.signers()
    }
    /// The context string.
    pub fn ctx(&self) -> &[u8] {
        self.q.context()
    }
    /// The message.
    pub fn msg(&self) -> &[u8] {
        self.q.message()
    }
}
/// The request to the peer of two signers, with the values of the other signer that end it.
pub struct OpenPair {
    r: OpenRequest,
    other: Vec<u8>,
}
impl OpenPair {
    /// The Reveal request, for the application to approve.
    pub fn request(&self) -> &OpenRequest {
        &self.r
    }
}

impl OpenSigner {
    /// The party of a seed, from the trusted description and the recovery data of a key of the open form.
    pub fn recover(seed: &Key, description: &[u8], data: &[u8]) -> Result<Self, Abort> {
        let x = Box::new(Signer::recover(seed, description, data)?);
        if x.g.row.form() == Form::Open { Ok(Self { x }) } else { Err(Abort::Refused) }
    }
    /// The group of the key.
    pub fn group(&self) -> &Group {
        self.x.group()
    }
    /// This party's number.
    pub fn party(&self) -> Party {
        self.x.party()
    }
    /// The acknowledgement of this key, as Signer::acknowledge gives it.
    pub fn acknowledge(&self, fresh: &Key) -> Result<Vec<u8>, Abort> {
        self.x.acknowledge(fresh)
    }
    fn head(&self, step: Step, request: &[u8]) -> Digest {
        head(&self.x.g.gid, self.x.share.i, step, request)
    }

    /// A first handle, from 48 fresh bytes. The request is a name of 32 bytes.
    pub fn offer(&self, request: &[u8], fresh: &[u8; 48]) -> Result<(OpenOffer, Vec<u8>), Abort> {
        if request.len() != 32 {
            return Err(Abort::Malformed);
        }
        let (o, hd) = self.x.open_offer(fresh)?;
        Ok((o, framed(&self.head(Step::Offer, request), hd)))
    }
    /// Commit, ahead of the message. It gives the state, the next handle, from 48 fresh bytes, and the reply.
    pub fn commit(
        &self,
        o: OpenOffer,
        request: &[u8],
        fresh: &[u8; 48],
    ) -> Result<(OpenCommitted, OpenOffer, Vec<u8>), Abort> {
        let (c, next, value) = self.x.open_commit(o, request, fresh)?;
        Ok((c, next, framed(&self.head(Step::Commit, request), value)))
    }
    /// Reads a Reveal request for a state, and runs the tests that come before the approval (V12, V13).
    pub fn read_reveal(&self, c: OpenCommitted, request: &[u8]) -> Result<OpenRequest, Abort> {
        let q = self.x.read_open_reveal(c, request)?;
        Ok(OpenRequest { q, head: self.head(Step::Reveal, request) })
    }
    /// Reveal, on the key, signers, context and message that the application approved (V14).
    pub fn reveal(
        &self,
        r: OpenRequest,
        gid: &Digest,
        signers: Parties,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<(OpenRevealed, Vec<u8>), Abort> {
        let (next, value) = self.x.open_reveal(r.q, gid, signers, ctx, msg)?;
        Ok((next, framed(&r.head, value)))
    }
    /// Sign.
    pub fn sign(&self, r: OpenRevealed, request: &[u8]) -> Result<Vec<u8>, Abort> {
        let value = self.x.open_sign(r, request)?;
        Ok(framed(&self.head(Step::Sign, request), value))
    }
    /// Two signers: reads the request to the peer.
    pub fn read_pair(&self, c: OpenCommitted, request: &[u8]) -> Result<OpenPair, Abort> {
        let (q, other) = self.x.read_open_pair(c, request)?;
        Ok(OpenPair { r: OpenRequest { q, head: self.head(Step::Pair, request) }, other })
    }
    /// Two signers: Reveal and Sign at once, for the peer, on the approved key, signers, context and message.
    pub fn reveal_and_sign(
        &self,
        p: OpenPair,
        gid: &Digest,
        signers: Parties,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let value = self.x.open_reveal_and_sign(p.r.q, gid, signers, ctx, msg, &p.other)?;
        Ok(framed(&p.r.head, value))
    }
}

/// The coordinator of one key. Requests and replies stand in the rising order of the signers, and an empty request is
/// not sent. An empty reply stands where no request was sent, where the timer ended with none, at begin for a signer
/// that forget has dropped since offer, or at revealed for the signer whose reply request_pair took. Abort::Refused
/// changes nothing. Abort::Party convicts, Abort::Nobody leaves suspects or names nobody, and both end the batch.
pub struct OpenCoordinator {
    d: Desk,
    batch: Option<OpenSession>,
    counts: (u64, u64),
}

fn suspects_of(batch: &Option<OpenSession>) -> Parties {
    match batch {
        Some(x) => x.suspects(),
        None => 0,
    }
}

impl OpenCoordinator {
    /// A coordinator on a list that holds each party once.
    pub fn new(g: &Group, order: &[Party]) -> Result<Self, Abort> {
        if g.row.form() != Form::Open {
            return Err(Abort::Refused);
        }
        Ok(Self { d: Desk::new(g, order)?, batch: None, counts: (0, 0) })
    }
    /// The list of the parties.
    pub fn order(&self) -> &[Party] {
        self.d.order()
    }
    /// The first T parties of the list, which sign the open batch or the next.
    pub fn signers(&self) -> Parties {
        self.d.signers()
    }
    /// Whether a batch is open.
    pub fn is_open(&self) -> bool {
        self.batch.is_some()
    }
    /// The suspects of the last end. A suspicion is no conviction.
    pub fn suspects(&self) -> Parties {
        self.d.suspects
    }
    /// The attempts that had a challenge in the last batch that ended, and those to which all signers responded.
    pub fn attempts(&self) -> (u64, u64) {
        self.counts
    }
    /// Whether bytes from the link of party j answer the request whose reply is due. The host drops other bytes, and
    /// waits on until its timer ends.
    pub fn answers(&self, g: &Group, j: Party, reply: &[u8]) -> bool {
        self.d.answers(g, j, reply)
    }
    /// Drops the handles that wait for a later batch, for parties whose channels have closed. Between offer and begin,
    /// a signer among them counts as silent, and begin takes the empty value for it, also if it has replied.
    pub fn forget(&mut self, parties: Parties) {
        self.d.forget(parties);
        if self.batch.is_none() {
            self.d.mute(parties);
        }
    }

    fn close(&mut self) {
        if let Some(x) = &self.batch {
            self.counts = x.attempts();
        }
        self.batch = None;
    }
    fn failed(&mut self, e: Abort) -> Abort {
        if self.d.fail(e, suspects_of(&self.batch)) {
            self.close();
        }
        e
    }

    /// The Offer requests, from a fresh name for each signer. A signer whose handle waits gets none. It comes once
    /// before each begin, and is refused while a batch is open.
    pub fn offer(&mut self, g: &Group, names: &[Key]) -> Result<Vec<Vec<u8>>, Abort> {
        if self.batch.is_some() {
            return Err(Abort::Refused);
        }
        self.d.offer(g, 0, names, &[])?;
        Ok(self.d.requests())
    }
    /// Opens a batch on the replies to Offer, with a fresh salt for each signer, and gives the Commit requests.
    pub fn begin(&mut self, g: &Group, replies: &[Vec<u8>], salts: &[Key]) -> Result<Vec<Vec<u8>>, Abort> {
        if self.batch.is_some() {
            return Err(Abort::Refused);
        }
        let handles = self.d.take(g, replies)?;
        match OpenSession::begin(g, self.d.signers(), &handles, salts) {
            Ok((x, requests)) => {
                self.d.keep(0, &vec![Vec::new(); handles.len()]);
                self.d.ask(Step::Commit, &requests);
                self.batch = Some(x);
                Ok(requests)
            }
            Err(Abort::Refused) => Err(Abort::Refused),
            Err(e) => {
                self.d.keep(0, &handles);
                self.d.fail(e, self.d.silent(&handles));
                Err(e)
            }
        }
    }
    /// Judges the replies to Commit, and keeps the next handles.
    pub fn committed(&mut self, g: &Group, replies: &[Vec<u8>]) -> Result<(), Abort> {
        let values = self.d.take(g, replies)?;
        match committed(&mut self.batch, g, &values) {
            Ok(next) => {
                self.d.keep(0, &next);
                self.d.rest();
                Ok(())
            }
            Err(e) => Err(self.failed(e)),
        }
    }
    /// The Reveal requests, for a context of at most 255 bytes. The 32 fresh bytes aud, drawn once all commitments and
    /// the message are in, select the audits.
    pub fn reveal(&mut self, g: &Group, ctx: &[u8], msg: &[u8], aud: &Key) -> Result<Vec<Vec<u8>>, Abort> {
        let requests = reveal(&mut self.batch, g, ctx, msg, aud)?;
        self.d.ask(Step::Reveal, &requests);
        Ok(requests)
    }
    /// Two signers: judges the reply to Reveal of the signer own beside the coordinator, and gives the request to the
    /// peer, which takes the place of its Reveal request. Revealed then takes the peer's reply, and signed that of own.
    pub fn request_pair(&mut self, g: &Group, own: Party, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        let e = self.d.early(g, own, reply)?;
        match request_pair(&mut self.batch, g, own, &e.request, &e.value) {
            Ok(request) => {
                self.d.pair(e, &request);
                Ok(request)
            }
            Err(e) => Err(self.failed(e)),
        }
    }
    /// Cuts the Sign value from the peer's value at place at, if there is such a place.
    fn split(&self, at: usize, values: &mut [Vec<u8>]) -> Result<Vec<u8>, Abort> {
        if at >= values.len() {
            return Ok(Vec::new());
        }
        let (value, rest) = OpenSession::split_reply(self.d.member(at), &values[at])?;
        values[at] = value;
        Ok(rest)
    }
    /// Judges the replies to Reveal, steers each live attempt, and gives the Sign requests.
    pub fn revealed(&mut self, g: &Group, replies: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let (mut values, at) = (self.d.take(g, replies)?, self.d.paired());
        let rest = match self.split(at, &mut values) {
            Ok(rest) => rest,
            Err(e) => return Err(self.failed(e)),
        };
        match revealed(&mut self.batch, g, &values) {
            Ok(requests) => {
                self.d.ask(Step::Sign, &requests);
                if at < values.len() {
                    self.d.hold(at, rest);
                }
                Ok(self.d.requests())
            }
            Err(e) => Err(self.failed(e)),
        }
    }
    /// Judges the replies to Sign, ends the batch, and gives the signature of the first attempt that combines. With
    /// none, the signers that abstained most are the suspects.
    pub fn signed(&mut self, g: &Group, replies: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        let values = self.d.take(g, replies)?;
        match signed(&mut self.batch, g, &values) {
            Ok(sig) => {
                self.d.end(0, if sig.is_some() { 0 } else { suspects_of(&self.batch) });
                self.close();
                Ok(sig)
            }
            Err(e) => Err(self.failed(e)),
        }
    }
}

type Batch = Option<OpenSession>;

fn committed(batch: &mut Batch, g: &Group, values: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
    match batch {
        Some(x) => x.committed(g, values),
        None => Err(Abort::Refused),
    }
}
fn reveal(batch: &mut Batch, g: &Group, ctx: &[u8], msg: &[u8], aud: &Key) -> Result<Vec<Vec<u8>>, Abort> {
    match batch {
        Some(x) => x.reveal(g, ctx, msg, aud),
        None => Err(Abort::Refused),
    }
}
fn request_pair(batch: &mut Batch, g: &Group, own: Party, q: &[u8], value: &[u8]) -> Result<Vec<u8>, Abort> {
    match batch {
        Some(x) => x.request_pair(g, own, q, value),
        None => Err(Abort::Refused),
    }
}
fn revealed(batch: &mut Batch, g: &Group, values: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
    match batch {
        Some(x) => x.revealed(g, values),
        None => Err(Abort::Refused),
    }
}
fn signed(batch: &mut Batch, g: &Group, values: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
    match batch {
        Some(x) => x.signed(g, values),
        None => Err(Abort::Refused),
    }
}
