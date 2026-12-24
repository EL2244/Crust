//! The face of the clear form, as open_link.rs is that of the open form. The coordinator also holds the dispute in
//! which a batch may end. The steps inside (clear.rs, clear_judge.rs, dispute.rs) read no frame.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::clear;
use crate::clear::ClearCommitted;
use crate::clear::ClearOffer;
use crate::clear::ClearRecord;
use crate::clear::ClearRevealed;
use crate::clear_judge;
use crate::clear_judge::ClearSession;
use crate::dispute;
use crate::dispute::Accusal;
use crate::dispute::ClearAttested;
use crate::dispute::Dispute;
use crate::dispute::Verdict;
use crate::group::Group;
use crate::halves::ClearGroup;
use crate::host::Step;
use crate::host::head;
use crate::link::Desk;
use crate::link::framed;
use crate::sets;

/// A party that holds a share of a key of the clear form. Each step uses up its state, whatever the result.
pub struct ClearSigner {
    x: clear::ClearSigner,
}
/// A Reveal request with the state that it names, for the application to approve. Dropping it uses the state up.
pub struct ClearRequest {
    q: clear::ClearRequest,
    head: Digest,
}
impl ClearRequest {
    /// The signer set, which Commit fixed.
    pub fn signers(&self) -> Parties {
        self.q.signers()
    }
    /// The context string.
    pub fn ctx(&self) -> &[u8] {
        self.q.ctx()
    }
    /// The message.
    pub fn msg(&self) -> &[u8] {
        self.q.msg()
    }
}
/// The request to the remote one of two signers, with the values of the other signer that end it.
pub struct ClearPair {
    r: ClearRequest,
    other: Vec<u8>,
}
impl ClearPair {
    /// The Reveal request, for the application to approve.
    pub fn request(&self) -> &ClearRequest {
        &self.r
    }
}

type Answer = (ClearRecord, Result<Vec<u8>, Abort>);

impl ClearSigner {
    /// The party of a seed, from the trusted description and the recovery data of a key of the clear form.
    pub fn recover(seed: &Key, description: &[u8], data: &[u8]) -> Result<Self, Abort> {
        Ok(Self { x: clear::ClearSigner::recover(seed, description, data)? })
    }
    #[cfg(test)]
    pub(crate) fn around(x: clear::ClearSigner) -> Self {
        Self { x }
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
        head(self.group().gid(), self.party(), step, request)
    }
    fn answer(&self, step: Step, request: &[u8], (record, value): Answer) -> Answer {
        (record, value.map(|value| framed(&self.head(step, request), value)))
    }

    /// A first handle, from 48 fresh bytes. The request is a name of 32 bytes, then the mode, 0 or 1, in one byte.
    pub fn offer(&self, request: &[u8], fresh: &[u8; 48]) -> Result<(ClearOffer, Vec<u8>), Abort> {
        if request.len() != 33 {
            return Err(Abort::Malformed);
        }
        let (o, hd) = self.x.offer(&request[32..], fresh)?;
        Ok((o, framed(&self.head(Step::Offer, request), hd)))
    }
    /// Commit, ahead of the message. It gives the state, the next handle, from 48 fresh bytes, and the reply.
    pub fn commit(
        &self,
        o: ClearOffer,
        request: &[u8],
        fresh: &[u8; 48],
    ) -> Result<(ClearCommitted, ClearOffer, Vec<u8>), Abort> {
        let (c, next, value) = self.x.commit(o, request, fresh)?;
        Ok((c, next, framed(&self.head(Step::Commit, request), value)))
    }
    /// Reads a Reveal request for a state, and runs the tests that come before the approval (V12, V13).
    pub fn read_reveal(&self, c: ClearCommitted, request: &[u8]) -> Result<ClearRequest, Abort> {
        let q = self.x.read_reveal(c, request)?;
        Ok(ClearRequest { q, head: self.head(Step::Reveal, request) })
    }
    /// Reveal, on the key, signers, context and message that the application approved (V14).
    pub fn reveal(
        &self,
        r: ClearRequest,
        gid: &Digest,
        signers: Parties,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<(ClearRevealed, Vec<u8>), Abort> {
        let (next, value) = self.x.reveal(r.q, gid, signers, ctx, msg)?;
        Ok((next, framed(&r.head, value)))
    }
    /// Sign. The reply holds a complaint or the outcomes. The record comes back whatever the result.
    pub fn sign(&self, r: ClearRevealed, request: &[u8]) -> (ClearRecord, Result<Vec<u8>, Abort>) {
        self.answer(Step::Sign, request, self.x.sign(r, request))
    }
    /// Respond, in mode 1 and at most twice. The record comes back whatever the result.
    pub fn respond(&self, record: ClearRecord, request: &[u8]) -> (ClearRecord, Result<Vec<u8>, Abort>) {
        self.answer(Step::Respond, request, self.x.respond(record, request))
    }
    /// Two signers: reads the request to the remote signer.
    pub fn read_pair(&self, c: ClearCommitted, request: &[u8]) -> Result<ClearPair, Abort> {
        let (q, other) = self.x.read_pair(c, request)?;
        Ok(ClearPair { r: ClearRequest { q, head: self.head(Step::Pair, request) }, other })
    }
    /// Two signers: Reveal and Sign at once, on the approved values. After Reveal the record comes back as from sign.
    pub fn reveal_and_sign(
        &self,
        p: ClearPair,
        gid: &Digest,
        signers: Parties,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<(ClearRecord, Result<Vec<u8>, Abort>), Abort> {
        let (record, value) = self.x.reveal_and_sign(p.r.q, gid, signers, ctx, msg, &p.other)?;
        Ok((record, value.map(|value| framed(&p.r.head, value))))
    }
    /// Attest: the party's claim on a cell of a pair key, signed with 32 fresh bytes (V25).
    pub fn attest(
        &self,
        r: ClearRecord,
        request: &[u8],
        fresh: &Key,
    ) -> Result<(ClearAttested, Vec<u8>), Abort> {
        let (kept, value) = self.x.attest(r, request, fresh)?;
        Ok((kept, framed(&self.head(Step::Attest, request), value)))
    }
    /// Accuse (V26). The reply holds the pair key, which unmasks the responses of this pair in sessions with no third
    /// honest signer. The caller reports it to its operator.
    pub fn accuse(&self, k: ClearAttested, request: &[u8]) -> Result<Vec<u8>, Abort> {
        let value = self.x.accuse(k, request)?;
        Ok(framed(&self.head(Step::Accuse, request), value))
    }
}

/// What a call gives when it convicts nobody.
pub enum Judged<T> {
    /// All tests passed.
    Passed(T),
    /// Two signers disagree on a value of their pair key. These are the Attest requests.
    Disputed(Vec<Vec<u8>>),
}
/// What the replies to Attest give.
pub enum Attested {
    /// The dispute has ended, and so has the batch.
    Verdict(Verdict),
    /// The claims differ. These are the Accuse requests.
    Accuse(Vec<Vec<u8>>),
}

/// The coordinator of one key, under the rules of OpenCoordinator. A batch in dispute stays open until its verdict.
pub struct ClearCoordinator {
    d: Desk,
    /// The mode of the handles that the batch spends, and that of the next handles.
    modes: (u8, u8),
    batch: Option<ClearSession>,
    dispute: Option<Box<Dispute>>,
    accusal: Option<Box<Accusal>>,
    counts: (u64, u64),
}

impl ClearCoordinator {
    /// A coordinator on a list that holds each party once.
    pub fn new(c: &ClearGroup, order: &[Party]) -> Result<Self, Abort> {
        let d = Desk::new(&c.g, order)?;
        Ok(Self { d, modes: (0, 0), batch: None, dispute: None, accusal: None, counts: (0, 0) })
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
    /// The attempts that had a challenge in the last batch that ended, and those to which all signers respond.
    pub fn attempts(&self) -> (u64, u64) {
        self.counts
    }
    /// Whether bytes from the link of party j answer the request whose reply is due. The host drops other bytes, and
    /// waits on until its timer ends.
    pub fn answers(&self, c: &ClearGroup, j: Party, reply: &[u8]) -> bool {
        self.d.answers(&c.g, j, reply)
    }
    /// Drops the handles that wait for a later batch, for parties whose channels have closed. Between offer and begin,
    /// a signer among them counts as silent, and begin takes the empty value for it, also if it has replied.
    pub fn forget(&mut self, parties: Parties) {
        self.d.forget(parties);
        if self.batch.is_none() {
            self.d.mute(parties);
        }
    }

    fn open(&mut self) -> Result<&mut ClearSession, Abort> {
        self.batch.as_mut().ok_or(Abort::Refused)
    }
    fn suspected(&self) -> Parties {
        self.batch.as_ref().map_or(0, ClearSession::suspects)
    }
    fn close(&mut self) {
        self.counts = self.batch.take().map_or(self.counts, |x| x.attempts());
    }
    fn failed(&mut self, e: Abort) -> Abort {
        if self.d.fail(e, self.suspected()) {
            self.close();
        }
        e
    }
    /// The end of a batch in which all messages passed.
    fn finish(&mut self, signed: bool) {
        self.d.end(0, if signed { 0 } else { self.suspected() });
        self.close();
    }

    /// The Offer requests for handles in a mode, from a fresh name for each signer. A signer whose handle waits gets
    /// none. It comes once before each begin, and is refused while a batch is open.
    pub fn offer(&mut self, c: &ClearGroup, mode: u8, names: &[Key]) -> Result<Vec<Vec<u8>>, Abort> {
        if self.batch.is_some() || mode > 1 {
            return Err(Abort::Refused);
        }
        self.d.offer(&c.g, mode, names, &[mode])?;
        self.modes.0 = mode;
        Ok(self.d.requests())
    }
    /// Opens a batch on the replies to Offer, with a fresh salt for each signer, and gives the Commit requests, which
    /// ask for next handles in next_mode.
    pub fn begin(
        &mut self,
        c: &ClearGroup,
        replies: &[Vec<u8>],
        salts: &[Key],
        next_mode: u8,
    ) -> Result<Vec<Vec<u8>>, Abort> {
        if self.batch.is_some() {
            return Err(Abort::Refused);
        }
        let (handles, mode) = (self.d.take(&c.g, replies)?, self.modes.0);
        match ClearSession::begin(c, mode, self.d.signers(), &handles, salts, next_mode) {
            Ok((x, requests)) => {
                self.d.keep(mode, &vec![Vec::new(); handles.len()]);
                self.d.ask(Step::Commit, &requests);
                (self.batch, self.modes.1) = (Some(x), next_mode);
                Ok(requests)
            }
            Err(Abort::Refused) => Err(Abort::Refused),
            Err(e) => {
                self.d.keep(mode, &handles);
                self.d.fail(e, self.d.silent(&handles));
                Err(e)
            }
        }
    }
    /// Judges the replies to Commit, and keeps the next handles.
    pub fn committed(&mut self, c: &ClearGroup, replies: &[Vec<u8>]) -> Result<(), Abort> {
        let values = self.d.take(&c.g, replies)?;
        let next = self.open()?.committed(c, &values).map_err(|e| self.failed(e))?;
        self.d.keep(self.modes.1, &next);
        self.d.rest();
        Ok(())
    }
    /// The Reveal requests, for a context of at most 255 bytes. The 32 fresh bytes aud, drawn once all commitments and
    /// the message are in, select the audits.
    pub fn reveal(
        &mut self,
        c: &ClearGroup,
        ctx: &[u8],
        msg: &[u8],
        aud: &Key,
    ) -> Result<Vec<Vec<u8>>, Abort> {
        let requests = self.open()?.reveal(c, ctx, msg, aud)?;
        self.d.ask(Step::Reveal, &requests);
        Ok(requests)
    }
    /// Two signers: judges the reply to Reveal of the signer own beside the coordinator, and gives the request to the
    /// remote signer, which takes the place of its Reveal request. Revealed then takes the remote reply, and signed
    /// that of own.
    pub fn request_pair(&mut self, c: &ClearGroup, own: Party, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        let e = self.d.early(&c.g, own, reply)?;
        let request = self.open()?.pair_request(c, own, &e.request, &e.value).map_err(|e| self.failed(e))?;
        self.d.pair(e, &request);
        Ok(request)
    }
    /// A request for each of the two parties of a dispute, and none for the other signers.
    fn ask_pair(&mut self, step: Step, pair: [Party; 2], requests: [Vec<u8>; 2]) -> Vec<Vec<u8>> {
        let s = self.d.signers();
        let mut out = vec![Vec::new(); usize::from(sets::size(s))];
        for (j, request) in pair.into_iter().zip(requests) {
            out[sets::place(s, j)] = request;
        }
        self.d.ask(step, &out);
        out
    }
    fn disputed<T>(&mut self, d: Box<Dispute>) -> Judged<T> {
        let requests = self.ask_pair(Step::Attest, d.pair(), d.requests());
        self.dispute = Some(d);
        Judged::Disputed(requests)
    }
    /// Judges the replies to Reveal, compares the pair seeds, steers each live attempt and gives the Sign requests.
    pub fn revealed(&mut self, c: &ClearGroup, replies: &[Vec<u8>]) -> Result<Judged<Vec<Vec<u8>>>, Abort> {
        let (mut values, at, mut rest) = (self.d.take(&c.g, replies)?, self.d.paired(), Vec::new());
        if at < values.len() {
            let split = ClearSession::split_reply(c, self.d.member(at), &values[at]);
            (values[at], rest) = split.map_err(|e| self.failed(e))?;
        }
        match self.open()?.revealed(c, &values).map_err(|e| self.failed(e))? {
            clear_judge::Judged::Passed(requests) => {
                self.d.ask(Step::Sign, &requests);
                if at < values.len() {
                    self.d.hold(at, rest);
                }
                Ok(Judged::Passed(self.d.requests()))
            }
            clear_judge::Judged::Disputed(d) => Ok(self.disputed(d)),
        }
    }
    /// Judges the replies to Sign. In mode 0 it ends the batch, and gives the signature of the first attempt that
    /// combines, if there is one. In mode 1 it gives none, and want follows.
    pub fn signed(&mut self, c: &ClearGroup, replies: &[Vec<u8>]) -> Result<Judged<Option<Vec<u8>>>, Abort> {
        let values = self.d.take(&c.g, replies)?;
        match self.open()?.signed(c, &values).map_err(|e| self.failed(e))? {
            clear_judge::Judged::Passed(sig) => {
                self.d.rest();
                if self.modes.0 == 0 {
                    self.finish(sig.is_some());
                }
                Ok(Judged::Passed(sig))
            }
            clear_judge::Judged::Disputed(d) => Ok(self.disputed(d)),
        }
    }
    /// The Respond requests of mode 1: first for four attempts to which all respond, and in a second call for all
    /// others. If no attempt is left, it gives None and ends the batch. Out of turn it gives None and changes nothing.
    pub fn want(&mut self) -> Option<Vec<Vec<u8>>> {
        let x = self.batch.as_mut().filter(|x| x.wants())?;
        let requests = x.want();
        match &requests {
            Some(requests) => self.d.ask(Step::Respond, requests),
            None => self.finish(false),
        }
        requests
    }
    /// Judges the replies to Respond, and gives the signature of the first wanted attempt that combines. The batch ends
    /// with a signature or after the second call.
    pub fn responded(&mut self, c: &ClearGroup, replies: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        let values = self.d.take(&c.g, replies)?;
        let sig = self.open()?.responded(c, &values).map_err(|e| self.failed(e))?;
        self.d.rest();
        if sig.is_some() || !self.open()?.wants() {
            self.finish(sig.is_some());
        }
        Ok(sig)
    }

    /// The values of the two parties of a dispute.
    fn said(&self, pair: [Party; 2], values: &[Vec<u8>]) -> [Option<Vec<u8>>; 2] {
        pair.map(|j| Some(values[sets::place(self.d.signers(), j)].clone()))
    }
    fn settle(&mut self, v: Verdict) -> Verdict {
        self.d.end(v.convicted, v.suspects);
        self.close();
        v
    }
    /// The two parties and the cell of the open dispute. ClearGroup::convicts takes these, with a reply to Attest and a
    /// reply to Accuse less their frames. The host reads them before accused, which ends the dispute.
    pub fn disputed_cell(&self) -> Option<([Party; 2], Vec<u8>)> {
        self.dispute.as_ref().map(|d| d.subject()).or_else(|| self.accusal.as_ref().map(|a| a.subject()))
    }
    /// Judges the replies to Attest.
    pub fn attested(&mut self, c: &ClearGroup, replies: &[Vec<u8>]) -> Result<Attested, Abort> {
        let values = self.d.take(&c.g, replies)?;
        let d = self.dispute.take().ok_or(Abort::Refused)?;
        let pair = d.pair();
        match d.attested(c, self.said(pair, &values)) {
            dispute::Attested::Verdict(v) => Ok(Attested::Verdict(self.settle(v))),
            dispute::Attested::Accuse(a) => {
                let requests = self.ask_pair(Step::Accuse, pair, a.requests());
                self.accusal = Some(a);
                Ok(Attested::Accuse(requests))
            }
        }
    }
    /// Judges the replies to Accuse.
    pub fn accused(&mut self, c: &ClearGroup, replies: &[Vec<u8>]) -> Result<Verdict, Abort> {
        let values = self.d.take(&c.g, replies)?;
        let a = self.accusal.take().ok_or(Abort::Refused)?;
        let keys = self.said(a.pair(), &values);
        Ok(self.settle(a.accused(c, keys)))
    }
}
