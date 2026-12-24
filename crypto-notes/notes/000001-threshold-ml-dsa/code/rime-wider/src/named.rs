//! The calls that a host makes. Each message of a session but the first begins with a head that names its
//! step, sender and session. A party gives its state back on a request under another head, and the
//! coordinator reads a reply under another head as silence, so that a late or misfiled message names nobody.
use crate::Abort;
use crate::Digest;
use crate::Parties;
use crate::Party;
use crate::coordinator;
use crate::group::Group;
use crate::keygen::KeyGen;
use crate::keygen::Next;
use crate::party;
use crate::party::Signer;
use crate::sets;
use crate::wipe::Wiped;

/// Bound sessions, an option for the life of a key.
pub mod bound;

/// The coordinator's name for a session.
pub type Name = [u8; 16];
/// Bytes of a head up to the request of Reveal: the step, the sender (0 for the coordinator) and the name.
pub const HEAD: usize = 19;
/// Bytes of each later head, which holds the whole identifier of the session in place of the name.
pub const LONG_HEAD: usize = 67;

const COMMIT: u8 = 1;
const REVEAL: u8 = 2;
const FLAG: u8 = 3;
const RESPOND: u8 = 4;

/// What a call gives that takes a state.
pub enum Heard<S, T> {
    /// The step ran and used the state up.
    Done(T),
    /// The message is not one that the state takes. The state comes back unchanged, with the reason.
    Back(S, Abort),
}

fn head(step: u8, from: Party, name: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    out.push(step);
    out.extend_from_slice(&from.to_le_bytes());
    out.extend_from_slice(name);
    out
}

fn headed(step: u8, from: Party, name: &[u8], body: &[u8]) -> Vec<u8> {
    let mut out = head(step, from, name);
    out.extend_from_slice(body);
    out
}

/// The same for a body of the party's own, whose copy it wipes, since the message may never leave.
fn sent(step: u8, from: Party, name: &[u8], body: Vec<u8>) -> Vec<u8> {
    headed(step, from, name, &Wiped::new(body).0)
}

fn begins(message: &[u8], head: &[u8]) -> bool {
    message.len() >= head.len() && message[..head.len()] == head[..]
}

/// Whether a request of Reveal for this many signers names a set that holds the party, with the digest at its place.
fn lists(request: &[u8], count: usize, party: Party, digest: &Digest) -> bool {
    if request.len() < HEAD + 8 + 64 * count {
        return false;
    }
    let mut word = [0u8; 8];
    word.copy_from_slice(&request[HEAD..HEAD + 8]);
    let s = u64::from_le_bytes(word);
    let place = sets::place(s, party);
    if !sets::has(s, party) || place >= count {
        return false;
    }
    let at = HEAD + 8 + 64 * place;
    request[at..at + 64] == digest[..]
}

/// The state after Commit.
pub struct Committed {
    inner: party::Committed,
    name: Name,
}

/// The state after Reveal.
pub struct Revealed {
    inner: party::Revealed,
}

/// The state after the accept bits.
pub struct Flagged {
    inner: party::Flagged,
    session: Digest,
    set: Parties,
}

impl Committed {
    /// The head of the request that this state waits for.
    pub fn awaits(&self) -> Vec<u8> {
        head(REVEAL, 0, &self.name)
    }
}

impl Revealed {
    /// The head of the request that this state waits for.
    pub fn awaits(&self) -> Vec<u8> {
        head(FLAG, 0, self.inner.session())
    }
}

impl Flagged {
    /// The head of the request that this state waits for.
    pub fn awaits(&self) -> Vec<u8> {
        head(RESPOND, 0, &self.session)
    }
}

impl Signer {
    /// Whether the state is this party's and the request has the head that it waits for.
    fn takes(&self, owner: &party::Owner, request: &[u8], head: &[u8]) -> bool {
        self.owns(owner).is_ok() && begins(request, head)
    }

    /// Commit, ahead of the message, on 48 fresh bytes that serve once. The request holds 16 bytes of the group's
    /// identifier and the coordinator's name for the session.
    pub fn on_commit(&self, request: &[u8], fresh: &[u8; 48]) -> Result<(Committed, Vec<u8>), Abort> {
        if request.len() != 32 {
            return Err(Abort::Malformed);
        }
        if request[..16] != self.group().id()[..16] {
            return Err(Abort::Refused);
        }
        let mut name = [0; 16];
        name.copy_from_slice(&request[16..]);
        let (inner, body) = self.commit(fresh)?;
        Ok((Committed { inner, name }, sent(COMMIT, self.party(), &name, body)))
    }

    /// Reveal. The caller names the context and the message that it approves. After the head, the request holds the
    /// signer set in 8 bytes.
    pub fn on_reveal(
        &self,
        c: Committed,
        request: &[u8],
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<Heard<Committed, (Revealed, Vec<u8>)>, Abort> {
        if !self.takes(c.inner.owner(), request, &c.awaits()) {
            return Ok(Heard::Back(c, Abort::Refused));
        }
        // A repeated Commit leaves two states under one name, and the request lists one of them at the own place.
        if !lists(request, self.group().row().signers(), self.party(), c.inner.digest()) {
            return Ok(Heard::Back(c, Abort::Refused));
        }
        let (inner, body) = self.reveal(c.inner, &request[HEAD..], ctx, msg)?;
        let out = sent(REVEAL, self.party(), inner.session(), body);
        Ok(Heard::Done((Revealed { inner }, out)))
    }

    /// Flag.
    pub fn on_flag(&self, r: Revealed, request: &[u8]) -> Result<Heard<Revealed, (Flagged, Vec<u8>)>, Abort> {
        if !self.takes(r.inner.owner(), request, &r.awaits()) {
            return Ok(Heard::Back(r, Abort::Refused));
        }
        let (session, set) = (*r.inner.session(), r.inner.set());
        let (inner, body) = self.flag(r.inner, &request[LONG_HEAD..])?;
        Ok(Heard::Done((Flagged { inner, session, set }, sent(FLAG, self.party(), &session, body))))
    }

    /// Respond.
    pub fn on_respond(&self, f: Flagged, request: &[u8]) -> Result<Heard<Flagged, Vec<u8>>, Abort> {
        if !self.takes(f.inner.owner(), request, &f.awaits()) {
            return Ok(Heard::Back(f, Abort::Refused));
        }
        if !self.serves(f.set) {
            return Err(Abort::Refused);
        }
        let body = self.respond(f.inner, &request[LONG_HEAD..])?;
        Ok(Heard::Done(sent(RESPOND, self.party(), &f.session, body)))
    }
}

impl KeyGen {
    /// Takes the coordinator's reply to the last entry, and gives the next entry or the finished party. A reply whose
    /// lengths, own entry or signatures fail leaves the run as it was, since these tests change no secret.
    pub fn on_reply(self, request: &[u8]) -> Result<Heard<Box<KeyGen>, Next>, Abort> {
        match self.fits(request) {
            Err(why) => Ok(Heard::Back(Box::new(self), why)),
            Ok(()) => Ok(Heard::Done(self.reply(request)?)),
        }
    }
}

/// Whether each signer's value begins with its head for the step.
fn all_begin(step: u8, signers: &[Party], name: &[u8], values: &[Vec<u8>]) -> bool {
    let mut all = true;
    for m in 0..values.len() {
        all &= begins(&values[m], &head(step, signers[m], name));
    }
    all
}

/// The first signer whose value ends with its head of len bytes, or 0.
fn bare(signers: &[Party], values: &[Vec<u8>], len: usize) -> Party {
    let mut first = 0;
    for m in 0..values.len() {
        if first == 0 && values[m].len() == len {
            first = signers[m];
        }
    }
    first
}

/// The values without their heads, one for each signer. A value under another head counts as silence.
fn bodies(step: u8, signers: &[Party], name: &[u8], values: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
    if !all_begin(step, signers, name, values) {
        return Err(Abort::Nobody);
    }
    let len = 3 + name.len();
    let first = bare(signers, values, len);
    if first != 0 {
        return Err(Abort::Party(first));
    }
    let mut out = Vec::with_capacity(values.len());
    for m in 0..values.len() {
        out.push(values[m][len..].to_vec());
    }
    Ok(out)
}

/// The coordinator of a session, from the signers' commitments to a signature. A refusal changes nothing.
pub struct Session {
    inner: coordinator::Session,
    name: Name,
    session: Digest,
}

impl Session {
    /// The Commit request, under a name that the coordinator gives to this session alone.
    pub fn ask(g: &Group, name: &Name) -> Vec<u8> {
        let mut out = g.id()[..16].to_vec();
        out.extend_from_slice(name);
        out
    }

    /// A session on the replies to Commit of the members of the signer set s, in their order.
    pub fn committed(g: &Group, s: Parties, name: &Name, values: &[Vec<u8>]) -> Result<Session, Abort> {
        let signers = sets::members(s);
        if !coordinator::fills(g, s, values.len()) {
            return Err(Abort::Refused);
        }
        let inner = coordinator::Session::committed(g, s, &bodies(COMMIT, &signers, name, values)?)?;
        Ok(Session { inner, name: *name, session: [0; 64] })
    }

    /// The attempts that all signers accepted, once the accept bits are in.
    pub fn passed(&self) -> u64 {
        self.inner.passed()
    }

    /// The attempts whose summed responses were tried against the format, once the responses are in.
    pub fn tried(&self) -> u64 {
        self.inner.tried()
    }

    /// The members of the signer set.
    pub fn signers(&self) -> &[Party] {
        self.inner.signers()
    }

    /// The Reveal request, for a context of at most 255 bytes. Each signer learns the message from its application.
    pub fn reveal(&mut self, g: &Group, ctx: &[u8], msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let body = self.inner.reveal(g, ctx, msg)?;
        self.session = self.inner.session();
        Ok(headed(REVEAL, 0, &self.name, &body))
    }

    /// Takes the seeds, tests each on its digest, and gives the Flag request.
    pub fn revealed(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        self.inner.expects(g, REVEAL, values.len())?;
        let seeds = bodies(REVEAL, self.inner.signers(), &self.session, values)?;
        let body = self.inner.revealed(g, &seeds)?;
        Ok(headed(FLAG, 0, &self.session, &body))
    }

    /// Takes the accept bits, and gives the Respond request, or None if no attempt with a challenge has all bits.
    pub fn flagged(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        self.inner.expects(g, FLAG, values.len())?;
        let bits = bodies(FLAG, self.inner.signers(), &self.session, values)?;
        match self.inner.flagged(g, &bits)? {
            Some(body) => Ok(Some(headed(RESPOND, 0, &self.session, &body))),
            None => Ok(None),
        }
    }

    /// Takes the responses, and gives the signature of the first attempt whose sum fits the format, if one does.
    pub fn responded(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        self.inner.expects(g, RESPOND, values.len())?;
        let responses = bodies(RESPOND, self.inner.signers(), &self.session, values)?;
        self.inner.responded(g, &responses)
    }
}
