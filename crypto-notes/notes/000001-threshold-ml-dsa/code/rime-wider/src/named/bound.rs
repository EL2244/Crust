//! Bound sessions, an option for the life of a key. Copies and repeated bytes show nothing if key generation
//! and each list hold an honest party with no copy or repeat. Keys and the states up to Reveal have their own
//! types. Flagged, Relay and Row are the plain ones, and so is Respond, which tests the gid and the party.
use super::COMMIT;
use super::FLAG;
use super::Flagged;
use super::HEAD;
use super::Heard;
use super::LONG_HEAD;
use super::Name;
use super::RESPOND;
use super::REVEAL;
use super::bodies;
use super::head;
use super::headed;
use super::sent;
use crate::Abort;
use crate::Digest;
use crate::Parties;
use crate::Party;
use crate::coordinator;
use crate::dealer;
use crate::group;
use crate::labels;
use crate::labels::bound::HANDLE;
use crate::lists;
use crate::params::Estimates;
use crate::params::Row;
use crate::params::Test;
use crate::party;
use crate::sets;
use crate::wipe::xor;

pub use crate::keygen::bound::KeyGen;
pub use crate::keygen::bound::Next;
pub use crate::keygen::bound::check_record;
pub use crate::keygen::bound::describe;
pub use crate::keygen::bound::relay;

const OFFER: u8 = 0;
/// What the option adds to the first byte of a row's name.
const OPTION: u8 = 128;

/// The row under the option. A row with no test has no sessions.
pub(crate) fn marked(row: &Row) -> Result<Row, Abort> {
    if matches!(row.test, Test::None) {
        return Err(Abort::Refused);
    }
    let mut out = row.clone();
    out.form |= OPTION;
    Ok(out)
}

/// The row without it.
pub(crate) fn unmarked(row: &Row) -> Row {
    let mut out = row.clone();
    out.form &= !OPTION;
    out
}

/// The row under the option that a description or a record names in its first five bytes.
pub(crate) fn named(bytes: &[u8]) -> Result<Row, Abort> {
    if bytes.len() < 5 || bytes[0] < OPTION {
        return Err(Abort::Malformed);
    }
    match Row::named(&[bytes[0] - OPTION, bytes[1], bytes[2], bytes[3], bytes[4]]) {
        Some(row) => marked(&row),
        None => Err(Abort::Malformed),
    }
}

/// A group whose key takes bound sessions.
pub struct Group(pub(crate) group::Group);

impl Group {
    /// Reads a record of this option.
    pub fn read(record: &[u8]) -> Result<Group, Abort> {
        Ok(Group(group::Group::read_row(record, named(record)?)?))
    }

    /// The ML-DSA-65 public key.
    pub fn public_key(&self) -> &[u8] {
        self.0.public_key()
    }

    /// The identifier of the group, under which a host files approvals and states.
    pub fn id(&self) -> &Digest {
        self.0.id()
    }

    /// The parameters, without the mark of the option.
    pub fn row(&self) -> Row {
        unmarked(self.0.row())
    }
}

/// A key of this option from a dealer, as rime_wider::deal makes one.
pub fn deal(row: &Row, keys: &[Vec<u8>], seed: &[u8; 64]) -> Result<(Vec<u8>, Vec<Vec<u8>>), Abort> {
    dealer::deal(&marked(row)?, keys, seed)
}

/// A party whose key takes bound sessions.
pub struct Signer(pub(crate) party::Signer);

/// The state after Offer.
pub struct Offered {
    inner: party::bound::Offered,
    name: Name,
}

/// The state after Commit.
pub struct Committed {
    inner: party::bound::Listed,
    name: Name,
}

/// The state after Reveal.
pub struct Revealed {
    inner: party::Revealed,
}

impl Offered {
    /// The head of the request that this state waits for.
    pub fn awaits(&self) -> Vec<u8> {
        head(COMMIT, 0, &self.name)
    }
}

impl Committed {
    /// The head of the request that this state waits for.
    pub fn awaits(&self) -> Vec<u8> {
        head(REVEAL, 0, &self.name)
    }

    /// The signer set to which the state is bound, for an application that approves sets.
    pub fn set(&self) -> Parties {
        self.inner.set()
    }
}

impl Revealed {
    /// The head of the request that this state waits for.
    pub fn awaits(&self) -> Vec<u8> {
        head(FLAG, 0, self.inner.session())
    }
}

/// Whether a list of count values from place at on holds the value at the place of the party in s.
fn stands(request: &[u8], at: usize, count: usize, s: Parties, party: Party, value: &[u8]) -> bool {
    let (len, place) = (value.len(), sets::place(s, party));
    if request.len() < at + len * count || !sets::has(s, party) || place >= count {
        return false;
    }
    request[at + len * place..at + len * (place + 1)] == *value
}

/// The set that a request of Commit names after its head, or none.
fn set_of(request: &[u8]) -> Parties {
    let mut word = [0u8; 8];
    if request.len() >= HEAD + 8 {
        word.copy_from_slice(&request[HEAD..HEAD + 8]);
    }
    u64::from_le_bytes(word)
}

impl Signer {
    /// Load from a dealer's parcel, as rime_wider::Signer::load does.
    pub fn load(
        row: &Row,
        seed: &[u8; 64],
        i: Party,
        record: &[u8],
        enrolments: &[Vec<u8>],
        parcel: &[u8],
    ) -> Result<Signer, Abort> {
        ct::wiped!(crate::DEEP, {
            let g = dealer::trusted(marked(row)?, record, enrolments)?;
            Ok(Signer(party::Signer::load_group(g, seed, i, parcel)?))
        })
    }

    /// Load with the key check on the one signer set s alone, for measuring, as parts::load_checking does.
    pub fn load_checking(
        row: &Row,
        seed: &[u8; 64],
        i: Party,
        record: &[u8],
        enrolments: &[Vec<u8>],
        parcel: &[u8],
        s: Parties,
    ) -> Result<Signer, Abort> {
        ct::wiped!(crate::DEEP, {
            let g = dealer::trusted(marked(row)?, record, enrolments)?;
            if !lists::quorums(g.row.t, g.row.n, &[s], i) {
                return Err(Abort::Refused);
            }
            let seeds = party::opened(&g, seed, i, parcel)?;
            let seeds = &seeds.0[..seeds.0.len() - 64];
            let streams = g.row.family == 0 && matches!(g.row.estimates, Estimates::Every { .. });
            let mut p = if streams {
                party::Signer::for_set(g, i, seeds, s)?
            } else {
                party::Signer::unchecked(g, i, seeds)?
            };
            p.only = Some(vec![s]);
            if p.checked_in(&[s]) { Ok(Signer(p)) } else { Err(Abort::Check) }
        })
    }

    /// The identifier of the group.
    pub fn id(&self) -> &Digest {
        self.0.group().id()
    }

    /// This party's number.
    pub fn party(&self) -> Party {
        self.0.party()
    }

    /// Whether the party keeps the share of one signer set in place of its pieces.
    pub fn cached(&self) -> bool {
        self.0.cached()
    }

    /// Bytes that it keeps, as rime_wider::Signer::stored counts them, with a cached share and rest left out.
    pub fn stored(&self) -> usize {
        self.0.stored()
    }

    /// Offer, on 48 fresh bytes that serve once. The request holds 16 bytes of the group's identifier and the
    /// coordinator's name for the session.
    pub fn on_offer(&self, request: &[u8], fresh: &[u8; 48]) -> Result<(Offered, Vec<u8>), Abort> {
        if request.len() != 32 {
            return Err(Abort::Malformed);
        }
        if request[..16] != self.id()[..16] {
            return Err(Abort::Refused);
        }
        let mut name = [0; 16];
        name.copy_from_slice(&request[16..]);
        let inner = self.0.offer(&name, fresh);
        let out = headed(OFFER, self.party(), &name, inner.handle());
        Ok((Offered { inner, name }, out))
    }

    /// Commit, ahead of the message, on 48 more fresh bytes that serve once. After the head, the request holds the
    /// signer set in 8 bytes and the handles.
    pub fn on_commit(
        &self,
        o: Offered,
        request: &[u8],
        fresh: &[u8; 48],
    ) -> Result<Heard<Offered, (Committed, Vec<u8>)>, Abort> {
        let count = self.0.group().row().signers();
        if !self.0.takes(o.inner.owner(), request, &o.awaits())
            || !stands(request, HEAD + 8, count, set_of(request), self.party(), o.inner.handle())
        {
            return Ok(Heard::Back(o, Abort::Refused));
        }
        let (inner, body) = self.0.commit_listed(o.inner, &request[HEAD..], fresh)?;
        let out = sent(COMMIT, self.party(), &o.name, body);
        Ok(Heard::Done((Committed { inner, name: o.name }, out)))
    }

    /// Reveal. The caller names the context and the message that it approves.
    pub fn on_reveal(
        &self,
        c: Committed,
        request: &[u8],
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<Heard<Committed, (Revealed, Vec<u8>)>, Abort> {
        let count = self.0.group().row().signers();
        if !self.0.takes(c.inner.owner(), request, &c.awaits())
            || !stands(request, HEAD, count, c.set(), self.party(), c.inner.digest())
        {
            return Ok(Heard::Back(c, Abort::Refused));
        }
        let (inner, body) = self.0.reveal_listed(c.inner, &request[HEAD..], ctx, msg)?;
        let out = sent(REVEAL, self.party(), inner.session(), body);
        Ok(Heard::Done((Revealed { inner }, out)))
    }

    /// Flag.
    pub fn on_flag(&self, r: Revealed, request: &[u8]) -> Result<Heard<Revealed, (Flagged, Vec<u8>)>, Abort> {
        if !self.0.takes(r.inner.owner(), request, &r.awaits()) {
            return Ok(Heard::Back(r, Abort::Refused));
        }
        let (session, set) = (*r.inner.session(), r.inner.set());
        let (inner, body) = self.0.flag_gated(r.inner, &request[LONG_HEAD..])?;
        Ok(Heard::Done((Flagged { inner, session, set }, sent(FLAG, self.party(), &session, body))))
    }

    /// Respond, as in the plain form.
    pub fn on_respond(&self, f: Flagged, request: &[u8]) -> Result<Heard<Flagged, Vec<u8>>, Abort> {
        self.0.on_respond(f, request)
    }
}

/// Refuses values of another length than len, and names the first sender of one.
fn fit(signers: &[Party], values: &[Vec<u8>], len: usize) -> Result<(), Abort> {
    let mut first = 0;
    for m in 0..values.len() {
        if first == 0 && values[m].len() != len {
            first = signers[m];
        }
    }
    if first == 0 { Ok(()) } else { Err(Abort::Party(first)) }
}

/// The seed of the m-th signer without its covers, and the sum of the gates toward it.
fn uncover(session: &Digest, signers: &[Party], values: &[Vec<u8>], m: usize) -> (Vec<u8>, [u8; 32]) {
    let (mut seed, mut sum) = (values[m][..48].to_vec(), [0; 32]);
    for a in 0..signers.len() {
        if a != m {
            let at = 48 + 32 * if m < a { m } else { m - 1 };
            let gate = &values[a][at..at + 32];
            xor(&mut seed, &labels::bound::cover(session, signers[a], signers[m], gate).0[..]);
            xor(&mut sum, gate);
        }
    }
    (seed, sum)
}

/// The coordinator of a bound session, from the signers' handles to a signature. A refusal changes nothing.
pub struct Session {
    gid: Digest,
    set: Parties,
    signers: Vec<Party>,
    name: Name,
    handles: Vec<u8>,
    inner: Option<coordinator::Session>,
    session: Digest,
}

impl Session {
    /// The Offer request, under a name that the coordinator gives to this session alone.
    pub fn ask(g: &Group, name: &Name) -> Vec<u8> {
        super::Session::ask(&g.0, name)
    }

    /// A session on the replies to Offer of the members of the signer set s, in their order, and its Commit request.
    pub fn offered(
        g: &Group,
        s: Parties,
        name: &Name,
        values: &[Vec<u8>],
    ) -> Result<(Session, Vec<u8>), Abort> {
        if !coordinator::fills(&g.0, s, values.len()) {
            return Err(Abort::Refused);
        }
        let signers = sets::members(s);
        let list = bodies(OFFER, &signers, name, values)?;
        fit(&signers, &list, HANDLE)?;
        let mut body = s.to_le_bytes().to_vec();
        for m in 0..list.len() {
            body.extend_from_slice(&list[m]);
        }
        let (gid, handles) = (*g.id(), body[8..].to_vec());
        let out = Session { gid, set: s, signers, name: *name, handles, inner: None, session: [0; 64] };
        Ok((out, headed(COMMIT, 0, name, &body)))
    }

    /// Takes the replies to Commit.
    pub fn committed(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<(), Abort> {
        if self.inner.is_some() || g.id()[..] != self.gid[..] || values.len() != self.signers.len() {
            return Err(Abort::Refused);
        }
        let list = bodies(COMMIT, &self.signers, &self.name, values)?;
        self.inner = Some(coordinator::Session::committed(&g.0, self.set, &list)?);
        Ok(())
    }

    /// The attempts that all signers accepted, once the accept bits are in.
    pub fn passed(&self) -> u64 {
        match &self.inner {
            Some(inner) => inner.passed(),
            None => 0,
        }
    }

    /// The attempts whose summed responses were tried against the format, once the responses are in.
    pub fn tried(&self) -> u64 {
        match &self.inner {
            Some(inner) => inner.tried(),
            None => 0,
        }
    }

    /// The members of the signer set.
    pub fn signers(&self) -> &[Party] {
        &self.signers
    }

    /// The Reveal request, for a context of at most 255 bytes.
    pub fn reveal(&mut self, g: &Group, ctx: &[u8], msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let inner = match &mut self.inner {
            Some(inner) => inner,
            None => return Err(Abort::Refused),
        };
        let body = inner.reveal(&g.0, ctx, msg)?;
        let (mu, end) = (g.0.mu(ctx, msg)?, 8 + 64 * self.signers.len());
        self.session =
            labels::bound::session(&self.gid, &mu, self.set, &body[8..end], &body[end..], &self.handles);
        Ok(headed(REVEAL, 0, &self.name, &body[8..]))
    }

    /// Takes the covered seeds and the gates, tests each seed on its digest, and gives each signer its Flag request. A
    /// seed that fails names nobody, since a false gate has the same effect.
    pub fn revealed(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let inner = match &mut self.inner {
            Some(inner) => inner,
            None => return Err(Abort::Refused),
        };
        inner.expects(&g.0, REVEAL, values.len())?;
        let list = bodies(REVEAL, &self.signers, &self.session, values)?;
        fit(&self.signers, &list, 48 + 32 * (list.len() - 1))?;
        let (mut seeds, mut sums) = (Vec::new(), Vec::new());
        for m in 0..list.len() {
            let (seed, sum) = uncover(&self.session, &self.signers, &list, m);
            seeds.push(seed);
            sums.push(sum);
        }
        let all = match inner.revealed(&g.0, &seeds) {
            Ok(body) => headed(FLAG, 0, &self.session, &body),
            Err(_) => return Err(Abort::Nobody),
        };
        let mut out = Vec::with_capacity(sums.len());
        for m in 0..sums.len() {
            let mut request = all.clone();
            request.extend_from_slice(&sums[m]);
            out.push(request);
        }
        Ok(out)
    }

    /// Takes the accept bits, and gives the Respond request, or None if no attempt with a challenge has all bits.
    pub fn flagged(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        let inner = match &mut self.inner {
            Some(inner) => inner,
            None => return Err(Abort::Refused),
        };
        inner.expects(&g.0, FLAG, values.len())?;
        let body = inner.flagged(&g.0, &bodies(FLAG, &self.signers, &self.session, values)?)?;
        match body {
            Some(body) => Ok(Some(headed(RESPOND, 0, &self.session, &body))),
            None => Ok(None),
        }
    }

    /// Takes the responses, and gives the signature of the first attempt whose sum fits the format, if one does.
    pub fn responded(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        let inner = match &mut self.inner {
            Some(inner) => inner,
            None => return Err(Abort::Refused),
        };
        inner.expects(&g.0, RESPOND, values.len())?;
        inner.responded(&g.0, &bodies(RESPOND, &self.signers, &self.session, values)?)
    }
}
