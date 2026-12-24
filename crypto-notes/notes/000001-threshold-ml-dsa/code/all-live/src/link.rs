//! The face of the crate. It puts a head before each request and reply, so that a message of another key, session,
//! step or place is set aside and names nobody, and a seal after each parcel, so that it loads under one record alone.
//! The steps inside read no head. The two hashes of this file are random oracles too.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Party;
use crate::coordinator;
use crate::dealer;
use crate::group::Group;
use crate::hash;
use crate::params::Row;
use crate::party;
use crate::party::Committed;
use crate::party::Revealed;
use crate::wipe::same;
use mldsa::Xof;
use mldsa::wipe::StackWipe;
use zeroize::Zeroize;

/// Bytes of the head of a request, of the request of Commit and of the seal after a parcel.
pub const HEAD: usize = 32;

/// Bytes of the head of a reply. A late reply can name its sender only if two such heads meet.
pub const REPLY: usize = 64;

/// Bytes of stack that deal and load overwrite when they return.
const STACK: usize = 1 << 18;

const COMMIT: u8 = 0;
const REVEAL: u8 = 1;
const FLAG: u8 = 2;
const RESPOND: u8 = 3;

/// The head of party i's reply. The name is that of the group at Commit and of the session later. The last part is the
/// request of Commit, the list of Respond, or empty.
fn reply_head(name: &Digest, i: Party, step: u8, asked: &[u8]) -> [u8; REPLY] {
    Xof::labelled(b"all-live/reply").with(name).with(&i.to_le_bytes()).with(&[step]).with(asked).digest64()
}

/// The seal that ties a parcel to the whole record, under the lasting key of its party.
fn record_tag(lasting: &[u8], i: Party, gid: &Digest) -> Key {
    Xof::labelled(b"all-live/record-tag").with(lasting).with(&i.to_le_bytes()).with(gid).digest32()
}

/// The head of the request of a step from Reveal on: 32 bytes of the session's name, from a place that the step fixes.
fn asking(session: &Digest, step: u8) -> &[u8] {
    let at = 16 * (step - REVEAL) as usize;
    &session[at..at + HEAD]
}

fn joined(head: &[u8], body: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(head.len() + body.len());
    out.extend_from_slice(head);
    out.extend_from_slice(body);
    out
}

/// Whether a message begins with this whole head.
fn begins(message: &[u8], head: &[u8]) -> bool {
    message.len() >= head.len() && message[..head.len()] == head[..]
}

impl Group {
    /// The name gid of the group, a hash of its record. Approvals and states are filed under it.
    pub fn id(&self) -> &Digest {
        &self.gid
    }
}

/// Makes a key from 64 fresh bytes, for the parties with these encapsulation keys. It gives the record, which must
/// reach all parties unchanged, and a parcel for each party, which anyone may carry. The dealer then forgets the seed.
pub fn deal(row: &Row, keys: &[Vec<u8>], seed: &[u8; 64]) -> Result<(Vec<u8>, Vec<Vec<u8>>), Abort> {
    let _wipe = StackWipe::<STACK>;
    deal_body(row, keys, seed)
}

#[inline(never)]
pub(crate) fn deal_body(
    row: &Row,
    keys: &[Vec<u8>],
    seed: &[u8; 64],
) -> Result<(Vec<u8>, Vec<Vec<u8>>), Abort> {
    let (record, mut parcels) = dealer::deal(row, keys, seed)?;
    let (named, gid) = (hash::dealing(seed, &row.name(), keys), hash::group(&record));
    for j in 0..parcels.len() {
        let i = j as Party + 1;
        let tag = record_tag(&hash::deal(&named.0, 2, i, i, 32).0, i, &gid);
        parcels[j].extend_from_slice(&ct::open(tag));
    }
    Ok((record, parcels))
}

/// A party that holds a piece of a key. Each step uses its state up, whatever the result.
pub struct Signer {
    inner: party::Signer,
}

/// The state after the accept bits.
pub struct Flagged {
    inner: party::Flagged,
    session: Digest,
}

impl Revealed {
    /// The head of the Flag request of this session.
    pub fn head(&self) -> &[u8] {
        asking(&self.session, FLAG)
    }
}

impl Flagged {
    /// The head of the Respond request of this session.
    pub fn head(&self) -> &[u8] {
        asking(&self.session, RESPOND)
    }
}

impl Signer {
    /// Party i, from its seed, the record that it trusts and its parcel. It tests the parcel, the piece and the seal on
    /// the record. A seed serves one group.
    pub fn load(seed: &[u8; 64], i: Party, record: &[u8], parcel: &[u8]) -> Result<Signer, Abort> {
        let _wipe = StackWipe::<STACK>;
        Signer::load_body(seed, i, record, parcel)
    }
    #[inline(never)]
    pub(crate) fn load_body(
        seed: &[u8; 64],
        i: Party,
        record: &[u8],
        parcel: &[u8],
    ) -> Result<Signer, Abort> {
        let end = parcel.len().saturating_sub(HEAD);
        let inner = party::Signer::load(seed, i, record, &parcel[..end])?;
        // V8
        if !same(&record_tag(inner.key(i), i, &inner.group().gid), &parcel[end..]) {
            return Err(Abort::Coordinator);
        }
        Ok(Signer { inner })
    }
    /// The group of the key.
    pub fn group(&self) -> &Group {
        self.inner.group()
    }
    /// The number of this party.
    pub fn party(&self) -> Party {
        self.inner.i
    }

    /// Commit, ahead of the message, from 48 fresh bytes that serve once. The request holds 32 bytes that the
    /// coordinator drew for this call.
    pub fn commit(&self, request: &[u8], fresh: &[u8; 48]) -> Result<(Committed, Vec<u8>), Abort> {
        if request.len() != HEAD {
            return Err(Abort::Malformed);
        }
        let (c, mut value) = self.inner.commit(fresh)?;
        let out = joined(&reply_head(&self.group().gid, self.inner.i, COMMIT, request), &value);
        value.zeroize();
        Ok((c, out))
    }

    /// Reveal. The caller names the context and the message that it approves. The seed leaves only if the request
    /// names the session that follows from this key, this message and the listed values.
    pub fn reveal(
        &self,
        c: Committed,
        request: &[u8],
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<(Revealed, Vec<u8>), Abort> {
        if request.len() < HEAD {
            return Err(Abort::Malformed);
        }
        let (r, mut seed) = self.inner.reveal(c, &request[HEAD..], ctx, msg)?;
        // V9
        let out = if begins(request, asking(&r.session, REVEAL)) {
            Ok(joined(&reply_head(&r.session, self.inner.i, REVEAL, &[]), &seed))
        } else {
            Err(Abort::Refused)
        };
        seed.zeroize();
        Ok((r, out?))
    }

    /// Flag. The request lists the seeds of all parties, and the reply holds one accept bit for each attempt.
    pub fn flag(&self, r: Revealed, request: &[u8]) -> Result<(Flagged, Vec<u8>), Abort> {
        let session = r.session;
        // V9
        if !begins(request, asking(&session, FLAG)) {
            return Err(Abort::Refused);
        }
        let (inner, mut bits) = self.inner.flag(r, &request[HEAD..])?;
        let out = joined(&reply_head(&session, self.inner.i, FLAG, &[]), &bits);
        bits.zeroize();
        Ok((Flagged { inner, session }, out))
    }

    /// Respond. The request lists one or two attempts, and the party answers only if it accepted each.
    pub fn respond(&self, f: Flagged, request: &[u8]) -> Result<Vec<u8>, Abort> {
        // V9
        if !begins(request, asking(&f.session, RESPOND)) {
            return Err(Abort::Refused);
        }
        let list = &request[HEAD..];
        let mut z = self.inner.respond(f.inner, list)?;
        let out = joined(&reply_head(&f.session, self.inner.i, RESPOND, list), &z);
        z.zeroize();
        Ok(out)
    }
}

/// A session, from the parties' commitments to a signature. A step that meets a reply under another head gives
/// Abort::Nobody and changes nothing.
pub struct Session {
    inner: coordinator::Session,
    session: Digest,
    step: u8,
    list: Vec<u8>,
}

/// The replies without their heads, if each has the head of its place.
fn bodies(name: &Digest, step: u8, asked: &[u8], values: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
    let mut out = Vec::with_capacity(values.len());
    for j in 0..values.len() {
        if !begins(&values[j], &reply_head(name, j as Party + 1, step, asked)) {
            return Err(Abort::Nobody);
        }
        out.push(values[j][REPLY..].to_vec());
    }
    Ok(out)
}

impl Session {
    /// Whether a value from party j's link answers this request of Commit. Anyone can compute a head.
    pub fn commits(g: &Group, request: &[u8; HEAD], j: Party, value: &[u8]) -> bool {
        begins(value, &reply_head(&g.gid, j, COMMIT, request))
    }

    /// A session on the replies of all parties, in order, to a request of Commit that was drawn afresh.
    pub fn committed(g: &Group, request: &[u8; HEAD], values: &[Vec<u8>]) -> Result<Session, Abort> {
        if values.len() != g.row.parties() {
            return Err(Abort::Refused);
        }
        let inner = coordinator::Session::committed(g, &bodies(&g.gid, COMMIT, request, values)?)?;
        Ok(Session { inner, session: [0; 64], step: COMMIT, list: Vec::new() })
    }

    /// The attempts that all parties accepted, once the accept bits are in.
    pub fn passed(&self) -> u64 {
        self.inner.passed()
    }

    /// Whether a value from party j's link answers the last request, or counts as silence. Anyone can compute a head.
    pub fn answers(&self, j: Party, value: &[u8]) -> bool {
        begins(value, &reply_head(&self.session, j, self.step, &self.list))
    }

    /// The replies to the request of a step, without their heads.
    fn replies(&self, g: &Group, step: u8, values: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        self.inner.ready(g, step + 1, values.len())?;
        bodies(&self.session, step, &self.list, values)
    }

    /// The Reveal request, for a context of at most 255 bytes. Each party learns the message from its application.
    pub fn reveal(&mut self, g: &Group, ctx: &[u8], msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let body = self.inner.reveal(g, ctx, msg)?;
        let s = &self.inner;
        (self.session, self.step) = (hash::session(&g.gid, &s.mu, &s.digests, &s.sum), REVEAL);
        Ok(joined(asking(&self.session, REVEAL), &body))
    }

    /// Takes the seeds, tests each on its digest, and gives the Flag request.
    pub fn revealed(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let seeds = self.inner.revealed(g, &self.replies(g, REVEAL, values)?)?;
        self.step = FLAG;
        Ok(joined(asking(&self.session, FLAG), &seeds))
    }

    /// Takes the accept bits, and gives the Respond request for the first two attempts that have a challenge and
    /// that all parties accept, or None if there is none.
    pub fn flagged(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        let list = self.inner.flagged(g, &self.replies(g, FLAG, values)?)?;
        self.step = RESPOND;
        match list {
            Some(list) => {
                self.list = list;
                Ok(Some(joined(asking(&self.session, RESPOND), &self.list)))
            }
            None => Ok(None),
        }
    }

    /// Takes the responses, and gives the signature of the first attempt whose sum fits the format, if one does.
    pub fn responded(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        self.inner.responded(g, &self.replies(g, RESPOND, values)?)
    }
}
