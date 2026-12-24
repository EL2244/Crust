//! What the coordinators of the open and clear forms share: the list of parties, the waiting handles and the
//! last request to each signer, all public. Only signers call framed, and its value can be secret.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::group::Group;
use crate::host::Step;
use crate::host::head;
use crate::host::under;
use crate::pack::join;
use crate::sets;
use crate::wipe::Wiped;

/// A value behind the head of its reply. The bare copy is wiped.
pub(crate) fn framed(head: &Digest, value: Vec<u8>) -> Vec<u8> {
    let value = Wiped::new(value);
    join(head, &value.0)
}
/// The set that holds j alone, or nobody for a number outside 1..16.
pub(crate) fn alone(j: Party) -> Parties {
    if j >= 1 && j <= 16 { 1 << (j - 1) } else { 0 }
}

/// The last request to a signer and the head of its reply if this is due, or else the value that stands for it.
struct Asked {
    due: bool,
    step: Step,
    bytes: Vec<u8>,
    head: Digest,
}
impl Asked {
    fn new(gid: &Digest, l: Party, step: Step, request: &[u8]) -> Self {
        Self { due: !request.is_empty(), step, bytes: request.to_vec(), head: head(gid, l, step, request) }
    }
    fn held(step: Step, value: Vec<u8>) -> Self {
        Self { due: false, step, bytes: value, head: [0; 64] }
    }
    fn answers(&self, reply: &[u8]) -> bool {
        self.due && under(&self.head, reply)
    }
    /// Whether the reply answers the request or is empty.
    fn fits(&self, reply: &[u8]) -> bool {
        reply.is_empty() || self.answers(reply)
    }
    /// The value in a reply that fits.
    fn value(&self, reply: &[u8]) -> Vec<u8> {
        if !self.due {
            self.bytes.clone()
        } else if reply.len() > 64 {
            reply[64..].to_vec()
        } else {
            Vec::new()
        }
    }
}

pub(crate) struct Desk {
    gid: Digest,
    t: usize,
    /// The list. Named parties stand at its end, so the first T are the first that are not out, and all return once
    /// fewer than T are left.
    order: Vec<Party>,
    /// The handle of party i in mode m at place 2 (i - 1) + m, or the empty value.
    handles: Vec<Vec<u8>>,
    /// The parties whose handles were dropped since the last offers. The open batch brings them no new handle.
    gone: Parties,
    /// An entry for each signer in rising order. It is empty after rest, also inside a batch, and after end.
    asked: Vec<Asked>,
    pub(crate) suspects: Parties,
}

/// The set of the first count parties of a list.
fn set_of(order: &[Party], count: usize) -> Parties {
    let mut s = 0;
    for a in 0..count {
        s |= alone(order[a]);
    }
    s
}
/// Appends the parties of the list that lie in s, or those that do not.
fn put_part(order: &[Party], s: Parties, inside: bool, out: &mut Vec<Party>) {
    for a in 0..order.len() {
        if sets::has(s, order[a]) == inside {
            out.push(order[a]);
        }
    }
}
fn slot(i: Party, mode: u8) -> usize {
    2 * (usize::from(i) - 1) + usize::from(mode)
}
/// The value if it is wanted and has the length of a handle, and else the empty value.
fn whole(value: &[u8], wanted: bool) -> Vec<u8> {
    if wanted && value.len() == 64 { value.to_vec() } else { Vec::new() }
}

impl Desk {
    /// A desk on a list that holds each party once.
    pub(crate) fn new(g: &Group, order: &[Party]) -> Result<Self, Abort> {
        let n = usize::from(g.row.n);
        if order.len() != n || sets::place(set_of(order, order.len()), g.row.n + 1) != n {
            return Err(Abort::Refused);
        }
        let (t, handles) = (usize::from(g.row.t), vec![Vec::new(); 2 * n]);
        Ok(Self { gid: g.gid, t, order: order.to_vec(), handles, gone: 0, asked: Vec::new(), suspects: 0 })
    }
    pub(crate) fn order(&self) -> &[Party] {
        &self.order
    }
    pub(crate) fn signers(&self) -> Parties {
        set_of(&self.order, self.t)
    }

    /// The entry of party i at Offer: its handle, or a request for one.
    fn offer_to(&self, i: Party, mode: u8, name: &Key, tail: &[u8]) -> Asked {
        let held = &self.handles[slot(i, mode)];
        if held.is_empty() {
            Asked::new(&self.gid, i, Step::Offer, &join(name, tail))
        } else {
            Asked::held(Step::Offer, held.clone())
        }
    }
    /// Asks the signers for the handles in this mode that are missing, each under its name and the tail. It refuses
    /// while entries stand, so that each round of offers ends in a batch or a name.
    pub(crate) fn offer(&mut self, g: &Group, mode: u8, names: &[Key], tail: &[u8]) -> Result<(), Abort> {
        if self.gid != g.gid || names.len() != self.t || !self.asked.is_empty() {
            return Err(Abort::Refused);
        }
        let (members, mut asked) = (sets::members(self.signers()), Vec::new());
        for m in 0..members.len() {
            asked.push(self.offer_to(members[m], mode, &names[m], tail));
        }
        (self.asked, self.gone) = (asked, 0);
        Ok(())
    }
    /// Notes a request to each signer, from a list with an entry for each. An empty one asks for nothing.
    pub(crate) fn ask(&mut self, step: Step, requests: &[Vec<u8>]) {
        let (members, mut asked) = (sets::members(self.signers()), Vec::new());
        for m in 0..members.len() {
            asked.push(Asked::new(&self.gid, members[m], step, &requests[m]));
        }
        self.asked = asked;
    }
    /// Asks for nothing until the next request.
    pub(crate) fn rest(&mut self) {
        self.asked = Vec::new();
    }
    /// Takes a value in place of the reply of signer number m.
    pub(crate) fn hold(&mut self, m: usize, value: Vec<u8>) {
        self.asked[m] = Asked::held(self.asked[m].step, value);
    }
    /// The requests whose replies are due, and the empty value for the other signers.
    pub(crate) fn requests(&self) -> Vec<Vec<u8>> {
        let mut out = Vec::new();
        for m in 0..self.asked.len() {
            out.push(if self.asked[m].due { self.asked[m].bytes.clone() } else { Vec::new() });
        }
        out
    }

    /// Whether the bytes answer the request whose reply is due from j.
    pub(crate) fn answers(&self, g: &Group, j: Party, reply: &[u8]) -> bool {
        let s = self.signers();
        let m = sets::place(s, j);
        self.gid == g.gid && sets::has(s, j) && m < self.asked.len() && self.asked[m].answers(reply)
    }
    /// The values of the signers. It refuses unless each reply answers its request or is empty, which is silence.
    pub(crate) fn take(&self, g: &Group, replies: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        if self.gid != g.gid || replies.len() != self.asked.len() {
            return Err(Abort::Refused);
        }
        let (mut out, mut fine) = (Vec::new(), true);
        for m in 0..replies.len() {
            fine &= self.asked[m].fits(&replies[m]);
            out.push(self.asked[m].value(&replies[m]));
        }
        if fine { Ok(out) } else { Err(Abort::Refused) }
    }

    /// Two signers: the place of own, its Reveal value and the Reveal request of the other, if both replies are due.
    pub(crate) fn early(&self, g: &Group, own: Party, reply: &[u8]) -> Result<Early, Abort> {
        if self.asked.len() != 2 || !sets::has(self.signers(), own) || self.gid != g.gid {
            return Err(Abort::Refused);
        }
        let at = sets::place(self.signers(), own);
        let (mine, theirs) = (&self.asked[at], &self.asked[1 - at]);
        if !(mine.due && theirs.due && mine.step == Step::Reveal && theirs.step == Step::Reveal) {
            return Err(Abort::Refused);
        }
        if !mine.fits(reply) {
            return Err(Abort::Refused);
        }
        Ok(Early { at, value: mine.value(reply), request: theirs.bytes.clone() })
    }
    /// Two signers: keeps the value of own, and notes the request that joins Reveal and Sign for the other.
    pub(crate) fn pair(&mut self, e: Early, request: &[u8]) {
        self.asked[1 - e.at] = Asked::new(&self.gid, self.member(1 - e.at), Step::Pair, request);
        self.hold(e.at, e.value);
    }
    /// The place of the signer whose reply holds Reveal and Sign, or the number of entries.
    pub(crate) fn paired(&self) -> usize {
        let mut at = self.asked.len();
        for m in 0..self.asked.len() {
            if self.asked[m].step == Step::Pair {
                at = m;
            }
        }
        at
    }
    /// Signer number m.
    pub(crate) fn member(&self, m: usize) -> Party {
        sets::members(self.signers())[m]
    }

    /// Keeps the handles that the signers gave in a mode. Empty values drop the handles that a batch has spent.
    pub(crate) fn keep(&mut self, mode: u8, values: &[Vec<u8>]) {
        let members = sets::members(self.signers());
        for m in 0..members.len() {
            self.handles[slot(members[m], mode)] = whole(&values[m], !sets::has(self.gone, members[m]));
        }
    }
    /// The signers whose values are empty.
    pub(crate) fn silent(&self, values: &[Vec<u8>]) -> Parties {
        let (members, mut s) = (sets::members(self.signers()), 0);
        for m in 0..members.len() {
            if values[m].is_empty() {
                s |= alone(members[m]);
            }
        }
        s
    }
    /// Drops the handles of these parties.
    pub(crate) fn forget(&mut self, parties: Parties) {
        self.gone |= parties;
        for a in 0..self.handles.len() {
            if sets::has(parties, (a / 2) as Party + 1) {
                self.handles[a] = Vec::new();
            }
        }
    }
    /// Between offer and begin: the signers among these parties give no handle.
    pub(crate) fn mute(&mut self, parties: Parties) {
        let members = sets::members(self.signers());
        for m in 0..self.asked.len() {
            if sets::has(parties, members[m]) {
                self.asked[m] = Asked::held(Step::Offer, Vec::new());
            }
        }
    }
    /// The end of a batch or of its offers. Named parties go to the end of the list, and make a new Offer on return.
    pub(crate) fn end(&mut self, convicted: Parties, suspects: Parties) {
        let (named, mut order) = (convicted | suspects, Vec::new());
        put_part(&self.order, named, false, &mut order);
        put_part(&self.order, named, true, &mut order);
        self.forget(named);
        (self.order, self.asked, self.suspects) = (order, Vec::new(), suspects);
    }
    /// The end that a failure brings: a conviction, or the suspects if it names nobody. It says whether there is one.
    pub(crate) fn fail(&mut self, e: Abort, suspects: Parties) -> bool {
        match e {
            Abort::Party(j) => self.end(alone(j), 0),
            Abort::Nobody => self.end(0, suspects),
            _ => return false,
        }
        true
    }
}

/// What the order for two signers reads before it asks the other signer.
pub(crate) struct Early {
    at: usize,
    pub(crate) value: Vec<u8>,
    pub(crate) request: Vec<u8>,
}
