//! The coordinator of a signing session. It holds no secret of the key and is not trusted. The seed of a session stays
//! secret and serves once, since the naming of parties rests on it. No party recomputes its sums.
//! Each step takes the signers' replies in rising order, gives each signer its next request, or does both.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::file::File;
use crate::file::Offset;
use crate::file::serves;
use crate::group::Group;
use crate::pack;
use crate::params::Places;
use crate::params::RESPONSES;
use crate::params::Row;
use crate::pick;
use crate::pick::Pick;
use crate::respond;
use crate::session::message_hash;
use crate::session::take_sums;
use crate::steer::Steering;
use crate::view;
use crate::view::PAIR;
use crate::view::SEED;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wire;
use crate::wire::ECHO;

/// A group with a file and the tables for steering.
pub struct Coordinator {
    g: Box<Group>,
    file: File,
    steering: Steering,
}
/// The steps of a session.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Stage {
    Commit,
    Open,
    Refine,
    Ready,
    Reveal,
    Sign,
    Ask,
    Respond,
    Waiting,
    Again,
}
/// An attempt with an index: its offset, its set and, once it is live, the sum of refinements and the pick.
struct Attempt {
    index: u16,
    offset: Offset,
    places: Places,
    sum: Vec<u16>,
    pick: Option<Box<Pick>>,
    _fill: [u8; FILL],
}
/// Zero bytes in the place of padding, which would take old bytes of the stack to the heap.
const FILL: usize = 6;
/// A session as the coordinator sees it.
pub struct Session {
    fd: Digest,
    stage: Stage,
    set: Parties,
    signers: Vec<Party>,
    /// The seed of the cues in requests, and the rounds of requests so far.
    seed: Wiped<Key>,
    rounds: u16,
    /// The echo that each signer's next reply must start with, unless this reply is the wait.
    echoes: Vec<[u8; ECHO]>,
    commits: Vec<Vec<u8>>,
    list: Vec<u8>,
    vw: Digest,
    /// The sums S, and after Open the sums less the low pads.
    sums: Vec<u16>,
    low_seeds: Vec<u8>,
    high_seeds: Vec<u8>,
    /// The attempts that are still in play, in boxes, so that an empty place takes no unwritten bytes from the stack.
    attempts: Vec<Option<Box<Attempt>>>,
    ctx: Vec<u8>,
    msg: Vec<u8>,
    asked: usize,
    /// The requests of Respond so far, the last ones, and the reply wait to each of these.
    asks: usize,
    last: Vec<Vec<u8>>,
    waits: Vec<[u8; ECHO]>,
    /// The replies to the last requests. An empty one is still to come.
    given: Vec<Vec<u8>>,
}
/// What the replies to Respond give.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Answer {
    /// A signature that verifies.
    Signed(Vec<u8>),
    /// No signature. The session may ask for another attempt.
    Failed,
    /// The signers at these places, from 0, wait. The caller opens at most Coordinator::refill sessions under the same
    /// account at their processes, asks for no other response there, and then calls Session::again.
    Waiting(Vec<usize>),
}

/// An empty reply names nobody, since a false tag or digest from another party stops an honest one.
pub(crate) fn present(replies: &[Vec<u8>]) -> Result<(), Abort> {
    let mut all = true;
    for l in 0..replies.len() {
        all &= !replies[l].is_empty();
    }
    if all { Ok(()) } else { Err(Abort::Nobody) }
}
fn echoed(echo: &[u8; ECHO], reply: &[u8]) -> bool {
    reply.len() >= ECHO && reply[..ECHO] == *echo
}
/// The replies without their echoes. An empty reply, or one that answers another request, names nobody.
fn bodies(echoes: &[[u8; ECHO]], replies: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
    present(replies)?;
    let (mut out, mut all) = (Vec::with_capacity(replies.len()), true);
    for l in 0..replies.len() {
        all &= echoed(&echoes[l], &replies[l]);
        if all {
            out.push(replies[l][ECHO..].to_vec());
        }
    }
    if all { Ok(out) } else { Err(Abort::Stale) }
}
/// The first place, from 1, whose reply does not have the length, or 0.
fn misfit(replies: &[Vec<u8>], len: usize) -> usize {
    let mut failed = 0;
    for l in 0..replies.len() {
        if failed == 0 && replies[l].len() != len {
            failed = l + 1;
        }
    }
    failed
}
/// Names the signer at a place from 1, if there is one.
fn require(signers: &[Party], failed: usize) -> Result<(), Abort> {
    if failed == 0 { Ok(()) } else { Err(Abort::Party(signers[failed - 1])) }
}
fn concat(replies: &[Vec<u8>], len: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for l in 0..replies.len() {
        out.extend_from_slice(&replies[l][..len]);
    }
    out
}
fn add_mod(x: &[u16], modulus: u32, sum: &mut [u16]) {
    for p in 0..sum.len() {
        sum[p] = ((u32::from(sum[p]) + u32::from(x[p])) % modulus) as u16;
    }
}
fn add_coarse(row: &Row, x: &[u16], sum: &mut [u16]) {
    let places = row.places();
    for p in 0..sum.len() {
        sum[p] = ((u32::from(sum[p]) + u32::from(x[p])) % (16 * row.steps(p % places))) as u16;
    }
}
/// Adds the vectors of one commitment, and says whether they decode.
fn add_commit(g: &Group, b: &[u8], sums: &mut [u16]) -> bool {
    match take_sums(&g.row, &b[PAIR..]) {
        Ok(v) => {
            add_coarse(&g.row, &v, sums);
            true
        }
        Err(_) => false,
    }
}
/// Adds the refinements of one attempt, and says whether they decode.
fn add_refined(g: &Group, b: &[u8], x: &mut Option<Box<Attempt>>) -> bool {
    match (pack::take_fine(&g.row, b), x) {
        (Ok(v), Some(x)) => {
            add_mod(&v, g.row.fine, &mut x.sum);
            true
        }
        (Ok(_), None) => true,
        (Err(_), _) => false,
    }
}
/// The first place, from 1, whose reply to Respond has no form that a response may have, or 0.
fn unframed(row: &Row, replies: &[Vec<u8>]) -> usize {
    let mut failed = 0;
    for l in 0..replies.len() {
        if failed == 0 && !respond::framed(row, &replies[l]) {
            failed = l + 1;
        }
    }
    failed
}
/// The tags for the signer at place a, from the replies to Reveal.
fn tags_for(replies: &[Vec<u8>], tag: usize, a: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for b in 0..replies.len() {
        if b != a {
            let at = SEED + tag * (a - usize::from(a > b));
            out.extend_from_slice(&replies[b][at..at + tag]);
        }
    }
    out
}

/// The reply wait to each request.
fn waits(requests: &[Vec<u8>]) -> Vec<[u8; ECHO]> {
    let mut out = Vec::with_capacity(requests.len());
    for l in 0..requests.len() {
        out.push(wire::wait(&requests[l]));
    }
    out
}

impl Coordinator {
    /// The coordinator of a group, with a file that was installed for its key. File::rate says whether it serves.
    pub fn new(g: Box<Group>, file: File) -> Result<Self, Abort> {
        if file.gid != g.gid {
            return Err(Abort::Refused);
        }
        let steering = Steering::new(&g, &file);
        Ok(Self { g, file, steering })
    }
    /// The group.
    pub fn group(&self) -> &Group {
        &self.g
    }
    /// The file that each session names.
    pub fn file(&self) -> &File {
        &self.file
    }
    /// The most sessions that a wait for one response asks for.
    pub fn refill(&self) -> usize {
        self.g.row.price.div_ceil(self.g.row.k as u64) as usize
    }
    /// A session of a signer set on 32 fresh bytes that are not zero, with the requests of Commit in the rising order
    /// of the signers. A fixed set is the set of all parties.
    pub fn begin(&self, set: Parties, fresh: &Key) -> Result<(Session, Vec<Vec<u8>>), Abort> {
        let signers = view::members(&self.g.row, set);
        if !view::quorum(&self.g.row, set) || crate::wipe::same(fresh, &[0; 32]) {
            return Err(Abort::Refused);
        }
        let mut s = Session {
            fd: self.file.fd,
            stage: Stage::Commit,
            set,
            signers,
            seed: cut(fresh, 0),
            rounds: 0,
            echoes: Vec::new(),
            commits: Vec::new(),
            list: Vec::new(),
            vw: [0; 64],
            sums: Vec::new(),
            low_seeds: Vec::new(),
            high_seeds: Vec::new(),
            attempts: Vec::new(),
            ctx: Vec::new(),
            msg: Vec::new(),
            asked: 0,
            asks: 0,
            last: Vec::new(),
            waits: Vec::new(),
            given: Vec::new(),
        };
        let requests = s.requests(wire::COMMIT, &self.g.gid, &[]);
        s.expect(&requests, &[]);
        Ok((s, requests))
    }
}

impl Session {
    /// The request to each party: the step, gid at Commit and else its digest cm, a cue, then the body.
    fn requests(&mut self, step: u8, gid: &Digest, body: &[u8]) -> Vec<Vec<u8>> {
        let mut out = Vec::new();
        for l in 0..self.signers.len() {
            let name = if step == wire::COMMIT { &gid[..] } else { &self.list[PAIR * l..PAIR * l + 64] };
            out.push(wire::request(step, name, &wire::fresh(&self.seed.0, self.rounds, l), body));
        }
        self.rounds += 1;
        out
    }
    /// Keeps the echoes of requests.
    fn expect(&mut self, requests: &[Vec<u8>], x: &[u8]) {
        self.echoes = Vec::with_capacity(requests.len());
        for l in 0..requests.len() {
            self.echoes.push(wire::echo(&requests[l], x));
        }
    }
    /// Whether a reply answers the last request to the signer at a place, from 0, also once a step took it. A host
    /// drops a reply that does not, and waits on, since the step would end the session. It does not show who sent the
    /// reply. A wait passes only until responded has taken the replies to ask, since a late copy of the first wait has
    /// the bytes of a second.
    pub fn answers(&self, place: usize, reply: &[u8]) -> bool {
        place < self.echoes.len()
            && (echoed(&self.echoes[place], reply)
                || (self.stage == Stage::Respond && self.is_wait(place, reply)))
    }
    /// Whether a reply is the wait to the last request of Respond at a place.
    fn is_wait(&self, place: usize, reply: &[u8]) -> bool {
        place < self.waits.len() && *reply == self.waits[place]
    }
    /// Moves from one stage to the next, if the call comes in its turn, under the session's key and file and with one
    /// reply for each signer.
    fn advance(&mut self, c: &Coordinator, from: Stage, to: Stage, replies: usize) -> Result<(), Abort> {
        if self.fd != c.file.fd || self.stage != from || replies != self.signers.len() {
            return Err(Abort::Refused);
        }
        self.stage = to;
        Ok(())
    }
    /// The bits of the attempts in play.
    fn playing(&self) -> Vec<bool> {
        let mut out = Vec::new();
        for j in 0..self.attempts.len() {
            out.push(self.attempts[j].is_some());
        }
        out
    }
    /// The signers, in rising order.
    pub fn signers(&self) -> &[Party] {
        &self.signers
    }
    /// The handle cm of the signer at a place, from 0, once the replies to Commit are in. Expire names it.
    pub fn handle(&self, place: usize) -> Option<Digest> {
        if place < self.list.len() / PAIR { Some(pack::digest_at(&self.list, PAIR * place)) } else { None }
    }
    /// The number of attempts in play: named after Open, live after Refine, and flagged by all after Sign.
    pub fn in_play(&self) -> usize {
        pack::ones(&self.playing())
    }
    /// Takes the replies to Commit, and gives the requests of Open.
    pub fn committed(
        mut self,
        c: &Coordinator,
        replies: &[Vec<u8>],
    ) -> Result<(Session, Vec<Vec<u8>>), Abort> {
        self.advance(c, Stage::Commit, Stage::Open, replies.len())?;
        let (g, row) = (c.group(), &c.g.row);
        self.commits = bodies(&self.echoes, replies)?;
        require(&self.signers, misfit(&self.commits, PAIR + row.k * pack::coarse_len(row)))?;
        let places = row.places();
        let (mut sums, mut failed) = (vec![0u16; places * row.k], 0);
        for l in 0..row.t {
            if !add_commit(g, &self.commits[l], &mut sums) && failed == 0 {
                failed = l + 1;
            }
        }
        require(&self.signers, failed)?;
        let mut sent = Vec::new();
        for j in 0..row.k {
            pack::put_coarse(&mut sent, row, &sums[places * j..places * (j + 1)]);
        }
        self.list = concat(&self.commits, PAIR);
        self.vw = view::first(g, &self.fd, self.set, &self.list, &sent);
        self.sums = sums;
        let named = pack::join(&self.fd, &self.set.to_le_bytes()[..row.set_len()]);
        let requests = self.requests(wire::OPEN, &g.gid, &pack::join(&pack::join(&named, &self.list), &sent));
        self.expect(&requests, &[]);
        Ok((self, requests))
    }
    fn steer(&self, c: &Coordinator, j: usize) -> Option<Box<Attempt>> {
        let (g, count) = (c.group(), c.g.row.places());
        let base = &self.sums[count * j..count * (j + 1)];
        let index = c.steering.steer(g, &c.file, base)?;
        let offset = c.file.off(g, index, base);
        if !serves(g, base, &offset) {
            return None;
        }
        let places = view::places(&g.row, &self.vw, &self.low_seeds, j as u16, base, &offset.o)?;
        Some(Box::new(Attempt {
            index,
            offset,
            places,
            sum: vec![0; g.row.refined()],
            pick: None,
            _fill: [0; FILL],
        }))
    }
    /// Takes the replies to Open, names an offset for each attempt that has one, and gives the requests of Refine.
    pub fn opened(mut self, c: &Coordinator, replies: &[Vec<u8>]) -> Result<(Session, Vec<Vec<u8>>), Abort> {
        self.advance(c, Stage::Open, Stage::Refine, replies.len())?;
        let seeds = bodies(&self.echoes, replies)?;
        require(&self.signers, misfit(&seeds, SEED))?;
        self.low_seeds = concat(&seeds, SEED);
        self.sums = view::unpadded(&c.g, &self.signers, &self.list, &self.low_seeds, &self.sums)?;
        let mut offsets = Vec::new();
        for j in 0..c.g.row.k {
            let x = self.steer(c, j);
            if let Some(x) = &x {
                offsets.extend_from_slice(&x.index.to_le_bytes());
            }
            self.attempts.push(x);
        }
        let mut named = Vec::new();
        pack::put_bits(&mut named, &self.playing());
        self.vw = view::second(&c.g.row, &self.vw, &self.low_seeds, &named, &offsets);
        let requests = self.requests(
            wire::REFINE,
            &c.g.gid,
            &pack::join(&pack::join(&self.low_seeds, &named), &offsets),
        );
        self.expect(&requests, &[]);
        Ok((self, requests))
    }
    /// Reads one reply to Refine, and says whether it fits. named holds the attempts that had an offset.
    fn take_refined(&mut self, g: &Group, named: &[bool], b: &[u8]) -> bool {
        let (k, len) = (g.row.k, pack::fine_len(&g.row));
        let head = pack::bits_len(k).min(b.len());
        let kept = match pack::take_bits(&b[..head], k) {
            Ok(kept) => kept,
            Err(_) => return false,
        };
        if b.len() != head + len * pack::ones(&kept) {
            return false;
        }
        let (mut at, mut fine) = (head, true);
        for j in 0..k {
            if kept[j] {
                fine &= named[j] && add_refined(g, &b[at..at + len], &mut self.attempts[j]);
                at += len;
            } else {
                self.attempts[j] = None;
            }
        }
        fine
    }
    /// Takes the replies to Refine. The session then waits for a message, and in_play counts its live attempts.
    pub fn refined(mut self, c: &Coordinator, replies: &[Vec<u8>]) -> Result<Session, Abort> {
        self.advance(c, Stage::Refine, Stage::Ready, replies.len())?;
        let replies = bodies(&self.echoes, replies)?;
        let (named, mut failed) = (self.playing(), 0);
        for l in 0..replies.len() {
            if !self.take_refined(&c.g, &named, &replies[l]) && failed == 0 {
                failed = l + 1;
            }
        }
        require(&self.signers, failed)?;
        Ok(self)
    }
    /// Gives the requests of Reveal, for a context of at most 255 bytes and a message.
    pub fn reveal(
        mut self,
        c: &Coordinator,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<(Session, Vec<Vec<u8>>), Abort> {
        self.advance(c, Stage::Ready, Stage::Reveal, c.g.row.t)?;
        if ctx.len() > 255 {
            return Err(Abort::Refused);
        }
        let (mut live, mut sums) = (Vec::new(), Vec::new());
        pack::put_bits(&mut live, &self.playing());
        for j in 0..self.attempts.len() {
            if let Some(x) = &self.attempts[j] {
                pack::put_fine(&mut sums, &c.g.row, &x.sum);
            }
        }
        self.vw = view::third(&c.g.row, &self.vw, &message_hash(&c.g, ctx, msg), &live, &sums);
        sums.push(ctx.len() as u8);
        self.ctx = ctx.to_vec();
        self.msg = msg.to_vec();
        let requests = self.requests(
            wire::REVEAL,
            &c.g.gid,
            &pack::join(&pack::join(&pack::join(&live, &sums), ctx), msg),
        );
        self.expect(&requests, &[]);
        Ok((self, requests))
    }
    /// The pick of attempt j, if it has one.
    fn pick(&self, g: &Group, mu: &Digest, highs: &view::Highs, j: usize) -> Option<Box<Pick>> {
        let (x, count, places) = (self.attempts[j].as_ref()?, g.row.refined(), g.row.places());
        let (base, top) =
            (&self.sums[places * j..places * (j + 1)], &highs.top[places * j..places * (j + 1)]);
        let fine = &highs.fine[count * j..count * (j + 1)];
        let a = pick::point(&g.row, base, top, &x.sum, fine, &x.places, &x.offset.o);
        let found = pick::pick(g, mu, &pick::label(&self.vw, &self.high_seeds, j), &a, &x.places)?;
        Some(Box::new(found))
    }
    /// Takes the replies to Reveal, and gives the requests of Sign.
    pub fn revealed(
        mut self,
        c: &Coordinator,
        replies: &[Vec<u8>],
    ) -> Result<(Session, Vec<Vec<u8>>), Abort> {
        self.advance(c, Stage::Reveal, Stage::Sign, replies.len())?;
        let (replies, tag) = (bodies(&self.echoes, replies)?, c.g.row.tag_len());
        require(&self.signers, misfit(&replies, SEED + tag * (replies.len() - 1)))?;
        self.high_seeds = concat(&replies, SEED);
        let highs = view::highs(&c.g, &self.signers, &self.list, &self.high_seeds)?;
        let mu = message_hash(&c.g, &self.ctx, &self.msg);
        for j in 0..self.attempts.len() {
            let pick = self.pick(&c.g, &mu, &highs, j);
            if let Some(x) = &mut self.attempts[j] {
                x.pick = pick;
            }
        }
        let mut requests = self.requests(wire::SIGN, &c.g.gid, &self.high_seeds.clone());
        for a in 0..requests.len() {
            requests[a].extend_from_slice(&tags_for(&replies, tag, a));
        }
        self.expect(&requests, &[]);
        Ok((self, requests))
    }
    /// Reads one string of flags, and says whether it decodes and flags live attempts alone.
    fn take_flags(&mut self, live: &[bool], b: &[u8]) -> bool {
        let flags = match pack::take_bits(b, live.len()) {
            Ok(flags) => flags,
            Err(_) => return false,
        };
        let mut fine = true;
        for j in 0..live.len() {
            fine &= live[j] || !flags[j];
            if !flags[j] {
                self.attempts[j] = None;
            }
        }
        fine
    }
    /// Takes the replies to Sign, and keeps the attempts that all flagged.
    pub fn flagged(mut self, c: &Coordinator, replies: &[Vec<u8>]) -> Result<Session, Abort> {
        self.advance(c, Stage::Sign, Stage::Ask, replies.len())?;
        let replies = bodies(&self.echoes, replies)?;
        let (live, mut failed) = (self.playing(), 0);
        for l in 0..replies.len() {
            if !self.take_flags(&live, &replies[l]) && failed == 0 {
                failed = l + 1;
            }
        }
        require(&self.signers, failed)?;
        Ok(self)
    }
    /// What the echo reads of attempt j, if it is in play with a pick that is admitted.
    fn usable(&self, g: &Group, j: usize) -> Option<Vec<u8>> {
        let x = self.attempts[j].as_ref()?;
        let pick = x.pick.as_ref()?;
        let mut out = Vec::new();
        wire::put_pick(&pick.ctilde, &pick.fit.c, &mut out);
        if g.admit.admits(&g.tables, &pick.fit.spec, &x.places) { Some(out) } else { None }
    }
    /// The requests of Respond for the first admitted attempt in play, or None, which ends the session. A session
    /// asks four times at most.
    pub fn ask(mut self, c: &Coordinator) -> Option<(Session, Vec<Vec<u8>>)> {
        self.advance(c, Stage::Ask, Stage::Respond, c.g.row.t).ok()?;
        let (mut j, mut found) = (0, None);
        while self.asks < RESPONSES && j < self.attempts.len() && found.is_none() {
            found = self.usable(&c.g, j);
            j += 1;
        }
        let x = found?;
        self.asked = j - 1;
        self.asks += 1;
        let requests = self.requests(wire::RESPOND, &c.g.gid, &(self.asked as u16).to_le_bytes());
        self.expect(&requests, &x);
        self.waits = waits(&requests);
        self.given = vec![Vec::new(); requests.len()];
        self.last = requests.clone();
        Some((self, requests))
    }
    /// Combine on the offset and the sum of the responses.
    fn combined(&self, g: &Group, offset: &Offset, pick: &Pick, replies: &[Vec<u8>]) -> Option<Vec<u8>> {
        let (z, mut c, mut sig) =
            (respond::sum(&g.row, replies, offset)?, pick.fit.c, vec![0; g.row.set.sig_len()]);
        c[0] = 1;
        let made = g.public.assemble_for(&c, &pick.ctilde, &z, &pick.w1, &mut sig);
        if made && mldsa::verify(g.row.set, &g.pk, &self.ctx, &self.msg, &sig) { Some(sig) } else { None }
    }
    /// The signature of the asked attempt, or None, or the name of a party whose response lies far from its point.
    fn finish(&self, g: &Group, replies: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        let mut sig = None;
        if let Some(x) = &self.attempts[self.asked] {
            if let Some(pick) = &x.pick {
                sig = self.combined(g, &x.offset, pick, replies);
                if sig.is_none() {
                    let seeds = pack::join(&self.low_seeds, &self.high_seeds);
                    require(
                        &self.signers,
                        respond::far(g, &self.commits, &seeds, self.asked, &pick.fit.c, replies),
                    )?;
                }
            }
        }
        Ok(sig)
    }
    /// The places whose reply is still to come.
    fn open_places(&self) -> Vec<usize> {
        let mut out = Vec::new();
        for l in 0..self.given.len() {
            if self.given[l].is_empty() {
                out.push(l);
            }
        }
        out
    }
    /// Keeps each reply that is no wait.
    fn keep(&mut self, places: &[usize], replies: &[Vec<u8>]) {
        for a in 0..places.len() {
            if !self.is_wait(places[a], &replies[a]) {
                self.given[places[a]] = replies[a].clone();
            }
        }
    }
    /// Whether each reply that is kept echoes its request.
    fn kept_echo(&self) -> bool {
        let mut all = true;
        for l in 0..self.given.len() {
            all &= self.given[l].is_empty() || echoed(&self.echoes[l], &self.given[l]);
        }
        all
    }
    /// Takes the replies to ask, one for each signer, or to again, one for each signer that waited. A wait among the
    /// replies to again, which answers does not pass, ends the session.
    pub fn responded(mut self, c: &Coordinator, replies: &[Vec<u8>]) -> Result<(Session, Answer), Abort> {
        let (places, first) = (self.open_places(), self.stage == Stage::Respond);
        if self.fd != c.file.fd || !(first || self.stage == Stage::Again) || replies.len() != places.len() {
            return Err(Abort::Refused);
        }
        present(replies)?;
        self.keep(&places, replies);
        if !self.kept_echo() {
            return Err(Abort::Stale);
        }
        let waiting = self.open_places();
        if !waiting.is_empty() {
            self.stage = Stage::Waiting;
            return if first { Ok((self, Answer::Waiting(waiting))) } else { Err(Abort::Waited) };
        }
        let (g, replies) = (c.group(), bodies(&self.echoes, &self.given)?);
        require(&self.signers, unframed(&g.row, &replies))?;
        let sig = self.finish(g, &replies)?;
        self.attempts[self.asked] = None;
        self.stage = Stage::Ask;
        self.waits = Vec::new();
        match sig {
            Some(sig) => Ok((self, Answer::Signed(sig))),
            None => Ok((self, Answer::Failed)),
        }
    }
    /// The requests of Respond once more, unchanged, for the places that wait, in their order.
    pub fn again(mut self, c: &Coordinator) -> Result<(Session, Vec<Vec<u8>>), Abort> {
        self.advance(c, Stage::Waiting, Stage::Again, c.g.row.t)?;
        let (places, mut out) = (self.open_places(), Vec::new());
        for a in 0..places.len() {
            out.push(self.last[places[a]].clone());
        }
        Ok((self, out))
    }
}

#[cfg(feature = "trial-rows")]
pub mod units;
