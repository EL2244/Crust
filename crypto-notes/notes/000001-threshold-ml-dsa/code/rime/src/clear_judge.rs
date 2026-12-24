//! The coordinator of the clear form, which holds no secret and tests each message. An abort that names a party
//! convicts it. A failure or a dispute ends the session, but a refusal, pair_request and split_reply do not.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::arith::add_mod;
use crate::arith::zeros;
use crate::audit;
use crate::audit::AUDITS;
use crate::coordinator::signature;
use crate::dispute::Cell;
use crate::dispute::Dispute;
use crate::fips::Poly;
use crate::group::Group;
use crate::halves;
use crate::halves::ClearGroup;
use crate::halves::Frame;
use crate::halves::drawn;
use crate::halves::response_len;
use crate::halves::seeds_len;
use crate::pack;
use crate::pack::Reader;
use crate::pack::join;
use crate::session::some;
use crate::sets;
use crate::steer;
use crate::steer::Pick;
use crate::wipe::Wiped;

/// What the coordinator keeps of one signer.
#[derive(Clone)]
struct Record {
    l: Party,
    hd: Digest,
    tk: Digest,
    cm: Vec<u8>,
    list: Vec<u8>,
    /// The padded cells, and after Reveal the cells.
    cells: Vec<Poly>,
    /// The Reveal value, once it has passed.
    revealed: Vec<u8>,
    /// L times the public image of the signer's share.
    image: Vec<Poly>,
    codes: Vec<u8>,
    /// A response for each live attempt, which is empty where there is none.
    responses: Vec<Vec<Poly>>,
    complaint: Party,
}

/// What a call gives when it convicts nobody.
pub enum Judged<T> {
    /// All tests passed.
    Passed(T),
    /// Two signers disagree on a value of their pair key.
    Disputed(Box<Dispute>),
}

/// A session of the clear form, from its Commit requests to a signature.
pub struct ClearSession {
    /// The key under which the session began. Each call but split_reply refuses the group of another.
    gid: Digest,
    frame: Frame,
    /// The calls passed since begin, or 255 where turn or want ended the session, as after signed in mode 0.
    step: u8,
    /// The signers that gave no reply.
    quiet: Parties,
    /// The place and value of the signer beside the coordinator, once pair_request has passed a part of it on.
    local: Option<(usize, Vec<u8>)>,
    records: Vec<Record>,
    ctx: Vec<u8>,
    msg: Vec<u8>,
    mu: Digest,
    ssid: Digest,
    live: Vec<usize>,
    audited: Vec<usize>,
    sum: Vec<u8>,
    picks: Vec<Option<Pick>>,
    /// The live attempts to which all signers respond, and in mode 1 those of them that the last request wanted.
    ready: Vec<usize>,
    wanted: Vec<usize>,
}

fn convict(failed: Party) -> Result<(), Abort> {
    if failed == 0 { Ok(()) } else { Err(Abort::Party(failed)) }
}
/// The places at which the list holds the code.
fn places(codes: &[u8], code: u8) -> Vec<usize> {
    let mut out = Vec::new();
    for m in 0..codes.len() {
        if codes[m] == code {
            out.push(m);
        }
    }
    out
}

impl Record {
    fn new(g: &Group, frame: &Frame, m: usize, salt: &Key) -> Self {
        let (l, mut hd) = (sets::members(frame.s)[m], [0; 64]);
        hd.copy_from_slice(&frame.hds[64 * m..64 * m + 64]);
        let (tk, image) =
            (halves::token(g, l, &hd, salt, frame.s, &frame.hds), audit::share_image(g, l, frame.s));
        let (cm, list, cells, revealed, codes) = (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
        Self { l, hd, tk, cm, list, cells, revealed, image, codes, responses: Vec::new(), complaint: 0 }
    }
    /// Commit: lengths are exact, and the mode and the list give the handle. It gives the next handle.
    fn commit(&mut self, g: &Group, mode: u8, b: &[u8]) -> Result<Vec<u8>, Abort> {
        let (mut r, count) = (Reader::new(Abort::Party(self.l)), drawn(&g.row, mode));
        self.cm = r.take(b, 64)?;
        self.cells = pack::take(&r.take(b, g.row.part_len() * count)?, 10, g.row.level.k * count);
        self.list = r.take(b, 128 * count)?;
        let next = r.take(b, 64)?;
        r.done(b)?;
        if halves::handle(g, mode, &self.list) == self.hd { Ok(next) } else { Err(Abort::Party(self.l)) }
    }
    /// Whether the seed that heads b gives its digest, and with the pair seeds after it a good nonce with the cells j.
    fn audit(&self, c: &ClearGroup, frame: &Frame, j: usize, b: &[u8]) -> bool {
        let (opened, k, mut cells) =
            (audit::nonce_seed(&c.g, self.l, j, &b[..48]), c.g.row.level.k, Vec::new());
        let (y, good) = frame.nonce(c, self.l, j, &opened.0, &self.tk, &b[48..]);
        halves::put_cells(&c.g, &y.0, &mut cells);
        opened.0[..64] == self.list[128 * j..128 * j + 64]
            && good
            && cells[..] == self.cells[k * j..k * (j + 1)]
    }
    fn audits(&self, c: &ClearGroup, x: &ClearSession, b: &[u8]) -> bool {
        let (len, mut all) = (48 + seeds_len(&c.g.row), true);
        for m in 0..AUDITS {
            all &= self.audit(c, &x.frame, x.audited[m], &b[48 + len * m..48 + len * (m + 1)]);
        }
        all
    }
    /// Reveal: the seed gives cm, and the audits pass. It gives the live pad.
    fn reveal(&mut self, c: &ClearGroup, x: &ClearSession, b: &[u8]) -> Option<Wiped<Vec<u8>>> {
        if b.len() != halves::reveal_len(&c.g.row) {
            return None;
        }
        let stream = audit::commitment_of(&c.g, self.l, x.frame.s, &b[..48], drawn(&c.g.row, x.frame.mode));
        pack::add_wrapped(-1, &pack::take(&stream.0[64..], 10, self.cells.len()), 10, &mut self.cells);
        if stream.0[..64] != self.cm[..] || !self.audits(c, x, b) {
            return None;
        }
        self.revealed = b.to_vec();
        Some(audit::live_pad(&c.g, &stream.0, &x.live))
    }
    /// The place of party j among the co-signers.
    fn rank(&self, s: Parties, j: Party) -> usize {
        sets::place(s, j) - usize::from(self.l < j)
    }
    /// The pair seed that the signer sent for party j at audited attempt number x.
    fn seed(&self, g: &Group, s: Parties, j: Party, x: usize) -> &[u8] {
        let at = 96 + (48 + seeds_len(&g.row)) * x + 48 * self.rank(s, j);
        &self.revealed[at..at + 48]
    }
    /// The tag that the signer sent for party j.
    fn tag(&self, g: &Group, s: Parties, j: Party) -> &[u8] {
        let at = 48 + (48 + seeds_len(&g.row)) * AUDITS + 32 * self.rank(s, j);
        &self.revealed[at..at + 32]
    }

    /// Whether outcomes are 0 exactly where there is no pick.
    fn fits(&self, picks: &[Option<Pick>]) -> bool {
        let mut all = true;
        for m in 0..picks.len() {
            all &= (self.codes[m] != 0) == picks[m].is_some();
        }
        all
    }
    /// Whether the seed cs gives its digest, and a coin at or above the forcing level.
    fn excused(&self, g: &Group, ssid: &Digest, j: usize, cs: &[u8]) -> bool {
        let opened = audit::coin_seed(g, self.l, j, cs);
        opened.0[..64] == self.list[128 * j + 64..128 * j + 128]
            && audit::coin(g, self.l, j, &opened.0, ssid) >= g.row.places[0].forcing
    }
    fn excuses(&self, g: &Group, x: &ClearSession, list: &[usize], seeds: &[u8]) -> bool {
        let mut all = true;
        for a in 0..list.len() {
            all &= self.excused(g, &x.ssid, x.live[list[a]], &seeds[48 * a..48 * a + 48]);
        }
        all
    }
    /// Keeps the response b to live attempt number m, and gives whether it is Short.
    fn response(&mut self, g: &Group, x: &ClearSession, m: usize, b: &[u8]) -> bool {
        let (k, j) = (g.row.level.k, x.live[m]);
        self.responses[m] = halves::read_response(&g.row, b);
        match &x.picks[m] {
            Some(p) => {
                halves::short(g, &p.c, &self.responses[m], &self.image, &self.cells[k * j..k * (j + 1)]) == 1
            }
            None => false,
        }
    }
    /// Whether b holds a Short response for each listed attempt, and nothing more.
    fn respond(&mut self, g: &Group, x: &ClearSession, list: &[usize], b: &[u8]) -> bool {
        let (len, mut all) = (response_len(&g.row), true);
        if b.len() != len * list.len() {
            return false;
        }
        for a in 0..list.len() {
            all &= self.response(g, x, list[a], &b[len * a..len * (a + 1)]);
        }
        all
    }
    /// A complaint names another signer.
    fn complain(&mut self, s: Parties, b: &[u8]) -> Result<(), Abort> {
        let mut r = Reader::new(Abort::Party(self.l));
        let j = r.word(b)?;
        r.done(b)?;
        if !sets::has(s, j) || j == self.l {
            return Err(Abort::Party(self.l));
        }
        self.complaint = j;
        Ok(())
    }
    /// Sign: a complaint, or outcomes that fit the picks, true excuses and in mode 0 Short responses.
    fn sign(&mut self, g: &Group, x: &ClearSession, b: &[u8]) -> Result<(), Abort> {
        let mut r = Reader::new(Abort::Party(self.l));
        let kind = r.byte(b)?;
        if kind == 1 {
            return self.complain(x.frame.s, &b[1..]);
        }
        self.codes = r.codes(b, 2, x.live.len())?;
        self.responses = vec![Vec::new(); x.live.len()];
        let excused = places(&self.codes, 2);
        let (seeds, rest) = (r.take(b, 48 * excused.len())?, r.rest(b)?);
        let sent = if x.frame.mode == 0 { places(&self.codes, 1) } else { Vec::new() };
        if kind == 0
            && self.fits(&x.picks)
            && self.excuses(g, x, &excused, &seeds)
            && self.respond(g, x, &sent, &rest)
        {
            return Ok(());
        }
        Err(Abort::Party(self.l))
    }
}

impl ClearSession {
    /// A session of the signer set s on handles of one mode, with 32 fresh bytes of salt for each signer. It gives the
    /// Commit requests, which ask for next handles in next_mode.
    pub fn begin(
        c: &ClearGroup,
        mode: u8,
        s: Parties,
        handles: &[Vec<u8>],
        salts: &[Key],
        next_mode: u8,
    ) -> Result<(Self, Vec<Vec<u8>>), Abort> {
        let (g, signers, t) = (&c.g, sets::members(s), usize::from(c.g.row.t));
        let inside = signers.len() == t && sets::place(s, g.row.n + 1) == t;
        if mode > 1 || next_mode > 1 || !inside || handles.len() != t || salts.len() != t {
            return Err(Abort::Refused);
        }
        let (mut hds, mut failed, mut heard) = (Vec::new(), 0, true);
        for m in 0..t {
            heard &= !handles[m].is_empty();
            failed = sets::first(failed, signers[m], handles[m].len() == 64 || handles[m].is_empty());
            hds.extend_from_slice(&handles[m]);
        }
        convict(failed)?;
        if !heard {
            return Err(Abort::Nobody);
        }
        let tail = join(&join(&s.to_le_bytes(), &hds), &[next_mode + 2 * mode]);
        Ok(Self::start(g, Frame::new(g, mode, s, hds), salts, &tail))
    }
    fn start(g: &Group, frame: Frame, salts: &[Key], tail: &[u8]) -> (Self, Vec<Vec<u8>>) {
        let (mut records, mut requests) = (Vec::new(), Vec::new());
        for m in 0..salts.len() {
            records.push(Record::new(g, &frame, m, &salts[m]));
            requests.push(join(&join(&records[m].hd, &salts[m]), tail));
        }
        let (ctx, msg, live, audited, sum) = (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let (mu, ssid, picks, ready, wanted) = ([0; 64], [0; 64], Vec::new(), Vec::new(), Vec::new());
        let x = Self {
            gid: g.gid,
            frame,
            step: 0,
            quiet: 0,
            local: None,
            records,
            ctx,
            msg,
            mu,
            ssid,
            live,
            audited,
            sum,
            picks,
            ready,
            wanted,
        };
        (x, requests)
    }
    /// Refuses a call out of turn, or with another count of values than there are signers. It takes the records out,
    /// so that a call that fails after this test ends the session.
    fn turn(&mut self, c: &ClearGroup, step: u8, count: usize) -> Result<Vec<Record>, Abort> {
        if self.gid != c.g.gid || self.step != step || count != self.records.len() {
            return Err(Abort::Refused);
        }
        self.step = u8::MAX;
        Ok(core::mem::take(&mut self.records))
    }
    /// The request to each signer: its handle, then the body.
    fn ask(&self, body: &[u8]) -> Vec<Vec<u8>> {
        let mut out = Vec::new();
        for m in 0..self.records.len() {
            out.push(join(&self.records[m].hd, body));
        }
        out
    }
    /// Notes signers that were silent or aborted at the last request. The next call convicts none of them,
    /// but a Reveal value that passes may be disputed. With no conviction or dispute it gives Abort::Nobody.
    #[cfg(test)]
    pub(crate) fn silent(&mut self, signers: Parties) {
        self.quiet |= signers & self.frame.s;
    }
    /// Counts each signer whose value is empty as silent.
    fn empty(&mut self, records: &[Record], values: &[Vec<u8>]) {
        for m in 0..records.len() {
            if values[m].is_empty() {
                self.quiet |= 1 << (records[m].l - 1);
            }
        }
    }
    /// j if it is the first whose value fails, among the signers that replied.
    fn failing(&self, failed: Party, j: Party, passes: bool) -> Party {
        sets::first(failed, j, passes || sets::has(self.quiet, j))
    }
    fn heard(&self) -> Result<(), Abort> {
        if self.quiet == 0 { Ok(()) } else { Err(Abort::Nobody) }
    }

    /// Judges the Commit values, and gives each signer's next handle.
    pub fn committed(&mut self, c: &ClearGroup, values: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let (mut records, mut next, mut failed) = (self.turn(c, 0, values.len())?, Vec::new(), 0);
        self.empty(&records, values);
        for m in 0..records.len() {
            match records[m].commit(&c.g, self.frame.mode, &values[m]) {
                Ok(hd) => next.push(hd),
                Err(_) => failed = self.failing(failed, records[m].l, false),
            }
        }
        convict(failed)?;
        self.heard()?;
        (self.records, self.step) = (records, 1);
        Ok(next)
    }

    /// The live parts of the sum of all padded cells.
    fn live_sum(&self, g: &Group, records: &[Record]) -> Vec<u8> {
        let k = g.row.level.k;
        let (mut all, mut out) = (zeros(records[0].cells.len()), Vec::new());
        for m in 0..records.len() {
            pack::add_wrapped(1, &records[m].cells, 10, &mut all);
        }
        for m in 0..self.live.len() {
            pack::put(&mut out, &all[k * self.live[m]..k * (self.live[m] + 1)], 10);
        }
        out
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
        if ctx.len() > 255 {
            return Err(Abort::Refused);
        }
        let (g, records, mut cms) = (&c.g, self.turn(c, 1, self.records.len())?, Vec::new());
        for m in 0..records.len() {
            cms.extend_from_slice(&records[m].cm);
        }
        let count = drawn(&g.row, self.frame.mode);
        self.live = audit::live_of(count, aud);
        self.audited = audit::others(count, &self.live);
        self.sum = self.live_sum(g, &records);
        (self.ctx, self.msg, self.mu) = (ctx.to_vec(), msg.to_vec(), g.mu(ctx, msg));
        self.ssid = self.frame.session_id(g, &self.mu, &self.audited, aud, &cms, &self.sum);
        (self.records, self.step) = (records, 2);
        let head = join(&join(&join(aud, &cms), &self.sum), &[ctx.len() as u8]);
        Ok(self.ask(&join(&head, &join(ctx, msg))))
    }

    fn dispute(&self, a: &Record, b: &Record, x: u8, sent: [Vec<u8>; 2]) -> Box<Dispute> {
        let cell = Cell::new(x, &self.audited, &self.frame.rl, &self.ssid, a.l, b.l);
        if a.l < b.l {
            return Box::new(Dispute { x, cell, pair: [a.l, b.l], handles: [a.hd, b.hd], sent });
        }
        let [first, second] = sent;
        Box::new(Dispute { x, cell, pair: [b.l, a.l], handles: [b.hd, a.hd], sent: [second, first] })
    }
    /// The first audited attempt for which two signers that both revealed sent different pair seeds.
    fn differ(&self, g: &Group, a: &Record, b: &Record) -> Option<Box<Dispute>> {
        let both = g.row.d == 2 && a.l < b.l && !a.revealed.is_empty() && !b.revealed.is_empty();
        let (s, mut found) = (self.frame.s, None);
        for x in 0..AUDITS * usize::from(both) {
            let (mine, theirs) = (a.seed(g, s, b.l, x), b.seed(g, s, a.l, x));
            if found.is_none() && mine != theirs {
                found = Some(self.dispute(a, b, x as u8, [mine.to_vec(), theirs.to_vec()]));
            }
        }
        found
    }
    fn seed_dispute(&self, g: &Group, records: &[Record]) -> Option<Box<Dispute>> {
        let (t, mut found) = (records.len(), None);
        for p in 0..t * t {
            if found.is_none() {
                found = self.differ(g, &records[p / t], &records[p % t]);
            }
        }
        found
    }
    /// The Sign request of signer number m: its handle, all seeds of pads and the tags that the others made for it.
    fn sign_request(&self, g: &Group, m: usize) -> Vec<u8> {
        let (mut out, mut tags, l) = (self.records[m].hd.to_vec(), Vec::new(), self.records[m].l);
        for a in 0..self.records.len() {
            out.extend_from_slice(&self.records[a].revealed[..48]);
            if a != m {
                tags.extend_from_slice(self.records[a].tag(g, self.frame.s, l));
            }
        }
        join(&out, &tags)
    }
    /// Judges the Reveal values, compares the pair seeds, steers each live attempt and gives the Sign requests. It
    /// gives Abort::Nobody if no attempt has a challenge, and refuses another local value than pair_request took.
    pub fn revealed(&mut self, c: &ClearGroup, values: &[Vec<u8>]) -> Result<Judged<Vec<Vec<u8>>>, Abort> {
        if self.local.as_ref().is_some_and(|(at, value)| values.get(*at) != Some(value)) {
            return Err(Abort::Refused);
        }
        let (mut records, mut pads, mut failed) = (self.turn(c, 2, values.len())?, Vec::new(), 0);
        self.empty(&records, values);
        for m in 0..records.len() {
            match records[m].reveal(c, self, &values[m]) {
                Some(pad) => pads.push(pad),
                None => failed = self.failing(failed, records[m].l, false),
            }
        }
        convict(failed)?;
        if let Some(d) = self.seed_dispute(&c.g, &records) {
            return Ok(Judged::Disputed(d));
        }
        self.heard()?;
        self.picks = halves::picks(&c.g, &self.mu, &self.sum, &pads, self.live.len());
        if !some(&self.picks) {
            return Err(Abort::Nobody);
        }
        (self.records, self.step) = (records, 3);
        Ok(Judged::Passed(self.sign_requests(&c.g)))
    }
    fn sign_requests(&self, g: &Group) -> Vec<Vec<u8>> {
        let mut out = Vec::new();
        for m in 0..self.records.len() {
            out.push(self.sign_request(g, m));
        }
        out
    }

    /// The first complaint, as a dispute on the tag that the accused party made.
    fn tag_dispute(&self, g: &Group, records: &[Record]) -> Option<Box<Dispute>> {
        let mut found = None;
        for m in 0..records.len() {
            let (i, l) = (records[m].l, records[m].complaint);
            if found.is_none() && l != 0 && !sets::has(self.quiet, i) {
                let accused = &records[sets::place(self.frame.s, l)];
                let sent = [Vec::new(), accused.tag(g, self.frame.s, i).to_vec()];
                found = Some(self.dispute(&records[m], accused, 4 + u8::from(l > i), sent));
            }
        }
        found
    }
    /// Whether all signers respond at live attempt number m.
    fn answered(&self, m: usize) -> bool {
        let mut all = true;
        for a in 0..self.records.len() {
            all &= self.records[a].codes[m] == 1;
        }
        all
    }
    fn all_answered(&self) -> Vec<usize> {
        let mut out = Vec::new();
        for m in 0..self.live.len() {
            if self.answered(m) {
                out.push(m);
            }
        }
        out
    }
    /// u + L^-1 times the sum of the responses to live attempt number m, as a signature if Verify accepts it.
    fn combine(&self, g: &Group, m: usize, p: &Pick) -> Option<Vec<u8>> {
        let mut z = zeros(g.row.level.l);
        for a in 0..self.records.len() {
            add_mod(1, &self.records[a].responses[m], &mut z);
        }
        for l in 0..z.len() {
            halves::divide(&g.row, &mut z[l]);
        }
        add_mod(1, &steer::offset(&g.row.level, p.shift), &mut z);
        signature(g, p, &z, &self.ctx, &self.msg)
    }
    fn first_signature(&self, g: &Group, list: &[usize]) -> Option<Vec<u8>> {
        let mut found = None;
        for a in 0..list.len() {
            if let (true, Some(p)) = (found.is_none(), &self.picks[list[a]]) {
                found = self.combine(g, list[a], p);
            }
        }
        found
    }
    /// Judges the Sign values. In mode 0 it gives the signature of the first attempt that combines, if there is one. In
    /// mode 1 it gives none, and want follows.
    pub fn signed(&mut self, c: &ClearGroup, values: &[Vec<u8>]) -> Result<Judged<Option<Vec<u8>>>, Abort> {
        let (mut records, mut failed) = (self.turn(c, 3, values.len())?, 0);
        self.empty(&records, values);
        for m in 0..records.len() {
            let passes = records[m].sign(&c.g, self, &values[m]).is_ok();
            failed = self.failing(failed, records[m].l, passes);
        }
        convict(failed)?;
        if let Some(d) = self.tag_dispute(&c.g, &records) {
            return Ok(Judged::Disputed(d));
        }
        self.heard()?;
        self.records = records;
        self.ready = self.all_answered();
        if self.frame.mode == 1 {
            self.step = 4;
            return Ok(Judged::Passed(None));
        }
        Ok(Judged::Passed(self.first_signature(&c.g, &self.ready)))
    }

    /// Whether want is due.
    pub(crate) fn wants(&self) -> bool {
        self.step == 4 || self.step == 6
    }
    /// The Respond requests of mode 1: first for four attempts to which all respond, and in a second call for all
    /// others. It gives None if no attempt is left.
    pub fn want(&mut self) -> Option<Vec<Vec<u8>>> {
        let four = if self.ready.len() < 4 { self.ready.len() } else { 4 };
        self.wanted = match self.step {
            4 => self.ready[..four].to_vec(),
            6 => self.ready[four..].to_vec(),
            _ => return None,
        };
        if self.wanted.is_empty() {
            self.step = u8::MAX;
            return None;
        }
        self.step += 1;
        Some(self.ask(&self.bits()))
    }
    fn bits(&self) -> Vec<u8> {
        let mut bits = vec![0; self.live.len()];
        for a in 0..self.wanted.len() {
            bits[self.wanted[a]] = 1;
        }
        pack::put_codes(&bits, 1)
    }
    /// Judges the Respond values, and gives the signature of the first wanted attempt that combines, if there is one.
    pub fn responded(&mut self, c: &ClearGroup, values: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        let step = if self.step == 7 { 7 } else { 5 };
        let (mut records, mut failed) = (self.turn(c, step, values.len())?, 0);
        self.empty(&records, values);
        for m in 0..records.len() {
            let passes = records[m].respond(&c.g, self, &self.wanted, &values[m]);
            failed = self.failing(failed, records[m].l, passes);
        }
        convict(failed)?;
        self.heard()?;
        (self.records, self.step) = (records, step + 1);
        Ok(self.first_signature(&c.g, &self.wanted))
    }

    /// The attempts that had a challenge, and those to which all signers respond, once Sign has passed.
    pub fn attempts(&self) -> (u64, u64) {
        let mut made = 0;
        for m in 0..self.picks.len() {
            made += u64::from(self.picks[m].is_some());
        }
        (made, self.ready.len() as u64)
    }
    /// The signers that were silent or aborted, or else those with the most abstentions. After a session with no
    /// signature and no conviction, the coordinator leaves them out of the next session. A suspicion is no conviction.
    pub fn suspects(&self) -> Parties {
        if self.quiet != 0 { self.quiet } else { self.abstainers() }
    }
    /// The signers with the most abstentions, if one abstained.
    fn abstainers(&self) -> Parties {
        let (mut most, mut set) = (1, 0);
        for m in 0..self.records.len() {
            let count = places(&self.records[m].codes, 3).len();
            if count > most {
                (most, set) = (count, 0);
            }
            if count == most {
                set |= 1 << (self.records[m].l - 1);
            }
        }
        set
    }

    /// Two signers: the remote signer's request, from its Reveal request and the seed of the pad and the tag in the
    /// Reveal value of the signer own beside the coordinator. The value is judged first, an empty one is silence, and the first
    /// one is kept.
    pub fn pair_request(
        &mut self,
        c: &ClearGroup,
        own: Party,
        reveal_request: &[u8],
        own_value: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        if self.gid != c.g.gid || c.g.row.t != 2 || self.step != 2 || !sets::has(self.frame.s, own) {
            return Err(Abort::Refused);
        }
        self.quiet |= u16::from(own_value.is_empty()) << (own - 1);
        if self.quiet != 0 {
            return Err(Abort::Nobody);
        }
        let at = sets::place(self.frame.s, own);
        if self.records[at].clone().reveal(c, self, own_value).is_none() {
            return Err(Abort::Party(own));
        }
        if *self.local.get_or_insert((at, own_value.to_vec())) != (at, own_value.to_vec()) {
            return Err(Abort::Refused);
        }
        Ok(join(&join(reveal_request, &own_value[..48]), &own_value[own_value.len() - 32..]))
    }
    /// Two signers: the Reveal value and the Sign value in the reply of the remote signer, for revealed and signed.
    /// Both are empty if the reply is.
    pub fn split_reply(c: &ClearGroup, remote: Party, reply: &[u8]) -> Result<(Vec<u8>, Vec<u8>), Abort> {
        if reply.is_empty() {
            return Ok((Vec::new(), Vec::new()));
        }
        let mut r = Reader::new(Abort::Party(remote));
        let value = r.take(reply, halves::reveal_len(&c.g.row))?;
        Ok((value, r.rest(reply)?))
    }
}
