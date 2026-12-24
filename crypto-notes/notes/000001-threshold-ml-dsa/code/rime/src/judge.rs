//! The coordinator of the open form, which tests each message of each signer. A message that fails convicts its
//! sender: each test is an identity on values that an honest signer computed, or a bound that it tested first. A
//! conviction is sound if the channels authenticate each message and bind each reply to its request, and it convinces
//! this coordinator alone. All values here are public.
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
use crate::fips::Poly;
use crate::group::Group;
use crate::pack;
use crate::pack::Reader;
use crate::pack::join;
use crate::params::Form;
use crate::params::SIGNATURE;
use crate::session::put_highs;
use crate::session::some;
use crate::session::steer_all;
use crate::sets;
use crate::spread::Sums;
use crate::spread::short;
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
    /// The padded commitments, and after Reveal the commitments.
    highs: Vec<Poly>,
    sd: Vec<u8>,
    sig: Vec<u8>,
    codes: Vec<u8>,
    /// A response for each live attempt, which is empty where there is none.
    responses: Vec<Vec<Poly>>,
}

/// A session of the open form, from its Commit requests to a signature. An abort that names a party convicts it.
pub struct OpenSession {
    /// The key under which the session began. Each call refuses the group of another.
    gid: Digest,
    s: Parties,
    /// The calls passed since begin, or 255 where a call failed after turn and so ended the session.
    step: u8,
    /// The signers that gave no reply.
    quiet: Parties,
    records: Vec<Record>,
    ctx: Vec<u8>,
    msg: Vec<u8>,
    mu: Digest,
    ssid: Digest,
    live: Vec<usize>,
    sum: Vec<u8>,
    picks: Vec<Option<Pick>>,
}

fn convict(failed: Party) -> Result<(), Abort> {
    if failed == 0 { Ok(()) } else { Err(Abort::Party(failed)) }
}

impl Record {
    fn new(g: &Group, s: Parties, l: Party, handle: &[u8], salt: &Key) -> Self {
        let mut hd = [0; 64];
        if handle.len() == 64 {
            hd.copy_from_slice(handle);
        }
        let (cm, list, highs, sd, sig) = (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let tk = audit::token(g, l, &hd, salt, s);
        Self { l, hd, tk, cm, list, highs, sd, sig, codes: Vec::new(), responses: Vec::new() }
    }
    /// Commit: lengths are exact, and the list has the handle. It gives the next handle.
    fn commit(&mut self, g: &Group, b: &[u8]) -> Result<Vec<u8>, Abort> {
        let (mut r, count) = (Reader::new(Abort::Party(self.l)), audit::nonces(g));
        self.cm = r.take(b, 64)?;
        self.highs = pack::take(&r.take(b, g.row.part_len() * count)?, g.row.bits(), g.row.level.k * count);
        self.list = r.take(b, 128 * count)?;
        let next = r.take(b, 64)?;
        r.done(b)?;
        if audit::handle(g, &self.list) == self.hd { Ok(next) } else { Err(Abort::Party(self.l)) }
    }
    /// Whether the seed ns gives its digest, and a good nonce with commitment j.
    fn audit(&self, g: &Group, s: Parties, j: usize, ns: &[u8]) -> bool {
        let (opened, k, mut high) = (audit::nonce_seed(g, self.l, j, ns), g.row.level.k, Vec::new());
        let (y, drawn) = audit::nonce(g, g.row.at(s, self.l), j, &opened.0, &self.tk);
        put_highs(g, &y.0, &mut high);
        opened.0[..64] == self.list[128 * j..128 * j + 64]
            && drawn
            && high[..] == self.highs[k * j..k * (j + 1)]
    }
    fn audits(&self, g: &Group, s: Parties, live: &[usize], seeds: &[u8]) -> bool {
        let (audited, mut all) = (audit::others(audit::nonces(g), live), true);
        for m in 0..AUDITS {
            all &= self.audit(g, s, audited[m], &seeds[48 * m..48 * m + 48]);
        }
        all
    }
    /// Reveal: the seed gives cm, commitments lie below 1,024, the signature verifies and the audits pass. It gives
    /// the live pad.
    fn reveal(&mut self, g: &Group, x: &OpenSession, b: &[u8]) -> Result<Wiped<Vec<u8>>, Abort> {
        let (mut r, bits) = (Reader::new(Abort::Party(self.l)), g.row.bits());
        self.sd = r.take(b, 48)?;
        let seeds = r.take(b, 48 * AUDITS)?;
        self.sig = r.take(b, SIGNATURE)?;
        r.done(b)?;
        let stream = audit::commitment(g, self.l, x.s, &self.sd);
        pack::add_wrapped(-1, &pack::take(&stream.0[64..], bits, self.highs.len()), bits, &mut self.highs);
        if stream.0[..64] == self.cm[..]
            && pack::below(&self.highs, 1024)
            && audit::signed_session(g, self.l, &x.ssid, &self.sig)
            && self.audits(g, x.s, &x.live, &seeds)
        {
            return Ok(audit::live_pad(g, &stream.0, &x.live));
        }
        Err(Abort::Party(self.l))
    }
    /// Whether the seed cs gives its digest, and a coin at or above the forcing level.
    fn excused(&self, g: &Group, x: &OpenSession, j: usize, cs: &[u8]) -> bool {
        let opened = audit::coin_seed(g, self.l, j, cs);
        opened.0[..64] == self.list[128 * j + 64..128 * j + 128]
            && audit::coin(g, self.l, j, &opened.0, &x.ssid) >= g.row.places[g.row.at(x.s, self.l)].forcing
    }
    /// The tests on live attempt number m, whose outcome brings the bytes b. It keeps a response.
    fn attempt(
        &mut self,
        g: &Group,
        x: &OpenSession,
        t: &[Poly],
        m: usize,
        b: &[u8],
        sums: &mut Sums,
    ) -> bool {
        let (code, j, k) = (self.codes[m], x.live[m], g.row.level.k);
        let none = x.picks[m].is_none();
        let (mut z, mut passes) = (Vec::new(), (code != 0) ^ none);
        if let (1, Some(p)) = (code, &x.picks[m]) {
            z = audit::read_response(b);
            let res = audit::residue(g, &z, &p.c, t, &self.highs[k * j..k * (j + 1)]);
            passes = short(g.row.places[g.row.at(x.s, self.l)].v, &z, &res.0) == 1;
            sums.add(&p.c, &z, &res.0, 1);
        }
        self.responses.push(z);
        passes && (code != 2 || self.excused(g, x, j, b))
    }
    /// Sign: outcomes are 0 exactly where there is no pick, responses are short, excuses open, and Spread holds.
    fn sign(&mut self, g: &Group, x: &OpenSession, b: &[u8]) -> Result<(), Abort> {
        let (mut r, level) = (Reader::new(Abort::Party(self.l)), &g.row.level);
        self.codes = r.codes(b, 2, g.row.attempts)?;
        let given = r.take(b, place(g, &self.codes, self.codes.len()))?;
        r.done(b)?;
        let (t, mut sums, mut all) = (audit::share_image(g, self.l, x.s), Sums::new(level), true);
        for m in 0..self.codes.len() {
            let bytes = &given[place(g, &self.codes, m)..place(g, &self.codes, m + 1)];
            all &= self.attempt(g, x, &t, m, bytes, &mut sums);
        }
        convict(sets::first(0, self.l, all && sums.holds(level, g.row.places[g.row.at(x.s, self.l)].v)))
    }
    fn abstentions(&self) -> usize {
        let mut count = 0;
        for m in 0..self.codes.len() {
            count += usize::from(self.codes[m] == 3);
        }
        count
    }
}
/// Bytes that the first m outcomes bring.
fn place(g: &Group, codes: &[u8], m: usize) -> usize {
    let mut at = 0;
    for a in 0..m {
        at += usize::from(codes[a] == 1) * 640 * g.row.level.l + usize::from(codes[a] == 2) * 48;
    }
    at
}

/// The signers whose values are empty.
fn empty(records: &[Record], values: &[Vec<u8>]) -> Parties {
    let mut out = 0;
    for m in 0..records.len() {
        if values[m].is_empty() {
            out |= 1 << (records[m].l - 1);
        }
    }
    out
}

impl OpenSession {
    /// A session of the signer set s, on the handles that its signers offered, in order, with a fresh salt for each.
    /// It gives the Commit request of each signer, or Abort::Nobody if a handle is empty, whose signer is the suspect.
    pub fn begin(
        g: &Group,
        s: Parties,
        handles: &[Vec<u8>],
        salts: &[Key],
    ) -> Result<(Self, Vec<Vec<u8>>), Abort> {
        let (signers, t) = (sets::members(s), usize::from(g.row.t));
        let inside = signers.len() == t && sets::place(s, g.row.n + 1) == t;
        if g.row.form() != Form::Open || !inside || handles.len() != t || salts.len() != t {
            return Err(Abort::Refused);
        }
        let (mut records, mut requests, mut failed, mut heard) = (Vec::new(), Vec::new(), 0, true);
        for m in 0..t {
            heard &= !handles[m].is_empty();
            failed = sets::first(failed, signers[m], handles[m].len() == 64 || handles[m].is_empty());
            records.push(Record::new(g, s, signers[m], &handles[m], &salts[m]));
            requests.push(join(&join(&handles[m], &salts[m]), &s.to_le_bytes()));
        }
        convict(failed)?;
        if !heard {
            return Err(Abort::Nobody);
        }
        let (ctx, msg, live, sum, picks) = (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
        Ok((
            Self {
                gid: g.gid,
                s,
                step: 0,
                quiet: 0,
                records,
                ctx,
                msg,
                mu: [0; 64],
                ssid: [0; 64],
                live,
                sum,
                picks,
            },
            requests,
        ))
    }
    /// Refuses a call out of turn, or with another count of values than there are signers. It takes the records out,
    /// so that a call that fails after this test ends the session.
    fn turn(&mut self, g: &Group, step: u8, count: usize) -> Result<Vec<Record>, Abort> {
        if self.gid != g.gid || self.step != step || count != self.records.len() {
            return Err(Abort::Refused);
        }
        self.step = u8::MAX;
        Ok(core::mem::take(&mut self.records))
    }
    /// The same for a call on values, of which empty ones count as silence.
    fn turn_on(&mut self, g: &Group, step: u8, values: &[Vec<u8>]) -> Result<Vec<Record>, Abort> {
        let records = self.turn(g, step, values.len())?;
        self.quiet |= empty(&records, values);
        Ok(records)
    }

    /// Notes signers that were silent or aborted at the last request. The next call passes over their values, which may
    /// be empty, judges the others, and ends the session with Abort::Nobody if it convicts nobody. After silence at
    /// Commit the next handles are not given, so the other signers make a new Offer.
    pub fn silent(&mut self, signers: Parties) {
        self.quiet |= signers & self.s;
    }
    /// j if it is the first whose value fails, among the signers that replied.
    fn failing(&self, failed: Party, j: Party, passes: bool) -> Party {
        sets::first(failed, j, passes || sets::has(self.quiet, j))
    }
    fn judge(&self, failed: Party) -> Result<(), Abort> {
        convict(failed)?;
        if self.quiet == 0 { Ok(()) } else { Err(Abort::Nobody) }
    }

    /// Judges the Commit values, and gives each signer's next handle.
    pub fn committed(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let (mut records, mut next, mut failed) = (self.turn_on(g, 0, values)?, Vec::new(), 0);
        for m in 0..records.len() {
            match records[m].commit(g, &values[m]) {
                Ok(hd) => next.push(hd),
                Err(_) => failed = self.failing(failed, records[m].l, false),
            }
        }
        self.judge(failed)?;
        (self.records, self.step) = (records, 1);
        Ok(next)
    }

    /// The live parts of the sum of all padded commitments.
    fn live_sum(&self, g: &Group, records: &[Record]) -> Vec<u8> {
        let (k, bits) = (g.row.level.k, g.row.bits());
        let (mut all, mut out) = (zeros(k * audit::nonces(g)), Vec::new());
        for m in 0..records.len() {
            pack::add_wrapped(1, &records[m].highs, bits, &mut all);
        }
        for m in 0..self.live.len() {
            pack::put(&mut out, &all[k * self.live[m]..k * (self.live[m] + 1)], bits);
        }
        out
    }
    /// The Reveal request of each signer, for a context of at most 255 bytes. The 32 fresh bytes aud, drawn once all
    /// commitments and the message are in, select the audits.
    pub fn reveal(&mut self, g: &Group, ctx: &[u8], msg: &[u8], aud: &Key) -> Result<Vec<Vec<u8>>, Abort> {
        if ctx.len() > 255 {
            return Err(Abort::Refused);
        }
        let (records, mut cms, mut out) = (self.turn(g, 1, self.records.len())?, Vec::new(), Vec::new());
        for m in 0..records.len() {
            cms.extend_from_slice(&records[m].cm);
        }
        self.live = audit::live(g, aud);
        self.sum = self.live_sum(g, &records);
        (self.ctx, self.msg, self.mu) = (ctx.to_vec(), msg.to_vec(), g.mu(ctx, msg));
        self.ssid = audit::session_id(g, &self.mu, self.s, aud, &cms, &self.sum);
        let mut body = join(&join(aud, &cms), &self.sum);
        body.push(ctx.len() as u8);
        body.extend_from_slice(&join(ctx, msg));
        for m in 0..records.len() {
            out.push(join(&records[m].hd, &body));
        }
        (self.records, self.step) = (records, 2);
        Ok(out)
    }

    /// Bytes of a Reveal value, with which the peer's reply begins in the order for two signers.
    const REVEAL_LEN: usize = 48 * (1 + AUDITS) + SIGNATURE;
    /// Two signers: the Reveal value and the Sign value in the reply of the peer, for revealed and signed. Both are
    /// empty if the reply is.
    pub fn split_reply(peer: Party, reply: &[u8]) -> Result<(Vec<u8>, Vec<u8>), Abort> {
        if reply.is_empty() {
            return Ok((Vec::new(), Vec::new()));
        }
        let mut r = Reader::new(Abort::Party(peer));
        let value = r.take(reply, Self::REVEAL_LEN)?;
        Ok((value, r.rest(reply)?))
    }
    /// Two signers: the peer's request, from its Reveal request and the Reveal value of the signer own beside the
    /// coordinator, less the audited seeds. The value is judged first, unless it is empty.
    pub(crate) fn pair_request(
        &self,
        g: &Group,
        own: Party,
        reveal_request: &[u8],
        own_value: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        if self.gid != g.gid || g.row.t != 2 || self.step != 2 || !sets::has(self.s, own) {
            return Err(Abort::Refused);
        }
        if self.quiet != 0 || own_value.is_empty() {
            return Err(Abort::Nobody);
        }
        self.records[sets::place(self.s, own)].clone().reveal(g, self, own_value)?;
        Ok(join(&join(reveal_request, &own_value[..48]), &own_value[48 * (1 + AUDITS)..]))
    }

    /// The Sign request of signer number m: its handle, all seeds of pads and the others' signatures.
    fn sign_request(&self, m: usize) -> Vec<u8> {
        let (mut out, mut sigs) = (self.records[m].hd.to_vec(), Vec::new());
        for a in 0..self.records.len() {
            out.extend_from_slice(&self.records[a].sd);
            if a != m {
                sigs.extend_from_slice(&self.records[a].sig);
            }
        }
        join(&out, &sigs)
    }
    /// Judges the Reveal values, steers each live attempt, and gives the Sign requests.
    pub fn revealed(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let (mut records, mut pads, mut failed) = (self.turn_on(g, 2, values)?, Vec::new(), 0);
        for m in 0..records.len() {
            match records[m].reveal(g, self, &values[m]) {
                Ok(pad) => pads.push(pad),
                Err(_) => failed = self.failing(failed, records[m].l, false),
            }
        }
        self.judge(failed)?;
        self.picks = steer_all(g, &self.mu, &self.sum, &pads);
        if !some(&self.picks) {
            return Err(Abort::Nobody);
        }
        (self.records, self.step) = (records, 3);
        let mut out = Vec::new();
        for m in 0..values.len() {
            out.push(self.sign_request(m));
        }
        Ok(out)
    }

    /// The signature of live attempt number m, if all signers responded and it combines.
    fn combine(&self, g: &Group, m: usize) -> Option<Vec<u8>> {
        let mut z = zeros(g.row.level.l);
        for a in 0..self.records.len() {
            add_mod(1, &self.records[a].responses[m], &mut z);
        }
        match &self.picks[m] {
            Some(p) if self.answered(m) => {
                add_mod(1, &steer::offset(&g.row.level, p.shift), &mut z);
                signature(g, p, &z, &self.ctx, &self.msg)
            }
            _ => None,
        }
    }
    /// Judges the Sign values, and gives the signature of the first attempt that combines, if there is one.
    pub fn signed(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        let (mut records, mut failed, mut sig) = (self.turn_on(g, 3, values)?, 0, None);
        for m in 0..records.len() {
            let passes = records[m].sign(g, self, &values[m]).is_ok();
            failed = self.failing(failed, records[m].l, passes);
        }
        self.judge(failed)?;
        (self.records, self.step) = (records, 4);
        for m in 0..self.live.len() {
            if sig.is_none() {
                sig = self.combine(g, m);
            }
        }
        Ok(sig)
    }

    /// Whether all signers responded at live attempt number m.
    fn answered(&self, m: usize) -> bool {
        let mut all = true;
        for a in 0..self.records.len() {
            all &= self.records[a].codes[m] == 1;
        }
        all
    }
    /// The attempts that had a challenge, and those to which all signers responded, once Sign has passed.
    pub fn attempts(&self) -> (u64, u64) {
        let (mut made, mut passed) = (0, 0);
        for m in 0..self.picks.len() {
            made += u64::from(self.picks[m].is_some());
            passed += u64::from(self.step == 4 && self.answered(m));
        }
        (made, passed)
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
            let count = self.records[m].abstentions();
            if count > most {
                (most, set) = (count, 0);
            }
            if count == most {
                set |= 1 << (self.records[m].l - 1);
            }
        }
        set
    }
}

#[cfg(test)]
mod tests;
