//! A party's steps in a signing session, in the masked form and with accept bits first. Each step takes the state that
//! the step before it left and uses it up, whatever the result, so that no state serves twice.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::accept;
use crate::arith::Pair;
use crate::arith::image;
use crate::arith::respond;
use crate::arith::scale;
use crate::arith::times;
use crate::arith::zeros;
use crate::fips::Poly;
use crate::fips::Q;
use crate::fips::inverse;
use crate::frame::NONCE;
use crate::frame::TAG;
use crate::frame::coins;
use crate::frame::h;
use crate::frame::pair_number;
use crate::gate::GATE;
use crate::gate::PASS;
use crate::group::Group;
use crate::hash::f;
use crate::pack;
use crate::pack::Reader;
use crate::pack::add_wrapped;
use crate::params::Form;
use crate::params::Row;
use crate::sample::add_mask;
use crate::sample::gaussian;
use crate::sets;
use crate::share::Share;
use crate::share::recover;
use crate::steer;
use crate::steer::Pick;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::same;
use crate::wipe::xor;
use zeroize::Zeroize;

/// A party that holds a share of a key.
pub struct Signer {
    pub(crate) g: Group,
    pub(crate) share: Share,
    /// The party's seed, which repair reads.
    pub(crate) seed: Wiped<Key>,
    /// The mac of the box that it opened, on which a helper of a repair tests its seeds.
    pub(crate) mac: Digest,
}

/// The key and the party that a state belongs to. Each step refuses a state of another key or party, since a host may
/// hold states of several keys.
#[derive(Clone, Copy)]
pub(crate) struct Owner {
    gid: Digest,
    i: Party,
}
/// The handle of a party's next state, which the coordinator names in its next request.
pub struct Offer {
    pub(crate) hd: Digest,
    pub(crate) owner: Owner,
}
/// A Commit request. In a bound session it also lists the signer set and the handles of all its members.
pub(crate) struct CommitRequest {
    pub(crate) hd: Digest,
    pub(crate) salt: Key,
    pub(crate) bound: bool,
    pub(crate) s: Parties,
    pub(crate) handles: Vec<u8>,
}
/// The state after Commit: the nonces and the seed of the pad.
pub struct Committed {
    pub(crate) owner: Owner,
    pub(crate) hd: Digest,
    /// The signer set and the handles of all its members, in a bound session; else 0 and nothing.
    pub(crate) s: Parties,
    pub(crate) handles: Vec<u8>,
    pub(crate) tk: Digest,
    pub(crate) nonces: Vec<Wiped<Pair>>,
    pub(crate) sd: Wiped<[u8; 48]>,
    pub(crate) cm: Digest,
}
/// A Reveal request that has passed its tests, with the state that it names, for the application to approve. Reveal
/// consumes it; dropping it, as on a refusal, uses the state up.
pub struct Pending {
    c: Committed,
    signers: Parties,
    cms: Vec<u8>,
    sum: Vec<u8>,
    ctx: Vec<u8>,
    msg: Vec<u8>,
}
impl Pending {
    /// The signer set.
    pub fn signers(&self) -> Parties {
        self.signers
    }
    /// The context string.
    pub fn ctx(&self) -> &[u8] {
        &self.ctx
    }
    /// The message.
    pub fn msg(&self) -> &[u8] {
        &self.msg
    }
}
/// The state after Reveal.
pub struct Revealed {
    pub(crate) c: Committed,
    pub(crate) s: Parties,
    pub(crate) mu: Digest,
    ssid: Digest,
    pub(crate) cms: Vec<u8>,
    pub(crate) sum: Vec<u8>,
}
/// The state after the accept bits, where they go first.
pub struct Flagged {
    pub(crate) owner: Owner,
    pub(crate) hd: Digest,
    pub(crate) s: Parties,
    pub(crate) lb: Digest,
    pub(crate) nonces: Vec<Wiped<Pair>>,
    pub(crate) picks: Vec<Option<Pick>>,
    pub(crate) bits: Vec<u8>,
}

/// The high part of a value mod q: its cell among 1,024, or its top ten bits in the open form.
pub(crate) fn high(row: &Row, w: i32) -> i32 {
    if row.form() == Form::Open { w >> 13 } else { (w + (w >> 10)) >> 13 }
}
fn high_poly(row: &Row, p: &mut Poly) {
    for i in 0..256 {
        p[i] = high(row, p[i]);
    }
}
fn high_all(row: &Row, w: &mut [Poly]) {
    for l in 0..w.len() {
        high_poly(row, &mut w[l]);
    }
}
/// Appends the high parts of the image of a nonce, which is secret until Reveal.
pub(crate) fn put_highs(g: &Group, x: &Pair, out: &mut Vec<Poly>) {
    let mut w = image(&g.a, x);
    #[cfg(test)]
    crate::wipe::noted::polys(&w.0);
    high_all(&g.row, &mut w.0);
    #[cfg(test)]
    crate::wipe::noted::polys(&w.0);
    out.extend_from_slice(&w.0);
}
/// The commitment digest cm, then the pad, from party j's seed sd.
pub(crate) fn opened(g: &Group, j: Party, sd: &[u8]) -> Wiped<Vec<u8>> {
    let row = &g.row;
    h(row, b"commit").part(&g.gid).word(j).part(sd).stream(64 + row.part_len() * row.attempts)
}
/// Takes off x the part of each pad that starts at place at.
fn unpad(pads: &[Wiped<Vec<u8>>], at: usize, len: usize, bits: u32, x: &mut [Poly]) {
    for m in 0..pads.len() {
        let pad = pack::take(&pads[m].0[at..at + len], bits, x.len());
        add_wrapped(-1, &pad, bits, x);
    }
}
/// A sum x of high parts, mapped back near the sum of the values.
fn open_value(row: &Row, x: i32) -> i32 {
    let v = 2 * u64::from(x as u32) + u64::from(row.t);
    let w = if row.form() == Form::Open { v << 12 } else { (v * Q as u64) >> 11 };
    (w % Q as u64) as i32
}
fn open_poly(row: &Row, p: &mut Poly) {
    for i in 0..256 {
        p[i] = open_value(row, p[i]);
    }
}
fn open_all(row: &Row, x: &mut [Poly]) {
    for l in 0..x.len() {
        open_poly(row, &mut x[l]);
    }
}
/// The opened sum of attempt k: the sum of the high parts mod 2^B, mapped back near the summed image.
pub(crate) fn opened_sum(g: &Group, sum: &[u8], pads: &[Wiped<Vec<u8>>], k: usize) -> Vec<Poly> {
    let (len, bits) = (g.row.part_len(), g.row.bits());
    let mut x = pack::take(&sum[len * k..len * (k + 1)], bits, g.row.level.k);
    unpad(pads, 64 + len * k, len, bits, &mut x);
    open_all(&g.row, &mut x);
    x
}
/// The pick of attempt k.
fn steer_one(g: &Group, mu: &Digest, sum: &[u8], pads: &[Wiped<Vec<u8>>], k: usize) -> Option<Pick> {
    let w = opened_sum(g, sum, pads, k);
    steer::steer(&g.row.level, &g.steer, g.row.hidden, g.row.filter, 8, mu, &w)
}
fn steer_first(
    g: &Group,
    mu: &Digest,
    sum: &[u8],
    pads: &[Wiped<Vec<u8>>],
    count: usize,
) -> Vec<Option<Pick>> {
    let mut out = Vec::new();
    for k in 0..count {
        out.push(steer_one(g, mu, sum, pads, k));
    }
    out
}
/// The pick of each attempt, from the message hash, the sum and the pads of all signers.
pub(crate) fn steer_all(g: &Group, mu: &Digest, sum: &[u8], pads: &[Wiped<Vec<u8>>]) -> Vec<Option<Pick>> {
    steer_first(g, mu, sum, pads, g.row.attempts)
}
/// Whether some attempt has a pick.
pub(crate) fn some(picks: &[Option<Pick>]) -> bool {
    let mut any = false;
    for k in 0..picks.len() {
        any |= picks[k].is_some();
    }
    any
}
/// Appends the commitment hash of a pick, or len zeros.
fn put_hash(p: &Option<Pick>, len: usize, out: &mut Vec<u8>) {
    match p {
        Some(p) => out.extend_from_slice(&p.ctilde),
        None => out.extend_from_slice(&vec![0; len]),
    }
}
fn hashes(picks: &[Option<Pick>], len: usize) -> Vec<u8> {
    let mut all = Vec::new();
    for k in 0..picks.len() {
        put_hash(&picks[k], len, &mut all);
    }
    all
}
/// The label of a session's challenges, which the coins and masks read.
pub(crate) fn challenges(g: &Group, ssid: &Digest, picks: &[Option<Pick>]) -> Digest {
    h(&g.row, b"challenges").part(ssid).part(&hashes(picks, g.row.level.hash)).public()
}

/// The signer set and the handles that end the Commit request of a bound session.
fn read_listed(t: u16, r: &mut Reader, request: &[u8]) -> Result<(Parties, Vec<u8>), Abort> {
    let s = r.word(request)?;
    let handles = r.take(request, 64 * usize::from(t))?;
    r.done(request)?;
    Ok((s, handles))
}
pub(crate) fn read_commit(t: u16, request: &[u8]) -> Result<CommitRequest, Abort> {
    let mut r = Reader::new(Abort::Malformed);
    let hd: Digest = r.array(request)?;
    let salt: Key = r.array(request)?;
    if request.len() == 96 {
        return Ok(CommitRequest { hd, salt, bound: false, s: 0, handles: Vec::new() });
    }
    let (s, handles) = read_listed(t, &mut r, request)?;
    Ok(CommitRequest { hd, salt, bound: true, s, handles })
}
/// The handle that a Reveal request names, and its other parts beside the state c.
fn read_pending(row: &Row, c: Committed, request: &[u8]) -> Result<(Digest, Pending), Abort> {
    let mut r = Reader::new(Abort::Malformed);
    let hd: Digest = r.array(request)?;
    let signers = r.word(request)?;
    let cms = r.take(request, 64 * usize::from(row.t))?;
    let sum = r.take(request, row.part_len() * row.attempts)?;
    let len = r.byte(request)?;
    let ctx = r.take(request, usize::from(len))?;
    let msg = r.rest(request)?;
    Ok((hd, Pending { c, signers, cms, sum, ctx, msg }))
}
/// The seeds of a Sign request, among them the own one, which the order for two signers has not sent yet.
type Seeds = Wiped<Vec<u8>>;
/// The handle, the seeds and the tags of a Sign request.
fn read_sign(seeds: usize, tags: usize, request: &[u8]) -> Result<(Digest, Seeds, Vec<u8>), Abort> {
    let mut r = Reader::new(Abort::Malformed);
    let hd: Digest = r.array(request)?;
    let sds = Wiped::new(r.take(request, 48 * seeds)?);
    let listed = r.take(request, 32 * tags)?;
    r.done(request)?;
    Ok((hd, sds, listed))
}
/// The handle and the list of wanted attempts of a Respond request.
fn read_respond(attempts: usize, request: &[u8]) -> Result<(Digest, Vec<u8>), Abort> {
    let mut r = Reader::new(Abort::Malformed);
    let hd: Digest = r.array(request)?;
    let want = r.codes(request, 1, attempts)?;
    r.done(request)?;
    Ok((hd, want))
}
/// The stream that each member's seed gives, and the first member whose seed does not open its digest, or 0.
fn open_seeds(g: &Group, members: &[Party], sds: &[u8], cms: &[u8]) -> (Vec<Wiped<Vec<u8>>>, Party) {
    let (mut pads, mut bad) = (Vec::new(), 0);
    for m in 0..members.len() {
        let stream = opened(g, members[m], &sds[48 * m..48 * m + 48]);
        let opens = same(&stream.0[..64], &cms[64 * m..64 * m + 64]);
        if (bad == 0) & !opens {
            bad = members[m];
        }
        pads.push(stream);
    }
    (pads, bad)
}
/// The refusal of a seed that does not open. The coordinator tests a plain seed before it relays it. In a bound session
/// the false value can be a co-signer's gate.
fn unopened(plain: bool) -> Abort {
    if plain { Abort::Coordinator } else { Abort::Nobody }
}
/// The number of bits that are set.
fn ones(bits: &[u8]) -> usize {
    let mut count = 0;
    for k in 0..bits.len() {
        count += usize::from(bits[k]);
    }
    count
}
/// The bits that both lists set.
fn both(want: &[u8], bits: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    for k in 0..want.len() {
        out.push(want[k] & bits[k]);
    }
    out
}

/// The pads are public once each seed has opened its digest and each tag holds.
fn open_pads(pads: &[Wiped<Vec<u8>>]) {
    for m in 0..pads.len() {
        ct::open_slice(&pads[m].0);
    }
}

/// Whether the request names the signer set, context and message that the application approved.
pub(crate) fn approves(signers: Parties, ctx: &[u8], msg: &[u8], s: Parties, c: &[u8], m: &[u8]) -> bool {
    (signers == s) & crate::wipe::same(ctx, c) & crate::wipe::same(msg, m)
}

impl Signer {
    /// The party of a seed, from recovery data that hold the trusted description.
    pub fn recover(seed: &Key, description: &[u8], data: &[u8]) -> Result<Self, Abort> {
        ct::wiped!(crate::wipe::DEEP, {
            crate::group::holds(description, data)?;
            let (g, share, mac) = recover(seed, data)?;
            Ok(Self { g, share, seed: cut(seed, 0), mac })
        })
    }
    /// The group of the key.
    pub fn group(&self) -> &Group {
        &self.g
    }
    /// This party's number.
    pub fn party(&self) -> Party {
        self.share.i
    }
    /// The key and party of this signer's states.
    pub(crate) fn owner(&self) -> Owner {
        Owner { gid: self.g.gid, i: self.share.i }
    }
    /// Whether a state belongs to this signer's key and party.
    pub(crate) fn owns(&self, o: &Owner) -> bool {
        same(&o.gid, &self.g.gid) & (o.i == self.share.i)
    }
    /// Whether an approval names this signer's key, and the state belongs to it.
    pub(crate) fn serves(&self, gid: &Digest, o: &Owner) -> bool {
        same(gid, &self.g.gid) & self.owns(o)
    }
    /// A first handle, from 48 fresh bytes.
    pub fn offer(&self, fresh: &[u8; 48]) -> (Offer, Vec<u8>) {
        ct::wiped!(crate::wipe::SMALL, {
            let hd = h(&self.g.row, b"handle").part(fresh).public();
            (Offer { hd, owner: self.owner() }, hd.to_vec())
        })
    }

    /// Whether the request, if its session is bound, names a signer set that holds the party and lists its handle.
    fn listed(&self, q: &CommitRequest) -> bool {
        if !q.bound {
            return true;
        }
        let at = 64 * sets::place(q.s, self.share.i);
        sets::quorum(self.g.row.t, self.g.row.n, q.s, self.share.i) && same(&q.handles[at..at + 64], &q.hd)
    }
    /// Whether a Commit request fits the offer, the key and the form.
    fn fits(&self, o: &Offer, q: &CommitRequest) -> bool {
        let form = self.g.row.form();
        let masked = ((form == Form::Masked) | (form == Form::Flags)) & !self.g.row.suite.shaped();
        self.takes(o, q) & masked
    }
    /// Whether a Commit request fits the offer and the key.
    pub(crate) fn takes(&self, o: &Offer, q: &CommitRequest) -> bool {
        same(&q.hd, &o.hd) & self.owns(&o.owner) & self.listed(q) & (self.g.row.bound == q.bound)
    }
    /// The token, from which all values of a commitment follow.
    pub(crate) fn commit_token(&self, q: &CommitRequest, fresh: &[u8; 48]) -> Digest {
        let token = h(&self.g.row, b"token").part(&self.g.gid).word(self.share.i).part(&q.hd).part(&q.salt);
        if q.bound { token.word(q.s).part(&q.handles).part(fresh).public() } else { token.public() }
    }
    /// The nonce of attempt k and whether its draw is good. It appends the high parts of its image.
    #[inline(never)]
    fn nonce(&self, tk: &Digest, k: usize, highs: &mut Vec<Poly>) -> (Wiped<Pair>, bool) {
        let label: Digest = h(&self.g.row, b"nonce").part(tk).word(k as u16).public();
        let (x, good) = gaussian(&self.g.row.level, &self.g.nonce[0], &self.share.key.0, NONCE, &label);
        put_highs(&self.g, &x.0, highs);
        (x, good)
    }
    fn nonces(&self, tk: &Digest, count: usize, highs: &mut Vec<Poly>) -> (Vec<Wiped<Pair>>, bool) {
        let (mut all, mut good) = (Vec::new(), true);
        for k in 0..count {
            let (x, drawn) = self.nonce(tk, k, highs);
            good &= drawn;
            all.push(x);
        }
        (all, good)
    }
    /// The digest cm of the seed sd, and the bytes of cm and of the high parts under the pad.
    #[inline(never)]
    pub(crate) fn padded(&self, sd: &[u8], highs: &[Poly]) -> (Digest, Vec<u8>) {
        let bits = self.g.row.bits();
        let stream = opened(&self.g, self.share.i, sd);
        let mut sw = Wiped::new(pack::take(&stream.0[64..], bits, highs.len()));
        add_wrapped(1, highs, bits, &mut sw.0);
        let mut cm = [0; 64];
        cm.copy_from_slice(&stream.0[..64]);
        let mut out = cm.to_vec();
        pack::put(&mut out, &sw.0, bits);
        (cm, out)
    }

    /// Commit, ahead of the message: the nonces of K attempts, and their high parts under a pad. It gives the state,
    /// the next handle, from 48 fresh bytes, and the message cm, sw, next handle.
    pub fn commit(
        &self,
        o: Offer,
        request: &[u8],
        fresh: &[u8; 48],
    ) -> Result<(Committed, Offer, Vec<u8>), Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let q = read_commit(self.g.row.t, request)?;
            if !self.fits(&o, &q) {
                return Err(Abort::Refused);
            }
            let (tk, count) = (self.commit_token(&q, fresh), self.g.row.attempts);
            let mut highs = Wiped::new(Vec::with_capacity(self.g.row.level.k * count));
            let (nonces, good) = self.nonces(&tk, count, &mut highs.0);
            if !ct::open(good) {
                return Err(Abort::Nobody);
            }
            let sd = cut::<48>(&f(&self.share.key.0, TAG, 2, 1, &tk).0[0], 0);
            let (cm, mut out) = self.padded(&sd.0[..], &highs.0);
            let (next, hd) = self.offer(fresh);
            out.extend_from_slice(&hd);
            Ok((
                Committed { owner: o.owner, hd: q.hd, s: q.s, handles: q.handles, tk, nonces, sd, cm },
                next,
                out,
            ))
        })
    }

    /// Whether a request with the handle hd and these signers names the state c.
    fn names(&self, c: &Committed, hd: &Digest, signers: Parties) -> bool {
        same(hd, &c.hd) & self.owns(&c.owner) & (c.handles.is_empty() | (signers == c.s))
    }
    /// Reads a Reveal request for a state, and runs the tests that come before the approval: the request names a
    /// signer set that holds the party and this state (V12), and lists the party's own commitment (V13). The state is
    /// used up whatever the result.
    pub fn read_reveal(&self, c: Committed, request: &[u8]) -> Result<Pending, Abort> {
        let (hd, q) = read_pending(&self.g.row, c, request)?;
        if !sets::quorum(self.g.row.t, self.g.row.n, q.signers, self.share.i) {
            return Err(Abort::Malformed);
        }
        if !self.names(&q.c, &hd, q.signers) {
            return Err(Abort::Refused);
        }
        let at = 64 * sets::place(q.signers, self.share.i);
        if same(&q.cms[at..at + 64], &q.c.cm) { Ok(q) } else { Err(Abort::Coordinator) }
    }

    /// The name of a session.
    fn session_id(&self, q: &Pending, mu: &Digest) -> Digest {
        let frame =
            h(&self.g.row, b"session").part(&self.g.gid).part(mu).word(q.signers).part(&q.cms).part(&q.sum);
        if q.c.handles.is_empty() { frame.public() } else { frame.part(&q.c.handles).public() }
    }
    /// Adds to the seed the gate that each other signer gives party i on this session.
    fn add_gates(&self, i: Party, others: &[Party], ssid: &Digest, sd: &mut [u8]) {
        for m in 0..others.len() {
            xor(sd, &self.pass(others[m], i, ssid).0[PASS - GATE..]);
        }
    }
    /// Appends the tag and the gate that party i gives each other signer.
    fn put_passes(&self, i: Party, others: &[Party], ssid: &Digest, out: &mut Vec<u8>) {
        for m in 0..others.len() {
            out.extend_from_slice(&self.pass(i, others[m], ssid).0[..]);
        }
    }
    /// Turns the seed into the Reveal value of a bound session. The seed moves to a vector with the whole room.
    fn gate(&self, signers: Parties, ssid: &Digest, value: &mut Vec<u8>) {
        let others = sets::others_in(signers, self.share.i);
        let mut out = Vec::with_capacity(GATE + PASS * others.len());
        out.extend_from_slice(value);
        value.zeroize();
        self.add_gates(self.share.i, &others, ssid, &mut out);
        self.put_passes(self.share.i, &others, ssid, &mut out);
        *value = out;
    }
    /// Reveal, on the key, signers, context and message that the application approved (V14). The key must be this
    /// signer's, and the request must carry the rest. It gives the state and the seed of the pad. In a bound session
    /// the seed lies under the co-signers' gates, and a tag and a gate for each of them follow.
    pub fn reveal(
        &self,
        q: Pending,
        gid: &Digest,
        signers: Parties,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<(Revealed, Vec<u8>), Abort> {
        ct::wiped!(crate::wipe::STEP, {
            if !self.serves(gid, &q.c.owner) || !approves(signers, ctx, msg, q.signers, &q.ctx, &q.msg) {
                return Err(Abort::Refused);
            }
            let mu = self.g.mu(&q.ctx, &q.msg);
            let ssid = self.session_id(&q, &mu);
            let mut value = q.c.sd.0.to_vec();
            if !q.c.handles.is_empty() {
                self.gate(q.signers, &ssid, &mut value);
            }
            ct::open_slice(&value);
            Ok((Revealed { c: q.c, s: q.signers, mu, ssid, cms: q.cms, sum: q.sum }, value))
        })
    }

    /// The handle of a state after Reveal.
    pub(crate) fn handle(&self, r: &Revealed) -> Digest {
        r.c.hd
    }

    /// The tag and the gate that party from gives party to on a session, under their pair key.
    #[inline(never)]
    fn pass(&self, from: Party, to: Party, ssid: &Digest) -> Wiped<[u8; PASS]> {
        let other = if from == self.share.i { to } else { from };
        cut(&f(self.share.pair(other), TAG, u32::from(from), 1, ssid).0[0], 0)
    }
    /// The first other signer whose tag for party i fails, or 0.
    fn untagged(&self, i: Party, others: &[Party], listed: &[u8], ssid: &Digest) -> Party {
        let mut bad = 0;
        for m in 0..others.len() {
            let holds = same(&listed[32 * m..32 * m + 32], &self.pass(others[m], i, ssid).0[..32]);
            if (bad == 0) & !holds {
                bad = others[m];
            }
        }
        bad
    }
    /// The co-signers whose tags a Sign request must list: all in a bound session, and else none.
    fn taggers(&self, r: &Revealed) -> Vec<Party> {
        if r.c.handles.is_empty() { Vec::new() } else { sets::others_in(r.s, self.share.i) }
    }
    /// The pads of all signers, if each seed opens its digest (V15), and in a bound session each co-signer's tag holds
    /// (V18). The request is read whole before any test. The coordinator cannot test a tag, so a false one names nobody.
    fn pads(&self, r: &Revealed, request: &[u8]) -> Result<Vec<Wiped<Vec<u8>>>, Abort> {
        let (members, others) = (sets::members(r.s), self.taggers(r));
        let (hd, sds, listed) = read_sign(members.len(), others.len(), request)?;
        if !(same(&hd, &r.c.hd) & self.owns(&r.c.owner)) {
            return Err(Abort::Refused);
        }
        let (pads, bad) = open_seeds(&self.g, &members, &sds.0, &r.cms);
        if bad != 0 {
            return Err(unopened(r.c.handles.is_empty()));
        }
        if self.untagged(self.share.i, &others, &listed, &r.ssid) == 0 {
            Ok(pads)
        } else {
            Err(Abort::Nobody)
        }
    }
    /// The picks and the label of the challenges, if some attempt has a pick.
    pub(crate) fn steer(&self, r: &Revealed, request: &[u8]) -> Result<(Vec<Option<Pick>>, Digest), Abort> {
        let pads = self.pads(r, request)?;
        open_pads(&pads);
        let picks = steer_all(&self.g, &r.mu, &r.sum, &pads);
        if !some(&picks) {
            return Err(Abort::Refused);
        }
        let lb = challenges(&self.g, &r.ssid, &picks);
        Ok((picks, lb))
    }
    /// The accept bit of attempt k: the rejection test on the integer share, or on what the estimates leave (V16).
    #[inline(never)]
    pub(crate) fn accept(&self, rest: &Pair, tk: &Digest, lb: &Digest, k: usize, p: &Pick, y: &Pair) -> u8 {
        let (g, row) = (&self.g, &self.g.row);
        let w = times(&row.level, &p.c, rest);
        let e = accept::exponent(row.d, row.places[0].ln_m, y, &w.0, accept::energy(&w.0));
        let label: Digest = h(row, b"coin").part(tk).part(lb).word(k as u16).public();
        let words = coins(&self.share.key.0, &label, 64);
        let mut u = Wiped::new([0u64; 64]);
        u.0.copy_from_slice(&words.0);
        u8::from(accept::accept(&g.trials[0], e, &u.0))
    }
    /// The accept bit of attempt k, which is 0 if it has no pick.
    fn bit(&self, rest: &Pair, r: &Revealed, lb: &Digest, k: usize, p: &Option<Pick>) -> u8 {
        match p {
            Some(p) => self.accept(rest, &r.c.tk, lb, k, p, &r.c.nonces[k].0),
            None => 0,
        }
    }
    fn all_bits(&self, rest: &Pair, r: &Revealed, lb: &Digest, picks: &[Option<Pick>]) -> Vec<u8> {
        let mut bits = Vec::new();
        for k in 0..picks.len() {
            bits.push(self.bit(rest, r, lb, k, &picks[k]));
        }
        bits
    }
    /// The accept bits of all attempts, which are public from here on.
    fn bits(&self, r: &Revealed, lb: &Digest, picks: &[Option<Pick>]) -> Vec<u8> {
        let rest = self.share.rest(&self.g.row, r.s);
        let bits = self.all_bits(&rest.0, r, lb, picks);
        ct::open_slice(&bits);
        bits
    }
    /// Adds the mask of this party and j, with its sign, if j is another signer.
    fn mask_with(&self, s: Parties, j: Party, label: &Digest, z: &mut [Poly]) {
        let i = self.share.i;
        if (j != i) & sets::has(s, j) {
            add_mask(self.share.pair(j), pair_number(i, j), label, if i < j { 1 } else { -1 }, z);
        }
    }
    fn add_masks(&self, s: Parties, n: u16, label: &Digest, z: &mut [Poly]) {
        for j in 1..n + 1 {
            self.mask_with(s, j, label, z);
        }
    }
    /// Appends the masked response of attempt k: the nonce plus c times the share over L, and the pair masks.
    #[inline(never)]
    pub(crate) fn respond(
        &self,
        share: &Pair,
        s: Parties,
        lb: &Digest,
        k: usize,
        c: &Poly,
        y: &Pair,
        out: &mut Vec<u8>,
    ) {
        let row = &self.g.row;
        let mut w = Wiped::new(zeros(row.level.l));
        scale(c, &share.one, &mut w.0);
        let mut z = respond(&y.one, &w.0, inverse(row.d));
        let label: Digest = h(row, b"mask").part(lb).word(k as u16).public();
        self.add_masks(s, row.n, &label, &mut z.0);
        pack::put(out, &z.0, 23);
    }
    /// Appends the response of attempt k if it has the pick p.
    fn answer(
        &self,
        share: &Pair,
        s: Parties,
        lb: &Digest,
        k: usize,
        p: &Option<Pick>,
        y: &Pair,
        out: &mut Vec<u8>,
    ) {
        if let Some(p) = p {
            self.respond(share, s, lb, k, &p.c, y, out);
        }
    }
    /// Appends the response of each attempt whose bit is 1.
    pub(crate) fn answers(
        &self,
        share: &Pair,
        s: Parties,
        lb: &Digest,
        bits: &[u8],
        picks: &[Option<Pick>],
        nonces: &[Wiped<Pair>],
        out: &mut Vec<u8>,
    ) {
        for k in 0..picks.len() {
            if bits[k] == 1 {
                self.answer(share, s, lb, k, &picks[k], &nonces[k].0, out);
            }
        }
    }

    /// The accept bits of the attempts that have a pick, then a masked response for each bit that is set.
    pub(crate) fn signed(&self, r: &Revealed, lb: &Digest, picks: &[Option<Pick>]) -> Vec<u8> {
        let row = &self.g.row;
        let bits = self.bits(r, lb, picks);
        let share = self.share.scaled(row, r.s);
        let mut out = Vec::with_capacity(row.attempts.div_ceil(8) + row.response_len() * row.attempts);
        out.extend_from_slice(&pack::put_codes(&bits, 1));
        self.answers(&share.0, r.s, lb, &bits, picks, &r.c.nonces, &mut out);
        out
    }

    /// Sign, in the masked form: the accept bits, then a masked response for each attempt that this party accepts.
    pub fn sign(&self, r: Revealed, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::STEP, {
            if (self.g.row.form() != Form::Masked) | self.g.row.wanted | self.g.row.suite.shaped() {
                return Err(Abort::Refused);
            }
            let (picks, lb) = self.steer(&r, request)?;
            Ok(self.signed(&r, &lb, &picks))
        })
    }

    /// Sign, where accept bits go first: the bits alone. The state waits for the coordinator's choice of attempts.
    pub fn flag(&self, r: Revealed, request: &[u8]) -> Result<(Flagged, Vec<u8>), Abort> {
        ct::wiped!(crate::wipe::STEP, {
            if (self.g.row.form() != Form::Flags) | self.g.row.suite.shaped() {
                return Err(Abort::Refused);
            }
            let (picks, lb) = self.steer(&r, request)?;
            let bits = self.bits(&r, &lb, &picks);
            let out = pack::put_codes(&bits, 1);
            Ok((Flagged { owner: r.c.owner, hd: r.c.hd, s: r.s, lb, nonces: r.c.nonces, picks, bits }, out))
        })
    }

    /// Respond, where accept bits go first: the masked responses of the wanted attempts that this party accepted, at
    /// most four. The request is the handle and a list of K bits.
    pub fn respond_to(&self, fl: Flagged, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let row = &self.g.row;
            let (hd, want) = read_respond(row.attempts, request)?;
            let count = ones(&want);
            if !(same(&hd, &fl.hd) & self.owns(&fl.owner) & (count <= 4)) {
                return Err(Abort::Refused);
            }
            let (share, bits) = (self.share.scaled(row, fl.s), both(&want, &fl.bits));
            let mut out = Vec::with_capacity(row.response_len() * count);
            self.answers(&share.0, fl.s, &fl.lb, &bits, &fl.picks, &fl.nonces, &mut out);
            Ok(out)
        })
    }
}
