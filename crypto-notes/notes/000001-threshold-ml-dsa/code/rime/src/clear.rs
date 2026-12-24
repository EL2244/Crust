//! A party's steps in the clear form. Two signers that hold a piece take half of it each, residues in the nonces mask
//! the fractions, and responses travel in the clear. Audits and excuses are those of the open form. Of an attempt's
//! nonce seed with its pair seeds, its coin seed and its response, at most one ever leaves. Each step uses up its
//! state, pass or fail. The record of Reveal outlives a failed Sign or Respond, also in the order for two signers.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::accept;
use crate::arith::Pair;
use crate::arith::add_times;
use crate::arith::times;
use crate::audit;
use crate::audit::AUDITS;
use crate::fips::Poly;
use crate::frame::BLUR;
use crate::frame::SEED;
use crate::frame::TAG;
use crate::frame::coins;
use crate::frame::h;
use crate::group::Group;
use crate::halves;
use crate::halves::ClearGroup;
use crate::halves::Frame;
use crate::halves::RESIDUE;
use crate::halves::drawn;
use crate::halves::response_len;
use crate::hash::f;
use crate::pack;
use crate::pack::Reader;
use crate::pack::join;
use crate::rule::rule_halved;
use crate::sample::gaussian;
use crate::session::Signer;
use crate::session::approves;
use crate::session::some;
use crate::sets;
use crate::share::Share;
use crate::steer::Pick;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::same;
use core::hint::black_box;
use gauss::Block;
use gauss::Shape;

/// The key and the party that a state belongs to. Each step refuses a state of another key or party.
type Owner = (Digest, Party);

/// A party that holds a share of a key of the clear form.
pub struct ClearSigner {
    pub(crate) c: ClearGroup,
    /// The key and party of this signer's states.
    pub(crate) me: Owner,
    pub(crate) share: Share,
    /// The party's seed, from which its identity key signs in a dispute.
    pub(crate) seed: Wiped<Key>,
    blur: Shape,
    #[cfg(test)]
    pub(crate) cheat: tests::Cheat,
}
/// A handle in a mode, with the seeds to which it commits.
pub struct ClearOffer {
    owner: Owner,
    mode: u8,
    hd: Digest,
    /// Block j begins with the seed of nonce j and the seed of coin j.
    seeds: Wiped<Vec<Block>>,
    /// The digests of all seeds, which are secret until Commit.
    list: Wiped<Vec<u8>>,
}
/// The state after Commit.
pub struct ClearCommitted {
    owner: Owner,
    hd: Digest,
    frame: Frame,
    tk: Digest,
    seeds: Wiped<Vec<Block>>,
    nonces: Vec<Wiped<Pair>>,
    cells: Wiped<Vec<Poly>>,
    blur: Wiped<Pair>,
    sd: Wiped<[u8; 48]>,
    cm: Digest,
}
/// A Reveal request with the state that it names, for the application to approve. Dropping it uses the state up.
pub struct ClearRequest {
    c: ClearCommitted,
    aud: Key,
    cms: Vec<u8>,
    sum: Vec<u8>,
    ctx: Vec<u8>,
    msg: Vec<u8>,
}
impl ClearRequest {
    /// The signer set, which Commit fixed.
    pub fn signers(&self) -> Parties {
        self.c.frame.s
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
pub struct ClearRevealed {
    c: ClearCommitted,
    mu: Digest,
    ssid: Digest,
    live: Vec<usize>,
    audited: Vec<usize>,
    cms: Vec<u8>,
    sum: Vec<u8>,
}
/// The record of Reveal, which the caller keeps until the session's timer ends. In mode 1 it also holds the responses
/// that wait for Respond. In a dispute Attest takes it, drops those responses and keeps the rest for Accuse.
pub struct ClearRecord {
    pub(crate) owner: Owner,
    pub(crate) hd: Digest,
    pub(crate) s: Parties,
    pub(crate) rl: Digest,
    pub(crate) ssid: Digest,
    pub(crate) audited: Vec<usize>,
    waiting: Option<Waiting>,
}
/// The responses that Respond may still send, which are those with a set mark.
struct Waiting {
    first: bool,
    marks: Vec<u8>,
    responses: Wiped<Vec<u8>>,
}
impl ClearRecord {
    /// The record without the responses that wait.
    pub(crate) fn ended(self) -> Self {
        Self { waiting: None, ..self }
    }
}
impl ClearRevealed {
    fn record(&self) -> ClearRecord {
        let (c, audited) = (&self.c, self.audited.clone());
        let (s, rl) = (c.frame.s, c.frame.rl);
        ClearRecord { owner: c.owner, hd: c.hd, s, rl, ssid: self.ssid, audited, waiting: None }
    }
    /// Ends the session before Sign, and gives the record for Attest.
    pub fn close(self) -> ClearRecord {
        self.record()
    }
}

/// What Sign reads at each attempt.
struct Values {
    share: Wiped<Pair>,
    image: Vec<Poly>,
    table: [u128; 80],
    coins: Wiped<Vec<u64>>,
}
/// What Sign has formed so far. A response is formed at each attempt with a pick, whatever the outcome.
struct Outcomes {
    codes: Wiped<Vec<u8>>,
    responses: Wiped<Vec<u8>>,
}
/// Bytes of the host's Reveal value that ride with the request to the remote signer: its seed of the pad and its tag.
const EARLY: usize = 80;

impl ClearSigner {
    /// The party of a seed, from the trusted description and the recovery data of a key of the clear form.
    pub fn recover(seed: &Key, description: &[u8], data: &[u8]) -> Result<Self, Abort> {
        ct::wiped!(crate::wipe::DEEP, {
            let x = Signer::recover(seed, description, data)?;
            let (me, level) = ((x.g.gid, x.share.i), x.g.row.level);
            let blur = Shape::new(((1 << 32) - 16, 1), (1 << 28, 1), level.l, level.k);
            Ok(Self {
                c: ClearGroup::of(x.g, description)?,
                me,
                share: x.share,
                seed: x.seed,
                blur,
                #[cfg(test)]
                cheat: tests::Cheat::default(),
            })
        })
    }
    /// The group of the key.
    pub fn group(&self) -> &Group {
        &self.c.g
    }
    /// This party's number.
    pub fn party(&self) -> Party {
        self.share.i
    }

    /// A handle, from 48 fresh bytes. The request is its mode, 0 or 1, in one byte. The handle commits to the seeds of
    /// all nonces and coins before the coordinator draws its salt.
    pub fn offer(&self, request: &[u8], fresh: &[u8; 48]) -> Result<(ClearOffer, Vec<u8>), Abort> {
        ct::wiped!(crate::wipe::STEP, {
            if request.len() != 1 || request[0] > 1 {
                return Err(Abort::Malformed);
            }
            let (g, i, mode) = (&self.c.g, self.party(), request[0]);
            let label: Wiped<Digest> = h(&g.row, b"offer").part(&g.gid).word(i).part(fresh).secret();
            let seeds = f(&self.share.key.0, SEED, 0, drawn(&g.row, mode), &label.0);
            let mut list = Wiped::new(Vec::with_capacity(128 * seeds.0.len()));
            for j in 0..seeds.0.len() {
                list.0.extend_from_slice(&audit::nonce_seed(g, i, j, &seeds.0[j][..48]).0[..64]);
                list.0.extend_from_slice(&audit::coin_seed(g, i, j, &seeds.0[j][48..96]).0[..64]);
            }
            let hd = ct::open(halves::handle(g, mode, &list.0));
            Ok((ClearOffer { owner: self.me, mode, hd, seeds, list }, hd.to_vec()))
        })
    }

    /// The pair seeds of attempt j, one for each co-signer, and none at L = 1.
    #[inline(never)]
    fn pair_seeds(&self, frame: &Frame, j: usize) -> Wiped<Vec<u8>> {
        let (others, len) = (sets::others_in(frame.s, self.party()), halves::seeds_len(&self.c.g.row));
        let mut out = Wiped::new(Vec::with_capacity(len));
        for m in 0..len / 48 {
            out.0.extend_from_slice(
                &f(self.share.pair(others[m]), RESIDUE, j as u32, 1, &frame.rl).0[0][..48],
            );
        }
        #[cfg(test)]
        self.cheat.skew(&mut out.0);
        out
    }
    /// The K' nonces with their cells, and whether all draws are good. Each draw runs, so that a failed one does not
    /// show its place.
    #[inline(never)]
    fn nonces(
        &self,
        frame: &Frame,
        tk: &Digest,
        seeds: &[Block],
    ) -> (Vec<Wiped<Pair>>, Wiped<Vec<Poly>>, bool) {
        let (g, i) = (&self.c.g, self.party());
        let (mut nonces, mut good) = (Vec::new(), true);
        let mut cells = Wiped::new(Vec::with_capacity(g.row.level.k * seeds.len()));
        for j in 0..seeds.len() {
            let opened = audit::nonce_seed(g, i, j, &seeds[j][..48]);
            let (y, fine) = frame.nonce(&self.c, i, j, &opened.0, tk, &self.pair_seeds(frame, j).0);
            halves::put_cells(g, &y.0, &mut cells.0);
            good = black_box(good & fine);
            nonces.push(y);
        }
        (nonces, cells, good)
    }

    /// Commit, ahead of the message. The request holds the handle, the salt, the signer set, the handles of all signers
    /// and one byte for the modes of this handle and the next. It gives the state, the next handle, from 48 fresh bytes, and the message: cm,
    /// the padded cells, the list of digests and the next handle.
    pub fn commit(
        &self,
        o: ClearOffer,
        request: &[u8],
        fresh: &[u8; 48],
    ) -> Result<(ClearCommitted, ClearOffer, Vec<u8>), Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let (g, row, i) = (&self.c.g, &self.c.g.row, self.party());
            let mut r = Reader::new(Abort::Malformed);
            let (hd, salt, s): (Digest, Key, Parties) =
                (r.array(request)?, r.array(request)?, r.word(request)?);
            let hds = r.take(request, 64 * usize::from(row.t))?;
            let modes = r.rest(request)?;
            if modes.len() != 1 || modes[0] > 3 {
                return Err(Abort::Malformed);
            }
            if !sets::quorum(row.t, row.n, s, i) {
                return Err(Abort::Malformed);
            }
            let at = 64 * sets::place(s, i);
            if hd != o.hd || o.owner != self.me || hds[at..at + 64] != hd || modes[0] >> 1 != o.mode {
                return Err(Abort::Refused);
            }
            let (next, next_hd) = self.offer(&[modes[0] & 1], fresh)?;
            // Equal seeds mean that the fresh bytes have repeated. The handles hide this if the modes differ.
            if ct::open(crate::wipe::same(&next.seeds.0[0], &o.seeds.0[0])) {
                return Err(Abort::Refused);
            }
            let tk = halves::token(g, i, &hd, &salt, s, &hds);
            let frame = Frame::new(g, o.mode, s, hds);
            let (nonces, cells, good) = self.nonces(&frame, &tk, &o.seeds.0);
            let (blur, fine) = gaussian(&row.level, &self.blur, &self.share.key.0, BLUR, &tk);
            if !ct::open(black_box(good & fine)) {
                return Err(Abort::Nobody);
            }
            let sd = cut::<48>(&f(&self.share.key.0, TAG, 2, 1, &tk).0[0], 0);
            let stream = audit::commitment_of(g, i, s, &sd.0[..], nonces.len());
            let mut sw = Wiped::new(pack::take(&stream.0[64..], 10, cells.0.len()));
            pack::add_wrapped(1, &cells.0, 10, &mut sw.0);
            let mut cm = [0; 64];
            cm.copy_from_slice(&stream.0[..64]);
            let cm = ct::open(cm);
            let mut out = cm.to_vec();
            pack::put(&mut out, &sw.0, 10);
            out.extend_from_slice(&o.list.0);
            out.extend_from_slice(&next_hd);
            let seeds = o.seeds;
            Ok((
                ClearCommitted { owner: o.owner, hd, frame, tk, seeds, nonces, cells, blur, sd, cm },
                next,
                out,
            ))
        })
    }

    /// Reads a Reveal request for a state, and runs the tests that come before the approval: the request names this
    /// state and lists the party's own digest (V12, V13). The state is used up whatever the result.
    pub fn read_reveal(&self, c: ClearCommitted, request: &[u8]) -> Result<ClearRequest, Abort> {
        let row = &self.c.g.row;
        let mut r = Reader::new(Abort::Malformed);
        let (hd, aud): (Digest, Key) = (r.array(request)?, r.array(request)?);
        if hd != c.hd || c.owner != self.me {
            return Err(Abort::Refused);
        }
        let cms = r.take(request, 64 * usize::from(row.t))?;
        let sum = r.take(request, row.part_len() * halves::live_count(row, c.frame.mode))?;
        let len = r.byte(request)?;
        let ctx = r.take(request, len.into())?;
        let msg = r.rest(request)?;
        let at = 64 * sets::place(c.frame.s, self.party());
        if cms[at..at + 64] != c.cm {
            return Err(Abort::Coordinator);
        }
        Ok(ClearRequest { c, aud, cms, sum, ctx, msg })
    }

    /// The tag that the party maker gives on a session, under the key that this party shares with l.
    #[inline(never)]
    fn tag(&self, l: Party, maker: Party, ssid: &Digest) -> Wiped<Key> {
        cut(&f(self.share.pair(l), TAG, u32::from(maker), 1, ssid).0[0], 0)
    }
    fn put_audited(&self, r: &ClearRevealed, out: &mut Vec<u8>) {
        for m in 0..AUDITS {
            out.extend_from_slice(&r.c.seeds.0[r.audited[m]][..48]);
            out.extend_from_slice(&self.pair_seeds(&r.c.frame, r.audited[m]).0);
        }
    }
    fn put_tags(&self, r: &ClearRevealed, out: &mut Vec<u8>) {
        let others = sets::others_in(r.c.frame.s, self.party());
        for m in 0..others.len() {
            out.extend_from_slice(&self.tag(others[m], self.party(), &r.ssid).0[..]);
        }
    }
    /// Reveal, on the key, signers, context and message that the application approved (V14). The key must be this
    /// signer's, and the request must carry the rest. It gives the state and the message: the seed of the pad, the
    /// nonce seed and the pair seeds of each audited attempt, and a tag for each co-signer.
    pub fn reveal(
        &self,
        q: ClearRequest,
        gid: &Digest,
        signers: Parties,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<(ClearRevealed, Vec<u8>), Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let (g, c) = (&self.c.g, q.c);
            if c.owner != self.me || *gid != g.gid || !approves(signers, ctx, msg, c.frame.s, &q.ctx, &q.msg)
            {
                return Err(Abort::Refused);
            }
            let (mu, live) = (g.mu(&q.ctx, &q.msg), audit::live_of(c.nonces.len(), &q.aud));
            let audited = audit::others(c.nonces.len(), &live);
            let ssid = c.frame.session_id(g, &mu, &audited, &q.aud, &q.cms, &q.sum);
            let r = ClearRevealed { c, mu, ssid, live, audited, cms: q.cms, sum: q.sum };
            let mut out = Vec::with_capacity(halves::reveal_len(&g.row));
            out.extend_from_slice(&r.c.sd.0[..]);
            self.put_audited(&r, &mut out);
            self.put_tags(&r, &mut out);
            Ok((r, out))
        })
    }

    /// The live pads of all signers, if each seed opens its digest (V15), as the coordinator has tested.
    fn pads(&self, r: &ClearRevealed, sds: &[u8]) -> Result<Vec<Wiped<Vec<u8>>>, Abort> {
        let (g, s) = (&self.c.g, r.c.frame.s);
        let (signers, mut pads, mut failed) = (sets::members(s), Vec::new(), 0);
        for m in 0..signers.len() {
            let stream = audit::commitment_of(g, signers[m], s, &sds[48 * m..48 * m + 48], r.c.nonces.len());
            failed = sets::first(failed, signers[m], stream.0[..64] == r.cms[64 * m..64 * m + 64]);
            pads.push(audit::live_pad(g, &stream.0, &r.live));
        }
        if failed == 0 { Ok(pads) } else { Err(Abort::Coordinator) }
    }
    /// The first co-signer whose tag fails (V18), or 0.
    fn untagged(&self, r: &ClearRevealed, tags: &[u8]) -> Party {
        let (others, mut failed) = (sets::others_in(r.c.frame.s, self.party()), 0);
        for m in 0..others.len() {
            let tag = self.tag(others[m], others[m], &r.ssid);
            failed = sets::first(failed, others[m], same(&tags[32 * m..32 * m + 32], &tag.0[..]));
        }
        failed
    }
    /// Attempt j under its pick. It takes the same steps whatever the outcome.
    fn outcome(&self, r: &ClearRevealed, v: &Values, j: usize, p: &Pick, o: &mut Outcomes) {
        let (g, i, k) = (&self.c.g, self.party(), self.c.g.row.level.k);
        let (place, y) = (g.row.places[0], &r.c.nonces[j].0);
        let mut w = times(&g.row.level, &p.c, &v.share.0);
        let q = accept::energy(&w.0);
        let e = accept::exponent(1, place.ln_m, y, &w.0, q);
        let u = audit::coin(g, i, j, &audit::coin_seed(g, i, j, &r.c.seeds.0[j][48..96]).0, &r.ssid);
        let blur = audit::blur(&r.c.blur.0, j);
        let code = rule_halved(&place, g.row.z(0), &v.table, e, q, blur, u, v.coins.0[j]);
        add_times(1, &y.one, &mut w.0.one);
        // A response that is not short becomes an abstention.
        let willing = code & 1 & !(code >> 1);
        let fits = halves::short(g, &p.c, &w.0.one, &v.image, &r.c.cells.0[k * j..k * (j + 1)]);
        o.codes.0.push(code ^ ((willing ^ (willing & fits)) << 1));
        halves::put_response(&g.row, &w.0.one, &mut o.responses.0);
    }
    #[inline(never)]
    fn outcomes(&self, r: &ClearRevealed, v: &Values, picks: &[Option<Pick>]) -> Outcomes {
        let (len, count) = (response_len(&self.c.g.row), picks.len());
        let codes = Wiped::new(Vec::with_capacity(count));
        let mut o = Outcomes { codes, responses: Wiped::new(Vec::with_capacity(len * count)) };
        for m in 0..count {
            match &picks[m] {
                Some(p) => self.outcome(r, v, r.live[m], p, &mut o),
                None => {
                    o.codes.0.push(0);
                    o.responses.0.resize(len * (m + 1), 0);
                }
            }
        }
        o
    }
    /// The reply to Sign, and the responses with outcome 1, unless the reply is a complaint.
    #[inline(never)]
    fn answer(&self, r: &ClearRevealed, request: &[u8]) -> Result<(Vec<u8>, Option<Waiting>), Abort> {
        let (g, i, t) = (&self.c.g, self.party(), usize::from(self.c.g.row.t));
        let mut rd = Reader::new(Abort::Malformed);
        let hd: Digest = rd.array(request)?;
        let (sds, tags) = (Wiped::new(rd.take(request, 48 * t)?), rd.take(request, 32 * (t - 1))?);
        rd.done(request)?;
        if hd != r.c.hd || r.c.owner != self.me {
            return Err(Abort::Refused);
        }
        let pads = self.pads(r, &sds.0)?;
        let failed = self.untagged(r, &tags);
        if failed != 0 {
            return Ok((join(&[1], &failed.to_le_bytes()), None));
        }
        let picks = halves::picks(g, &r.mu, &r.sum, &pads, r.live.len());
        if !some(&picks) {
            return Err(Abort::Nobody);
        }
        let v = Values {
            share: self.share.scaled(&g.row, r.c.frame.s),
            image: audit::share_image(g, i, r.c.frame.s),
            table: accept::exps(g.row.z(0)),
            coins: coins(&self.share.key.0, &r.c.tk, r.c.nonces.len()),
        };
        let o = self.outcomes(r, &v, &picks);
        ct::open_slice(&o.codes.0);
        Ok((excuses(r, &o.codes.0), Some(willing(o, response_len(&g.row)))))
    }
    /// Sign. The request holds the handle, the seeds of all pads and the co-signers' tags. The reply is a complaint (1
    /// and the party whose tag fails first), or 0, the outcomes, the coin seeds of excuses and in mode 0 the
    /// responses. With no challenge it gives Abort::Nobody. The record comes back whatever the result.
    pub fn sign(&self, r: ClearRevealed, request: &[u8]) -> (ClearRecord, Result<Vec<u8>, Abort>) {
        ct::wiped!(crate::wipe::STEP, {
            let mut record = r.record();
            match self.answer(&r, request) {
                Ok((mut out, Some(mut w))) => {
                    if r.c.frame.mode == 0 {
                        let all = w.marks.clone();
                        w.send(&all, &mut out);
                    } else {
                        record.waiting = Some(w);
                    }
                    (record, Ok(out))
                }
                Ok((out, None)) => (record, Ok(out)),
                Err(e) => (record, Err(e)),
            }
        })
    }

    /// The wanted responses, if the request passes (V24).
    fn wanted(&self, record: &ClearRecord, w: &mut Waiting, request: &[u8]) -> Result<Vec<u8>, Abort> {
        let mut r = Reader::new(Abort::Malformed);
        let hd: Digest = r.array(request)?;
        let want = r.codes(request, 1, w.marks.len())?;
        r.done(request)?;
        if hd != record.hd || record.owner != self.me || !w.allows(&want) {
            return Err(Abort::Refused);
        }
        let mut out = Vec::new();
        w.send(&want, &mut out);
        Ok(out)
    }
    /// Respond, in mode 1 and at most twice. The request holds the handle and a bit for each live attempt: at most four
    /// are set in the first call, and each set bit has outcome 1 and was not wanted before. The record comes back
    /// whatever the result, and after a first call that passes it keeps the other responses.
    pub fn respond(&self, record: ClearRecord, request: &[u8]) -> (ClearRecord, Result<Vec<u8>, Abort>) {
        ct::wiped!(crate::wipe::STEP, {
            let mut record = record;
            let mut w = match record.waiting.take() {
                Some(w) => w,
                None => return (record, Err(Abort::Refused)),
            };
            let out = self.wanted(&record, &mut w, request);
            if out.is_ok() && w.first {
                w.first = false;
                record.waiting = Some(w);
            }
            (record, out)
        })
    }

    /// Two signers: reads the remote signer's request, which is its Reveal request and then the host's seed of the pad
    /// and tag. The state is used up whatever the result.
    pub fn read_pair(&self, c: ClearCommitted, request: &[u8]) -> Result<(ClearRequest, Vec<u8>), Abort> {
        if request.len() < EARLY {
            return Err(Abort::Malformed);
        }
        let at = request.len() - EARLY;
        Ok((self.read_reveal(c, &request[..at])?, request[at..].to_vec()))
    }
    /// Two signers: Reveal and Sign at once, for the remote signer, on the key, signers, context and message that the
    /// application approved. After Reveal it gives the record whatever Sign does, and both values unless Sign aborts.
    pub fn reveal_and_sign(
        &self,
        q: ClearRequest,
        gid: &Digest,
        signers: Parties,
        ctx: &[u8],
        msg: &[u8],
        other: &[u8],
    ) -> Result<(ClearRecord, Result<Vec<u8>, Abort>), Abort> {
        ct::wiped!(crate::wipe::STEP, {
            if other.len() != EARLY || self.c.g.row.t != 2 {
                return Err(Abort::Malformed);
            }
            let (r, value) = self.reveal(q, gid, signers, ctx, msg)?;
            // These bytes hold seeds that are not sent if Sign aborts.
            let value = Wiped::new(value);
            // The seed of the pad is public from Reveal on.
            #[cfg(valgrind)]
            ct::open_slice(&value.0[..48]);
            let (mine, theirs, first) =
                (&value.0[..48], &other[..48], sets::place(signers, self.party()) == 0);
            let sds = Wiped::new(if first { join(mine, theirs) } else { join(theirs, mine) });
            let head = Wiped::new(join(&r.c.hd, &sds.0));
            let request = Wiped::new(join(&head.0, &other[48..]));
            let (record, signed) = self.sign(r, &request.0);
            Ok((record, signed.map(|signed| join(&value.0, &signed))))
        })
    }
}

/// 0, the outcomes, and the coin seed of each excuse.
#[inline(never)]
fn excuses(r: &ClearRevealed, codes: &[u8]) -> Vec<u8> {
    let mut out = join(&[0], &pack::put_codes(codes, 2));
    for m in 0..codes.len() {
        if codes[m] == 2 {
            out.extend_from_slice(&r.c.seeds.0[r.live[m]][48..96]);
        }
    }
    out
}
/// The responses with outcome 1, of len bytes each. The others are erased.
fn willing(o: Outcomes, len: usize) -> Waiting {
    let (mut marks, mut responses) = (Vec::new(), o.responses);
    for m in 0..o.codes.0.len() {
        marks.push(u8::from(o.codes.0[m] == 1));
        if o.codes.0[m] != 1 {
            responses.0[len * m..len * (m + 1)].fill(0);
        }
    }
    Waiting { first: true, marks, responses }
}
impl Waiting {
    /// Whether each wanted attempt has its mark, and a first call wants four at most.
    fn allows(&self, want: &[u8]) -> bool {
        let (mut count, mut marked) = (0, true);
        for m in 0..want.len() {
            count += usize::from(want[m]);
            marked &= want[m] <= self.marks[m];
        }
        marked && (count <= 4 || !self.first)
    }
    /// Appends the wanted responses, and takes their marks away.
    fn send(&mut self, want: &[u8], out: &mut Vec<u8>) {
        let len = self.responses.0.len() / want.len();
        for m in 0..want.len() {
            if want[m] == 1 {
                out.extend_from_slice(&self.responses.0[len * m..len * (m + 1)]);
                self.marks[m] = 0;
            }
        }
    }
}

#[cfg(test)]
pub(crate) mod tests;
