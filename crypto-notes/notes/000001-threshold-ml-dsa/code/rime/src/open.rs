//! A party's steps in the open form. Responses travel in the clear, and the signer accounts for each attempt: it
//! responds, excuses itself by opening a committed coin, or abstains. Of an attempt's nonce seed, coin seed and
//! response, at most one ever leaves. Each step uses up its state, whatever the result.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::accept;
use crate::arith::Pair;
use crate::arith::add_times;
use crate::arith::times;
use crate::audit;
use crate::audit::AUDITS;
use crate::audit::blur;
use crate::fips::Poly;
use crate::frame::BLUR;
use crate::frame::SEED;
use crate::frame::TAG;
use crate::frame::coins;
use crate::frame::h;
use crate::hash::f;
use crate::pack;
use crate::pack::Reader;
use crate::pack::join;
use crate::params::Form;
use crate::params::SIGNATURE;
use crate::rule::rule;
use crate::sample::gaussian;
use crate::session::Owner;
use crate::session::Signer;
use crate::session::approves;
use crate::session::put_highs;
use crate::session::some;
use crate::session::steer_all;
use crate::sets;
use crate::spread::Sums;
use crate::spread::short;
use crate::steer::Pick;
use crate::wipe::Wiped;
use crate::wipe::cut;
use core::hint::black_box;
use gauss::Block;

/// A handle of the open form, with the seeds to which it commits.
pub struct OpenOffer {
    owner: Owner,
    hd: Digest,
    /// Block j begins with the seed of nonce j and the seed of coin j.
    seeds: Wiped<Vec<Block>>,
    /// The digests of all seeds, which are secret until Commit.
    list: Wiped<Vec<u8>>,
}
/// The state after Commit.
pub struct OpenCommitted {
    owner: Owner,
    hd: Digest,
    s: Parties,
    tk: Digest,
    seeds: Wiped<Vec<Block>>,
    nonces: Vec<Wiped<Pair>>,
    highs: Wiped<Vec<Poly>>,
    blur: Wiped<Pair>,
    sd: Wiped<[u8; 48]>,
    cm: Digest,
}
/// A Reveal request of the open form with the state that it names, for the application to approve. Reveal consumes
/// it; dropping it uses the state up.
pub struct OpenRequest {
    c: OpenCommitted,
    aud: Key,
    cms: Vec<u8>,
    sum: Vec<u8>,
    signers: Parties,
    ctx: Vec<u8>,
    msg: Vec<u8>,
}
impl OpenRequest {
    /// The signer set, which Commit fixed.
    pub fn signers(&self) -> Parties {
        self.signers
    }
    /// The context string.
    pub fn context(&self) -> &[u8] {
        &self.ctx
    }
    /// The message.
    pub fn message(&self) -> &[u8] {
        &self.msg
    }
}
/// The state after Reveal.
pub struct OpenRevealed {
    c: OpenCommitted,
    mu: Digest,
    ssid: Digest,
    live: Vec<usize>,
    cms: Vec<u8>,
    sum: Vec<u8>,
}

/// What Sign reads at each attempt.
struct Values {
    at: usize,
    share: Wiped<Pair>,
    image: Vec<Poly>,
    table: [u128; 80],
    coins: Wiped<Vec<u64>>,
}
/// What Sign has formed so far. A response is formed at each attempt with a pick, whatever the outcome.
struct Outcomes {
    codes: Wiped<Vec<u8>>,
    responses: Wiped<Vec<u8>>,
    sums: Sums,
}

impl Signer {
    /// A handle of the open form, from 48 fresh bytes. It commits to the seeds of all nonces and coins before the
    /// coordinator draws its salt.
    pub(crate) fn open_offer(&self, fresh: &[u8; 48]) -> Result<(OpenOffer, Vec<u8>), Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let (g, i) = (&self.g, self.share.i);
            if g.row.form() != Form::Open {
                return Err(Abort::Refused);
            }
            let label: Wiped<Digest> = h(&g.row, b"offer").part(&g.gid).word(i).part(fresh).secret();
            let seeds = f(&self.share.key.0, SEED, 0, audit::nonces(g), &label.0);
            let mut list = Wiped::new(Vec::with_capacity(128 * audit::nonces(g)));
            for j in 0..audit::nonces(g) {
                list.0.extend_from_slice(&audit::nonce_seed(g, i, j, &seeds.0[j][..48]).0[..64]);
                list.0.extend_from_slice(&audit::coin_seed(g, i, j, &seeds.0[j][48..96]).0[..64]);
            }
            let hd = ct::open(audit::handle(g, &list.0));
            Ok((OpenOffer { owner: self.owner(), hd, seeds, list }, hd.to_vec()))
        })
    }

    /// The K' nonces with their high parts, and whether all draws are good. Each draw runs, so that a failed one does
    /// not show its place.
    #[inline(never)]
    fn open_nonces(
        &self,
        s: Parties,
        tk: &Digest,
        seeds: &[Block],
    ) -> (Vec<Wiped<Pair>>, Wiped<Vec<Poly>>, bool) {
        let (g, i) = (&self.g, self.share.i);
        let (mut nonces, mut good) = (Vec::new(), true);
        let mut highs = Wiped::new(Vec::with_capacity(g.row.level.k * seeds.len()));
        for j in 0..seeds.len() {
            let opened = audit::nonce_seed(g, i, j, &seeds[j][..48]);
            let (y, drawn) = audit::nonce(g, g.row.at(s, i), j, &opened.0, tk);
            put_highs(g, &y.0, &mut highs.0);
            good = black_box(good & drawn);
            nonces.push(y);
        }
        (nonces, highs, good)
    }

    /// Commit, ahead of the message, for the signer set that the request names. It gives the state, the next handle,
    /// from 48 fresh bytes, and the message: cm, the padded commitments, the list of digests and the next handle.
    pub(crate) fn open_commit(
        &self,
        o: OpenOffer,
        request: &[u8],
        fresh: &[u8; 48],
    ) -> Result<(OpenCommitted, OpenOffer, Vec<u8>), Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let (g, row, i) = (&self.g, &self.g.row, self.share.i);
            let mut r = Reader::new(Abort::Malformed);
            let (hd, salt, s): (Digest, Key, Parties) =
                (r.array(request)?, r.array(request)?, r.word(request)?);
            r.done(request)?;
            if !sets::quorum(row.t, row.n, s, i) {
                return Err(Abort::Malformed);
            }
            if hd != o.hd || !self.owns(&o.owner) {
                return Err(Abort::Refused);
            }
            let (next, next_hd) = self.open_offer(fresh)?;
            let tk = audit::token(g, i, &hd, &salt, s);
            let (nonces, highs, good) = self.open_nonces(s, &tk, &o.seeds.0);
            let (blur, drawn) = gaussian(&row.level, &g.blur[0], &self.share.key.0, BLUR, &tk);
            if !ct::open(black_box(good & drawn)) {
                return Err(Abort::Nobody);
            }
            let sd = cut::<48>(&f(&self.share.key.0, TAG, 2, 1, &tk).0[0], 0);
            let stream = audit::commitment(g, i, s, &sd.0[..]);
            let mut sw = Wiped::new(pack::take(&stream.0[64..], row.bits(), highs.0.len()));
            pack::add_wrapped(1, &highs.0, row.bits(), &mut sw.0);
            let mut cm = [0; 64];
            cm.copy_from_slice(&stream.0[..64]);
            let cm = ct::open(cm);
            let mut out = cm.to_vec();
            pack::put(&mut out, &sw.0, row.bits());
            out.extend_from_slice(&o.list.0);
            out.extend_from_slice(&next_hd);
            Ok((
                OpenCommitted { owner: o.owner, hd, s, tk, seeds: o.seeds, nonces, highs, blur, sd, cm },
                next,
                out,
            ))
        })
    }

    /// Reads a Reveal request for a state, and runs the tests that come before the approval: the request names this
    /// state and lists the party's own commitment (V12, V13). The state is used up whatever the result.
    pub(crate) fn read_open_reveal(&self, c: OpenCommitted, request: &[u8]) -> Result<OpenRequest, Abort> {
        let row = &self.g.row;
        let mut r = Reader::new(Abort::Malformed);
        let (hd, aud): (Digest, Key) = (r.array(request)?, r.array(request)?);
        let cms = r.take(request, 64 * usize::from(row.t))?;
        let sum = r.take(request, row.part_len() * row.attempts)?;
        let len = r.byte(request)?;
        let ctx = r.take(request, len.into())?;
        let msg = r.rest(request)?;
        let at = 64 * sets::place(c.s, self.share.i);
        if hd != c.hd || !self.owns(&c.owner) {
            return Err(Abort::Refused);
        }
        if !crate::wipe::same(&cms[at..at + 64], &c.cm) {
            return Err(Abort::Coordinator);
        }
        let signers = c.s;
        Ok(OpenRequest { c, aud, cms, sum, signers, ctx, msg })
    }

    /// Reveal, on the key, signers, context and message that the application approved (V14). The key must be this
    /// signer's, and the request must carry the rest. It gives the state and the message: the seed of the pad, the
    /// seeds of the four audited nonces and the signature on the session.
    pub(crate) fn open_reveal(
        &self,
        q: OpenRequest,
        gid: &Digest,
        signers: Parties,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<(OpenRevealed, Vec<u8>), Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let (g, i, c) = (&self.g, self.share.i, q.c);
            if !self.serves(gid, &c.owner) || !approves(signers, ctx, msg, q.signers, &q.ctx, &q.msg) {
                return Err(Abort::Refused);
            }
            let mu = g.mu(&q.ctx, &q.msg);
            let ssid = audit::session_id(g, &mu, c.s, &q.aud, &q.cms, &q.sum);
            let live = audit::live(g, &q.aud);
            let audited = audit::others(audit::nonces(g), &live);
            let rnd = cut::<32>(&f(&self.share.key.0, TAG, 3, 1, &c.tk).0[0], 0);
            let sig = match audit::sign_session(g, i, &ssid, &self.share.session.0, &rnd.0) {
                Some(sig) => sig,
                None => return Err(Abort::Nobody),
            };
            let mut out = Vec::with_capacity(48 * (1 + AUDITS) + SIGNATURE);
            out.extend_from_slice(&c.sd.0[..]);
            for m in 0..AUDITS {
                out.extend_from_slice(&c.seeds.0[audited[m]][..48]);
            }
            out.extend_from_slice(&sig);
            Ok((OpenRevealed { c, mu, ssid, live, cms: q.cms, sum: q.sum }, out))
        })
    }

    /// The live pads of all signers, if each seed opens its digest (V15), as the coordinator has tested.
    fn open_pads(&self, r: &OpenRevealed, sds: &[u8]) -> Result<Vec<Wiped<Vec<u8>>>, Abort> {
        let (signers, mut pads, mut failed) = (sets::members(r.c.s), Vec::new(), 0);
        for m in 0..signers.len() {
            let stream = audit::commitment(&self.g, signers[m], r.c.s, &sds[48 * m..48 * m + 48]);
            failed = sets::first(failed, signers[m], stream.0[..64] == r.cms[64 * m..64 * m + 64]);
            pads.push(audit::live_pad(&self.g, &stream.0, &r.live));
        }
        if failed == 0 { Ok(pads) } else { Err(Abort::Coordinator) }
    }
    /// Each other signer signed this session (V20), so all saw the same audits, sum and message. The coordinator has
    /// tested these signatures too.
    fn cosigned(&self, r: &OpenRevealed, sigs: &[u8]) -> Result<(), Abort> {
        let (others, mut failed) = (sets::members(r.c.s & !(1 << (self.share.i - 1))), 0);
        for m in 0..others.len() {
            let sig = &sigs[SIGNATURE * m..SIGNATURE * (m + 1)];
            failed = sets::first(failed, others[m], audit::signed_session(&self.g, others[m], &r.ssid, sig));
        }
        if failed == 0 { Ok(()) } else { Err(Abort::Coordinator) }
    }

    /// Attempt j under its pick. It takes the same steps whatever the outcome.
    fn outcome(&self, r: &OpenRevealed, v: &Values, j: usize, p: &Pick, o: &mut Outcomes) {
        let (g, i, k) = (&self.g, self.share.i, self.g.row.level.k);
        let (place, y) = (g.row.places[v.at], &r.c.nonces[j].0);
        let mut w = times(&g.row.level, &p.c, &v.share.0);
        let q = accept::energy(&w.0);
        let e = accept::exponent(1, place.ln_m, y, &w.0, q);
        let u = audit::coin(g, i, j, &audit::coin_seed(g, i, j, &r.c.seeds.0[j][48..96]).0, &r.ssid);
        let code = rule(&place, g.row.z(v.at), &v.table, e, q, blur(&r.c.blur.0, j), u, v.coins.0[j]);
        add_times(1, &y.one, &mut w.0.one);
        let res = audit::residue(g, &w.0.one, &p.c, &v.image, &r.c.highs.0[k * j..k * (j + 1)]);
        // A response that is not short becomes an abstention.
        let willing = code & 1 & !(code >> 1);
        let responds = willing & short(place.v, &w.0.one, &res.0);
        o.codes.0.push(code ^ ((willing ^ responds) << 1));
        audit::put_response(&mut o.responses.0, &w.0.one);
        o.sums.add(&p.c, &w.0.one, &res.0, responds);
    }
    #[inline(never)]
    fn outcomes(&self, r: &OpenRevealed, v: &Values, picks: &[Option<Pick>]) -> Outcomes {
        let (level, count) = (&self.g.row.level, picks.len());
        let mut o = Outcomes {
            codes: Wiped::new(Vec::with_capacity(count)),
            responses: Wiped::new(Vec::with_capacity(640 * level.l * count)),
            sums: Sums::new(level),
        };
        for m in 0..count {
            match &picks[m] {
                Some(p) => self.outcome(r, v, r.live[m], p, &mut o),
                None => {
                    o.codes.0.push(0);
                    o.responses.0.resize(640 * level.l * (m + 1), 0);
                }
            }
        }
        o
    }
    /// The outcomes, which are public from here on, then a response or the seed of a coin where they call for one.
    #[inline(never)]
    fn release(&self, r: &OpenRevealed, o: &Outcomes) -> Vec<u8> {
        ct::open_slice(&o.codes.0);
        let (len, mut out) = (640 * self.g.row.level.l, pack::put_codes(&o.codes.0, 2));
        for m in 0..r.live.len() {
            if o.codes.0[m] == 1 {
                out.extend_from_slice(&o.responses.0[len * m..len * (m + 1)]);
            } else if o.codes.0[m] == 2 {
                out.extend_from_slice(&r.c.seeds.0[r.live[m]][48..96]);
            }
        }
        out
    }

    /// Sign. The request holds the handle, the seeds of all pads and the other signers' signatures on the session.
    /// No outcome shows unless Spread holds on the responses (V21).
    pub(crate) fn open_sign(&self, r: OpenRevealed, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::VERIFYING, {
            let (g, row, i) = (&self.g, &self.g.row, self.share.i);
            let mut rd = Reader::new(Abort::Malformed);
            let hd: Digest = rd.array(request)?;
            let sds = Wiped::new(rd.take(request, 48 * usize::from(row.t))?);
            let sigs = rd.take(request, SIGNATURE * usize::from(row.t - 1))?;
            rd.done(request)?;
            if hd != r.c.hd || !self.owns(&r.c.owner) {
                return Err(Abort::Refused);
            }
            let pads = self.open_pads(&r, &sds.0)?;
            self.cosigned(&r, &sigs)?;
            let picks = steer_all(g, &r.mu, &r.sum, &pads);
            if !some(&picks) {
                return Err(Abort::Refused);
            }
            let at = row.at(r.c.s, i);
            let v = Values {
                at,
                share: self.share.scaled(row, r.c.s),
                image: audit::share_image(g, i, r.c.s),
                table: accept::exps(row.z(at)),
                coins: coins(&self.share.key.0, &r.c.tk, audit::nonces(g)),
            };
            let o = self.outcomes(&r, &v, &picks);
            if !ct::open(o.sums.holds(&row.level, row.places[at].v)) {
                return Err(Abort::Nobody);
            }
            Ok(self.release(&r, &o))
        })
    }

    /// Two signers: reads the peer's request, which is a Reveal request and then the other signer's seed of the pad
    /// and signature on the session.
    pub(crate) fn read_open_pair(
        &self,
        c: OpenCommitted,
        request: &[u8],
    ) -> Result<(OpenRequest, Vec<u8>), Abort> {
        if request.len() < 48 + SIGNATURE || self.g.row.t != 2 {
            return Err(Abort::Malformed);
        }
        let at = request.len() - 48 - SIGNATURE;
        Ok((self.read_open_reveal(c, &request[..at])?, request[at..].to_vec()))
    }
    /// Two signers: Reveal and Sign at once, for the peer, on the approved key, signers, context and message. It gives
    /// this party's Reveal value, then its Sign value.
    pub(crate) fn open_reveal_and_sign(
        &self,
        q: OpenRequest,
        gid: &Digest,
        signers: Parties,
        ctx: &[u8],
        msg: &[u8],
        other: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::VERIFYING, {
            if other.len() != 48 + SIGNATURE {
                return Err(Abort::Malformed);
            }
            let (r, value) = self.open_reveal(q, gid, signers, ctx, msg)?;
            // These bytes hold seeds that are not sent if Sign aborts.
            let value = Wiped::new(value);
            // The seed of the pad is public from Reveal on.
            #[cfg(valgrind)]
            ct::open_slice(&value.0[..48]);
            let (mine, theirs, first) = (&value.0[..48], &other[..48], sets::place(r.c.s, self.share.i) == 0);
            let sds = Wiped::new(if first { join(mine, theirs) } else { join(theirs, mine) });
            let head = Wiped::new(join(&r.c.hd, &sds.0));
            let request = Wiped::new(join(&head.0, &other[48..]));
            Ok(join(&value.0, &self.open_sign(r, &request.0)?))
        })
    }
}

#[cfg(test)]
mod tests;
