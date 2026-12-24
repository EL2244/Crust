//! Shaped nonces: a nonce is a little wider along the multiples of the signer's share, and the
//! test corrects for it, so that sessions need fewer attempts. Keys, messages and the coordinator are those of the
//! masked form and of accept bits first; Commit, Sign and the key check change. The suites take bound sessions alone.
pub(crate) mod math;
mod wide;

use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::arith::Pair;
use crate::arith::times;
use crate::frame::NONCE;
use crate::frame::TAG;
use crate::frame::coins;
use crate::frame::h;
use crate::hash::f;
use crate::pack;
use crate::params::Form;
use crate::sample::gaussian;
use crate::session::Committed;
use crate::session::Flagged;
use crate::session::Offer;
use crate::session::Pending;
use crate::session::Revealed;
use crate::session::Signer;
use crate::session::put_highs;
use crate::session::read_commit;
use crate::sets;
use crate::steer::Pick;
use crate::wanted::Picks;
use crate::wanted::keep;
use crate::wanted::read_want;

use crate::wipe::Wiped;
use crate::wipe::cut;
use math::BITS;

/// What a signer reads for one signer set: its scaled share, gram and kappa.
struct Constants {
    s: Parties,
    share: Wiped<Pair>,
    gram: Wiped<[i128; 256]>,
    kappa: Wiped<i128>,
}

/// A party of a key with shaped nonces.
pub struct ShapedSigner {
    x: Box<Signer>,
    sets: Vec<Constants>,
    /// The alias table of the short part, which is public.
    table: [u128; 256],
}
/// The state after Commit, with the part of each attempt's exponent that no challenge enters.
pub struct ShapedCommitted {
    c: Committed,
    ahead: Wiped<Vec<i128>>,
}
/// A Reveal request with the state that it names, for the application to approve.
pub struct ShapedPending {
    q: Pending,
    ahead: Wiped<Vec<i128>>,
}
impl ShapedPending {
    /// The signer set.
    pub fn signers(&self) -> Parties {
        self.q.signers()
    }
    /// The context string.
    pub fn ctx(&self) -> &[u8] {
        self.q.ctx()
    }
    /// The message.
    pub fn msg(&self) -> &[u8] {
        self.q.msg()
    }
}
/// The state after Reveal.
pub struct ShapedRevealed {
    r: Revealed,
    ahead: Wiped<Vec<i128>>,
}

impl ShapedSigner {
    /// The party of a seed, from recovery data that hold the trusted description of a key with shaped nonces.
    pub fn recover(seed: &Key, description: &[u8], data: &[u8]) -> Result<Self, Abort> {
        ct::wiped!(crate::wipe::DEEP, {
            let x = Box::new(Signer::recover(seed, description, data)?);
            let (row, i) = (&x.g.row, x.share.i);
            if !row.suite.shaped() {
                return Err(Abort::Refused);
            }
            let mut sets = Vec::new();
            for s in 1..1u32 << row.n {
                if sets::quorum(row.t, row.n, s as Parties, i) {
                    sets.push(constants(&x, s as Parties));
                }
            }
            let table = math::short_table(&x.g.row);
            Ok(Self { x, sets, table })
        })
    }
    /// The party's signer, for the calls that the forms share.
    pub fn signer(&self) -> &Signer {
        &self.x
    }
    /// This party's number.
    pub fn party(&self) -> Party {
        self.x.share.i
    }
    /// A first handle, from 48 fresh bytes.
    pub fn offer(&self, fresh: &[u8; 48]) -> (Offer, Vec<u8>) {
        self.x.offer(fresh)
    }
    fn of(&self, s: Parties) -> &Constants {
        let mut at = 0;
        for m in 0..self.sets.len() {
            if self.sets[m].s == s {
                at = m;
            }
        }
        &self.sets[at]
    }

    /// The shaped nonce of attempt k, its ahead, and whether its draw is good. It appends the high parts of its image.
    #[inline(never)]
    fn nonce(
        &self,
        c: &Constants,
        tk: &Digest,
        k: usize,
        highs: &mut Vec<crate::fips::Poly>,
    ) -> (Wiped<Pair>, i128, bool) {
        let (g, key) = (&self.x.g, &self.x.share.key.0);
        let label: Digest = h(&g.row, b"nonce").part(tk).word(k as u16).public();
        let (y0, good) = gaussian(&g.row.level, &g.nonce[0], key, NONCE, &label);
        let a = math::short(&self.table, key, &label);
        let d = math::digits(key, &label, g.row.d, 256 * (g.row.level.l + g.row.level.k));
        let (y, ahead) = math::shaped(&g.row, &c.share.0, &c.gram.0, *c.kappa.0, &y0.0, &a.0, &d.0);
        #[cfg(test)]
        crate::wipe::noted::polys(&[&y.0.one[..], &y.0.two].concat());
        put_highs(g, &y.0, highs);
        (y, ahead, good)
    }

    /// Commit, in a bound session, with shaped nonces for the share of the request's signer set. It gives the state, the
    /// next handle, from 48 fresh bytes, and the message cm, sw, next handle.
    pub fn commit(
        &self,
        o: Offer,
        request: &[u8],
        fresh: &[u8; 48],
    ) -> Result<(ShapedCommitted, Offer, Vec<u8>), Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let (x, row) = (&self.x, &self.x.g.row);
            let q = read_commit(row.t, request)?;
            if !(x.takes(&o, &q) & q.bound) {
                return Err(Abort::Refused);
            }
            let (tk, c) = (x.commit_token(&q, fresh), self.of(q.s));
            let mut highs = Wiped::new(Vec::with_capacity(row.level.k * row.attempts));
            let (mut nonces, mut ahead, mut good) =
                (Vec::with_capacity(row.attempts), Wiped::new(Vec::with_capacity(row.attempts)), true);
            for k in 0..row.attempts {
                let (y, a, drawn) = self.nonce(c, &tk, k, &mut highs.0);
                nonces.push(y);
                ahead.0.push(a);
                good &= drawn;
            }
            if !ct::open(good) {
                return Err(Abort::Nobody);
            }
            let sd = cut::<48>(&f(&x.share.key.0, TAG, 2, 1, &tk).0[0], 0);
            let (cm, mut out) = x.padded(&sd.0[..], &highs.0);
            let (next, hd) = x.offer(fresh);
            // The reply and the next handle are sent.
            ct::open_slice(&out);
            ct::open_slice(&hd);
            out.extend_from_slice(&hd);
            let state =
                Committed { owner: o.owner, hd: q.hd, s: q.s, handles: q.handles, tk, nonces, sd, cm };
            Ok((ShapedCommitted { c: state, ahead }, next, out))
        })
    }

    /// Reads a Reveal request for a state, as Signer::read_reveal does.
    pub fn read_reveal(&self, c: ShapedCommitted, request: &[u8]) -> Result<ShapedPending, Abort> {
        Ok(ShapedPending { q: self.x.read_reveal(c.c, request)?, ahead: c.ahead })
    }
    /// Reveal, on the key, signer set, context and message that the application approved, as Signer::reveal does.
    pub fn reveal(
        &self,
        q: ShapedPending,
        gid: &Digest,
        signers: Parties,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<(ShapedRevealed, Vec<u8>), Abort> {
        let (r, value) = self.x.reveal(q.q, gid, signers, ctx, msg)?;
        Ok((ShapedRevealed { r, ahead: q.ahead }, value))
    }

    /// The accept bit of attempt k with the pick p, under the shaped test with 70 coins.
    #[inline(never)]
    fn bit(
        &self,
        r: &ShapedRevealed,
        share: &Pair,
        lb: &Digest,
        k: usize,
        p: &Pick,
        trials: &[u64; BITS],
    ) -> u8 {
        let (g, key) = (&self.x.g, &self.x.share.key.0);
        let w = times(&g.row.level, &p.c, share);
        let e = math::exponent(&g.row, &w.0, &r.r.c.nonces[k].0, r.ahead.0[k]);
        let label: Digest = h(&g.row, b"coin").part(&r.r.c.tk).part(lb).word(k as u16).public();
        let words = coins(key, &label, BITS);
        u8::from(math::accept(trials, e, &words.0))
    }
    /// The accept bits of all attempts, which are public from here on.
    fn bits(&self, r: &ShapedRevealed, lb: &Digest, picks: &[Option<Pick>]) -> Vec<u8> {
        let row = &self.x.g.row;
        let (c, trials) = (self.of(r.r.s), math::powers(u128::from(row.z(0)) << math::up(row)));
        let mut bits = vec![0u8; picks.len()];
        for k in 0..picks.len() {
            if let Some(p) = &picks[k] {
                bits[k] = self.bit(r, &c.share.0, lb, k, p, &trials);
            }
        }
        ct::open_slice(&bits);
        bits
    }

    /// Sign, in the masked form: the accept bits, then a masked response for each attempt that this party accepts.
    pub fn sign(&self, r: ShapedRevealed, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let row = &self.x.g.row;
            if (row.form() != Form::Masked) | row.wanted {
                return Err(Abort::Refused);
            }
            let (picks, lb) = self.x.steer(&r.r, request)?;
            Ok(self.signed(&r, &lb, &picks))
        })
    }
    /// Sign under the option of wanted attempts (V23): the request ends with the list of wanted attempts, and an
    /// attempt that is not wanted gets the bit 0 with no coin drawn. It gives the value and the picks for the
    /// coordinator beside this signer.
    pub fn sign_wanted(&self, r: ShapedRevealed, request: &[u8]) -> Result<(Vec<u8>, Picks), Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let row = &self.x.g.row;
            let len = row.attempts.div_ceil(8);
            if !row.wanted {
                return Err(Abort::Refused);
            }
            if request.len() < len {
                return Err(Abort::Malformed);
            }
            let at = request.len() - len;
            let want = read_want(request, at, row.attempts, Abort::Malformed)?;
            let (mut all, lb) = self.x.steer(&r.r, &request[..at])?;
            keep(&want, &mut all);
            let value = self.signed(&r, &lb, &all);
            let (gid, rr) = (self.x.g.gid, r.r);
            Ok((value, Picks { gid, mu: rr.mu, cms: rr.cms, sum: rr.sum, all }))
        })
    }
    /// The accept bits of the attempts that have a pick, then a masked response for each bit that is set.
    fn signed(&self, r: &ShapedRevealed, lb: &Digest, picks: &[Option<Pick>]) -> Vec<u8> {
        let row = &self.x.g.row;
        let bits = self.bits(r, lb, picks);
        let share = &self.of(r.r.s).share;
        let mut out = Vec::with_capacity(row.attempts.div_ceil(8) + row.response_len() * row.attempts);
        out.extend_from_slice(&pack::put_codes(&bits, 1));
        self.x.answers(&share.0, r.r.s, lb, &bits, picks, &r.r.c.nonces, &mut out);
        out
    }
    /// Sign, where accept bits go first: the bits alone. The state waits for Respond, which Signer::respond_to serves.
    pub fn flag(&self, r: ShapedRevealed, request: &[u8]) -> Result<(Flagged, Vec<u8>), Abort> {
        ct::wiped!(crate::wipe::STEP, {
            if self.x.g.row.form() != Form::Flags {
                return Err(Abort::Refused);
            }
            let (picks, lb) = self.x.steer(&r.r, request)?;
            let bits = self.bits(&r, &lb, &picks);
            let out = pack::put_codes(&bits, 1);
            let c = r.r.c;
            Ok((Flagged { owner: c.owner, hd: c.hd, s: r.r.s, lb, nonces: c.nonces, picks, bits }, out))
        })
    }
    /// Respond, where accept bits go first, as Signer::respond_to does.
    pub fn respond_to(&self, fl: Flagged, request: &[u8]) -> Result<Vec<u8>, Abort> {
        self.x.respond_to(fl, request)
    }

    /// Two signers: reads the peer's request for a state, as Signer::read_pair does.
    pub fn read_pair(&self, c: ShapedCommitted, request: &[u8]) -> Result<(ShapedPending, Vec<u8>), Abort> {
        let (q, other) = self.x.read_pair(c.c, request)?;
        Ok((ShapedPending { q, ahead: c.ahead }, other))
    }
    /// Two signers: Reveal and Sign at once, for the peer in the masked form, as Signer::reveal_and_sign does.
    pub fn reveal_and_sign(
        &self,
        q: ShapedPending,
        gid: &Digest,
        signers: Parties,
        ctx: &[u8],
        msg: &[u8],
        other: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let (r, value, request) = self.x.reveal_early(q.q, gid, signers, ctx, msg, other)?;
            Ok(pack::join(&value.0, &self.sign(ShapedRevealed { r, ahead: q.ahead }, &request.0)?))
        })
    }
    /// The same where accept bits go first, as Signer::reveal_and_flag does.
    pub fn reveal_and_flag(
        &self,
        q: ShapedPending,
        gid: &Digest,
        signers: Parties,
        ctx: &[u8],
        msg: &[u8],
        other: &[u8],
    ) -> Result<(Flagged, Vec<u8>), Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let (r, value, request) = self.x.reveal_early(q.q, gid, signers, ctx, msg, other)?;
            let (flagged, bits) = self.flag(ShapedRevealed { r, ahead: q.ahead }, &request.0)?;
            Ok((flagged, pack::join(&value.0, &bits)))
        })
    }
}

/// The constants of the share of i in s.
fn constants(x: &Signer, s: Parties) -> Constants {
    let share = x.share.scaled(&x.g.row, s);
    let gram = math::gram_of(&share.0);
    let kappa = Wiped::new(math::half_log_det(&x.g.row, &gram.0));
    Constants { s, share, gram, kappa }
}

#[cfg(test)]
mod tests;
