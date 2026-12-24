//! A party's steps in the forms with one round after the message. A commitment, made ahead for a named signer set, holds
//! K nonces and m columns, and the message selects small digits that mix the columns into each nonce. In the stamped
//! form Bind runs ahead too, and the signature verifies under a context that a stamp of 66 bytes heads. The plain form
//! has no Bind and no stamp.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::arith::Pair;
use crate::arith::add_times;
use crate::arith::image;
use crate::content;
use crate::content::CONTEXT;
use crate::content::Content;
use crate::content::STAMP;
use crate::content::opened;
use crate::content::total_len;
use crate::ext;
use crate::fips::Poly;
use crate::frame::NONCE;
use crate::frame::TAG;
use crate::frame::h;
use crate::hash::f;
use crate::pack;
use crate::pack::Reader;
use crate::params::Form;
use crate::sample::gaussian;
use crate::session::Offer;
use crate::session::Owner;
use crate::session::Signer;
use crate::session::approves;
use crate::session::challenges;
use crate::sets;
use crate::steer::Pick;
use crate::wipe::Wiped;
use crate::wipe::cut;
use core::hint::black_box;
use gauss::Shape;

/// What the states keep of a commitment.
struct Token {
    owner: Owner,
    hd: Digest,
    tk: Digest,
    s: Parties,
    /// The nonces that the rejection test reads.
    cores: Vec<Wiped<Pair>>,
    /// The first part of each nonce with its free part, and the transform of the first part of each column.
    sums: Wiped<Vec<Poly>>,
    columns: Wiped<Vec<Poly>>,
}
/// The state after Commit.
pub struct Drawn {
    x: Token,
    sd: Wiped<[u8; 48]>,
    cm: Digest,
}
/// A commitment with the list of digests and the total as the request gave them.
pub struct Bound {
    x: Token,
    listed: Vec<u8>,
}
/// A Sign request that has passed its tests, for the application to approve.
pub struct Asked {
    b: Bound,
    c: Content,
    ctx: Vec<u8>,
    msg: Vec<u8>,
}
impl Asked {
    /// The signer set.
    pub fn signers(&self) -> Parties {
        self.b.x.s
    }
    /// The context string, less the stamp.
    pub fn ctx(&self) -> &[u8] {
        &self.ctx
    }
    /// The message.
    pub fn msg(&self) -> &[u8] {
        &self.msg
    }
}

/// Whether sig is a stamp and then a signature in the format of ML-DSA-87 under the context that the stamp heads. The
/// verifier supplies ctx itself; a stock verifier that fixes its context refuses such an output. The key is narrower
/// than an ML-DSA-87 key, and is not a category 5 key.
pub fn verify_stamped(pk: &[u8], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    sig.len() == STAMP + crate::params::SIGNATURE
        && ctx.len() <= CONTEXT
        && ext::verify_stock(mldsa::Set::MlDsa87, pk, &pack::join(&sig[..STAMP], ctx), msg, &sig[STAMP..])
}

fn shift(bits: u32, w: &mut [Poly]) {
    for p in 0..256 * w.len() {
        w[p / 256][p % 256] >>= bits;
    }
}

impl Signer {
    fn token(&self, hd: &Digest, salt: &Key, s: Parties) -> Digest {
        h(&self.g.row, b"token").part(&self.g.gid).word(self.share.i).part(hd).part(salt).word(s).public()
    }
    fn draw(&self, tk: &Digest, index: usize, shape: &Shape) -> (Wiped<Pair>, bool) {
        let label: Digest = h(&self.g.row, b"nonce").part(tk).word(index as u16).public();
        gaussian(&self.g.row.level, shape, &self.share.key.0, NONCE, &label)
    }
    /// Appends the image of x less its low bits.
    fn put_image(&self, x: &Pair, low: u32, out: &mut Vec<u8>) {
        let mut w = image(&self.g.a, x);
        shift(low, &mut w.0);
        pack::put(out, &w.0, 23 - low);
    }
    /// Draws nonce k and its free part, and says whether both draws are good.
    fn put_nonce(&self, k: usize, x: &mut Token, out: &mut Vec<u8>) -> bool {
        let (core, one) = self.draw(&x.tk, k, &self.g.nonce[0]);
        let (mut sum, two) = self.draw(&x.tk, 4096 + k, &self.g.wide[0]);
        add_times(1, &core.0.one, &mut sum.0.one);
        add_times(1, &core.0.two, &mut sum.0.two);
        self.put_image(&sum.0, 13, out);
        x.sums.0.extend_from_slice(&sum.0.one);
        x.cores.push(core);
        one & two
    }
    /// Draws column a, and says whether the draw is good.
    fn put_column(&self, a: usize, x: &mut Token, out: &mut Vec<u8>) -> bool {
        let (column, good) = self.draw(&x.tk, 8193 + a, &self.g.wide[1]);
        self.put_image(&column.0, 5, out);
        content::put_transforms(&column.0.one, &mut x.columns.0);
        good
    }
    /// The commitment, and whether all draws are good. The one test of the caller does not show which draw failed.
    #[inline(never)]
    fn put_draws(&self, x: &mut Token, out: &mut Vec<u8>) -> bool {
        let mut good = true;
        for k in 0..self.g.row.attempts {
            good = black_box(good & self.put_nonce(k, x, out));
        }
        for a in 0..self.g.row.bases.len() {
            good = black_box(good & self.put_column(a, x, out));
        }
        good
    }

    /// Commit, for a named signer set. It gives the state, the next handle, from 48 fresh bytes, and the message cm,
    /// commitment, next handle.
    pub fn commit_once(
        &self,
        o: Offer,
        request: &[u8],
        fresh: &[u8; 48],
    ) -> Result<(Drawn, Offer, Vec<u8>), Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let (g, row, i) = (&self.g, &self.g.row, self.share.i);
            let mut r = Reader::new(Abort::Malformed);
            let hd: Digest = r.array(request)?;
            let salt: Key = r.array(request)?;
            let s = r.word(request)?;
            r.done(request)?;
            if !sets::quorum(row.t, row.n, s, i) {
                return Err(Abort::Malformed);
            }
            if !crate::wipe::same(&hd, &o.hd) || !self.owns(&o.owner) || row.bases.is_empty() || row.bound {
                return Err(Abort::Refused);
            }
            let tk = self.token(&hd, &salt, s);
            let sums = Wiped::new(Vec::with_capacity(row.level.l * row.attempts));
            let columns = Wiped::new(Vec::with_capacity(row.level.l * row.bases.len()));
            let mut x = Token { owner: o.owner, hd, tk, s, cores: Vec::new(), sums, columns };
            let sd = cut::<48>(&f(&self.share.key.0, TAG, 3, 1, &tk).0[0], 0);
            let mut cm = [0; 64];
            cm.copy_from_slice(&opened(g, i, &sd.0[..]).0[..64]);
            let mut out = Wiped::new(Vec::with_capacity(128 + total_len(row)));
            out.0.extend_from_slice(&cm);
            if !ct::open(self.put_draws(&mut x, &mut out.0)) {
                return Err(Abort::Nobody);
            }
            let (next, handle) = self.offer(fresh);
            Ok((Drawn { x, sd, cm }, next, pack::join(&out.0, &handle)))
        })
    }

    /// Bind, in the stamped form, fixes the list of digests and the total (V13), and gives the seed of the pad.
    pub fn bind(&self, d: Drawn, request: &[u8]) -> Result<(Bound, Vec<u8>), Abort> {
        ct::wiped!(crate::wipe::SMALL, {
            let row = &self.g.row;
            let mut r = Reader::new(Abort::Malformed);
            let hd: Digest = r.array(request)?;
            let listed = r.take(request, 64 * usize::from(row.t) + total_len(row))?;
            r.done(request)?;
            let at = 64 * sets::place(d.x.s, self.share.i);
            if hd != d.x.hd || !self.owns(&d.x.owner) || row.form() != Form::Stamped {
                return Err(Abort::Refused);
            }
            if !crate::wipe::same(&listed[at..at + 64], &d.cm) {
                return Err(Abort::Coordinator);
            }
            let sd = d.sd.0.to_vec();
            Ok((Bound { x: d.x, listed }, sd))
        })
    }

    /// The digest of the batch, if each seed opens its digest (V15), as the coordinator has tested.
    fn digest(&self, b: &Bound, sds: &[u8]) -> Result<Digest, Abort> {
        let (dg, failed) = content::opened_batch(&self.g, b.x.s, &b.listed, sds);
        if failed == 0 { Ok(dg) } else { Err(Abort::Coordinator) }
    }
    /// Reads a Sign request of the stamped form, and runs the tests that come before the approval: the seeds, and the
    /// content (V22). It reads no secret.
    pub fn ask(&self, b: Bound, request: &[u8]) -> Result<Asked, Abort> {
        let mut r = Reader::new(Abort::Malformed);
        let hd: Digest = r.array(request)?;
        let sds = r.take(request, 48 * usize::from(self.g.row.t))?;
        let ctr = r.word(request)?;
        let len = usize::from(r.byte(request)?);
        let ctx = r.take(request, len)?;
        let msg = r.rest(request)?;
        if len > CONTEXT {
            return Err(Abort::Malformed);
        }
        if hd != b.x.hd || !self.owns(&b.x.owner) {
            return Err(Abort::Refused);
        }
        let c = content::stamped(&self.g, &self.digest(&b, &sds)?, ctr, &ctx, &msg);
        if c.passes { Ok(Asked { b, c, ctx, msg }) } else { Err(Abort::Refused) }
    }
    /// Reads a Sign request of the plain form, and runs the tests that come before the approval: the own digest in the
    /// list (V13), and the content (V22). It reads no secret, and the seed sd never leaves.
    pub fn ask_plain(&self, d: Drawn, request: &[u8]) -> Result<Asked, Abort> {
        let (g, row) = (&self.g, &self.g.row);
        let mut r = Reader::new(Abort::Malformed);
        let hd: Digest = r.array(request)?;
        let listed = r.take(request, 64 * usize::from(row.t) + total_len(row))?;
        let salt = r.take(request, 32)?;
        let len = usize::from(r.byte(request)?);
        let ctx = r.take(request, len)?;
        let msg = r.rest(request)?;
        let at = 64 * sets::place(d.x.s, self.share.i);
        if hd != d.x.hd || !self.owns(&d.x.owner) || row.form() != Form::Plain {
            return Err(Abort::Refused);
        }
        if !crate::wipe::same(&listed[at..at + 64], &d.cm) {
            return Err(Abort::Coordinator);
        }
        let mu = g.mu(&ctx, &msg);
        let c = content::plain(g, &content::batch_digest(g, d.x.s, &listed, &mu), &salt, &mu);
        if c.passes { Ok(Asked { b: Bound { x: d.x, listed }, c, ctx, msg }) } else { Err(Abort::Refused) }
    }

    /// The secret coin by which one commitment in 4,096 gives no response: 0 then, and 1 otherwise.
    #[inline(never)]
    fn stays(&self, tk: &Digest) -> u8 {
        let b = f(&self.share.key.0, TAG, 2, 1, tk);
        let x = u32::from(b.0[0][0] | (b.0[0][1] & 15));
        (black_box(x.wrapping_neg()) >> 31) as u8
    }
    /// The accept bits, which read the cores of the nonces, times the coin.
    #[inline(never)]
    fn core_bits(
        &self,
        x: &Token,
        share: &Pair,
        lb: &Digest,
        picks: &[Option<Pick>],
        stays: u8,
    ) -> Wiped<Vec<u8>> {
        let mut bits = Wiped::new(vec![0; picks.len()]);
        for k in 0..picks.len() {
            if let Some(p) = &picks[k] {
                bits.0[k] = stays & self.accept(share, &x.tk, lb, k, p, &x.cores[k].0);
            }
        }
        bits
    }
    /// The first part of the nonce of attempt k: its core, its free part and the digits times the columns.
    fn mixed(&self, a: &Asked, k: usize) -> Wiped<Pair> {
        let (l, m) = (self.g.row.level.l, self.g.row.bases.len());
        let mut y = Wiped::new(Pair { one: Vec::with_capacity(l), two: Vec::new() });
        y.0.one.extend_from_slice(&content::mix(&a.c.digits[m * k..m * (k + 1)], &a.b.x.columns.0, l).0);
        add_times(1, &a.b.x.sums.0[l * k..l * (k + 1)], &mut y.0.one);
        y
    }
    #[inline(never)]
    fn put_response(
        &self,
        a: &Asked,
        share: &Pair,
        lb: &Digest,
        k: usize,
        pick: &Option<Pick>,
        out: &mut Vec<u8>,
    ) {
        if let Some(p) = pick {
            self.respond(share, a.b.x.s, lb, k, &p.c, &self.mixed(a, k).0, out);
        }
    }
    /// Sign, on the key, signers, context and message that the application approved (V14). The key must be this
    /// signer's, and the request must carry the rest. It gives the accept bits, then a masked response for each
    /// attempt that this party accepts.
    pub fn sign_once(
        &self,
        a: Asked,
        gid: &Digest,
        signers: Parties,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let (g, row) = (&self.g, &self.g.row);
            if !self.serves(gid, &a.b.x.owner) || !approves(signers, ctx, msg, a.b.x.s, &a.ctx, &a.msg) {
                return Err(Abort::Refused);
            }
            let picks = content::picks(g, &a.b.listed[64 * usize::from(row.t)..], &a.c);
            let (lb, share) = (challenges(g, &a.c.ssid, &picks), self.share.scaled(row, a.b.x.s));
            let bits = self.core_bits(&a.b.x, &share.0, &lb, &picks, self.stays(&a.b.x.tk));
            ct::open_slice(&bits.0);
            let mut out = Vec::with_capacity(row.attempts.div_ceil(8) + row.response_len() * row.attempts);
            out.extend_from_slice(&pack::put_codes(&bits.0, 1));
            for k in 0..row.attempts {
                if bits.0[k] == 1 {
                    self.put_response(&a, &share.0, &lb, k, &picks[k], &mut out);
                }
            }
            Ok(out)
        })
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::{Batch, KeyGen, Next, Relay, Suite};

    /// The two signers of a key of 2 of 2.
    pub(crate) fn signers() -> Vec<Signer> {
        let seeds = [[1; 32], [2; 32]];
        let description = crate::describe(
            Suite::Stamped87,
            false,
            2,
            b"",
            &seeds.map(|s| crate::identity_key(&s).unwrap()),
        );
        let mut relay = Relay::new(&description).unwrap();
        let (mut runs, mut sent): (Vec<_>, Vec<_>) =
            seeds.iter().map(|s| KeyGen::start(s, &description, s).unwrap()).unzip();
        while !runs.is_empty() {
            let replies = relay.round(&sent).unwrap();
            sent.clear();
            for (run, reply) in core::mem::take(&mut runs).into_iter().zip(replies) {
                match run.reply(&reply).unwrap() {
                    Next::Round(run, message) => {
                        runs.push(*run);
                        sent.push(message)
                    }
                    Next::Certified(message) => sent.push(message),
                }
            }
        }
        let data = relay.finish(&sent).unwrap();
        seeds.iter().map(|s| Signer::recover(s, &description, &data).unwrap()).collect()
    }

    /// The first signer's state after Bind in a session on this salt, and its Sign request for the message m.
    fn bound(all: &[Signer], salt: Key) -> (Bound, Vec<u8>) {
        let g = all[0].group();
        let (offers, handles): (Vec<_>, Vec<_>) = all.iter().map(|p| p.offer(&[3; 48])).unzip();
        let (batch, asked) = Batch::begin(g, 3, &handles, &[salt, [0; 32]]).unwrap();
        let each = all.iter().zip(offers).zip(asked);
        let made = each.map(|((p, o), q)| p.commit_once(o, &q, &[4; 48]).unwrap());
        let (drawn, values): (Vec<_>, Vec<_>) = made.map(|x| (x.0, x.2)).unzip();
        let listed = batch.committed(g, &values).unwrap().0;
        let each = all.iter().zip(drawn).zip(listed.bind());
        let (mut bound, values): (Vec<_>, Vec<_>) = each.map(|((p, d), q)| p.bind(d, &q).unwrap()).unzip();
        (bound.remove(0), listed.bound(g, &values).unwrap().sign(g, b"", b"m").ok().unwrap().1.remove(0))
    }

    #[test]
    fn a_signer_obeys_its_coin() {
        let all = signers();
        let hd = all[0].offer(&[3; 48]).0.hd;
        let salts = (0..1u32 << 17).map(|x| [x.to_le_bytes(); 8].concat().try_into().unwrap());
        // The coin is twelve bits of F at counter 2, and counter 3 gives the seed that Bind sends.
        let bits = |salt: &Key, counter| {
            let b = f(&all[0].share.key.0, TAG, counter, 1, &all[0].token(&hd, salt, 3));
            u16::from_le_bytes([b.0[0][0], b.0[0][1]]) % 4096
        };
        let quits = |salt: &Key| {
            let quits = all[0].stays(&all[0].token(&hd, salt, 3)) == 0;
            assert_eq!(quits, bits(salt, 2) == 0);
            quits
        };
        let quitting: Vec<Key> = salts.filter(quits).collect();
        assert!((16..=48).contains(&quitting.len()), "32 of 2^17 coins fall in the mean");
        let sent = &bound(&all, quitting[0]).1[64..66];
        assert_eq!(u16::from_le_bytes([sent[0], sent[1]]) % 4096, bits(&quitting[0], 3));
        assert_ne!(bits(&quitting[0], 3), 0);
        let reply = |salt| {
            let (b, request) = bound(&all, salt);
            {
                let a = all[0].ask(b, &request).unwrap();
                let (s, ctx, msg) = (a.signers(), a.ctx().to_vec(), a.msg().to_vec());
                all[0].sign_once(a, &all[0].g.gid, s, &ctx, &msg).unwrap()
            }
        };
        assert_eq!(reply(quitting[0]), [0]);
        assert!(reply([9; 32]).len() > 1);
    }

    #[test]
    fn a_signer_refuses_digits_that_are_not_narrow() {
        let all = signers();
        let (b, mut request) = bound(&all, [9; 32]);
        let dg = all[0].digest(&b, &request[64..160]).unwrap();
        let wide = |ctr: &u16| {
            let c = content::stamped(&all[0].g, &dg, *ctr, b"", b"m");
            c.ssid[0] == 0 && !c.passes
        };
        let ctr = (0..1 << 14).find(wide).unwrap();
        assert!(all[0].ask(b, &request).is_ok());
        request[160..162].copy_from_slice(&ctr.to_le_bytes());
        assert_eq!(all[0].ask(bound(&all, [9; 32]).0, &request).err(), Some(Abort::Refused));
    }
}
