//! The coordinator of the forms with one round after the message. A batch of commitments is made ahead, and serves one
//! message. Each step takes the state that the step before it left.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::arith::add_mod;
use crate::content;
use crate::content::CONTEXT;
use crate::content::Content;
use crate::content::total_len;
use crate::coordinator::signature;
use crate::fips::Poly;
use crate::group::Group;
use crate::pack;
use crate::pack::Reader;
use crate::params::Form;
use crate::sets;
use crate::steer;
use crate::steer::Pick;

/// A batch whose Commit requests are out.
pub struct Batch {
    /// The key under which the batch began. Each call refuses the group of another.
    gid: Digest,
    s: Parties,
    signers: Vec<Party>,
    handles: Vec<Vec<u8>>,
}
/// A batch with its list of digests and its total.
pub struct Listed {
    b: Batch,
    listed: Vec<u8>,
}
/// A bound batch, which waits for a message.
pub struct Ready {
    l: Listed,
    sds: Vec<u8>,
    dg: Digest,
}
/// A refusal of Ready::sign, with the batch, which is unused.
pub struct Unsigned {
    /// The batch.
    pub ready: Box<Ready>,
    /// Why it was refused.
    pub abort: Abort,
}
/// A batch whose Sign requests are out.
pub struct Signing {
    l: Listed,
    c: Content,
    /// The context, with the stamp at its head if there is one.
    ctx: Vec<u8>,
    msg: Vec<u8>,
}

/// Names the first signer whose value has another length, unless a value is empty.
fn sized(signers: &[Party], values: &[Vec<u8>], len: usize) -> Result<(), Abort> {
    if values.len() != signers.len() {
        return Err(Abort::Refused);
    }
    let mut failed = 0;
    for m in 0..values.len() {
        if failed == 0 && values[m].len() != len {
            failed = signers[m];
        }
    }
    if failed == 0 { Ok(()) } else { Err(pack::excused(Abort::Party(failed), values)) }
}
/// Each handle, followed by the body.
fn requests(handles: &[Vec<u8>], body: &[u8]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for m in 0..handles.len() {
        out.push(pack::join(&handles[m], body));
    }
    out
}

impl Batch {
    /// A batch of the signer set s, on the handles that the signers offered, in order, with a fresh salt for each. It
    /// gives the Commit requests.
    pub fn begin(
        g: &Group,
        s: Parties,
        handles: &[Vec<u8>],
        salts: &[Key],
    ) -> Result<(Self, Vec<Vec<u8>>), Abort> {
        let (row, signers) = (&g.row, sets::members(s));
        let inside = sets::size(s) == row.t && sets::place(s, row.n + 1) == usize::from(row.t);
        if row.bases.is_empty() || !inside || salts.len() != signers.len() {
            return Err(Abort::Refused);
        }
        sized(&signers, handles, 64)?;
        let mut out = Vec::new();
        for m in 0..signers.len() {
            out.push(pack::join(&pack::join(&handles[m], &salts[m]), &s.to_le_bytes()));
        }
        Ok((Self { gid: g.gid, s, signers, handles: handles.to_vec() }, out))
    }
    /// Takes the Commit values, and gives each signer's next handle.
    pub fn committed(self, g: &Group, values: &[Vec<u8>]) -> Result<(Listed, Vec<Vec<u8>>), Abort> {
        if self.gid != g.gid {
            return Err(Abort::Refused);
        }
        let len = total_len(&g.row);
        sized(&self.signers, values, 128 + len)?;
        let (mut listed, mut all, mut next) = (Vec::new(), Vec::new(), Vec::new());
        for m in 0..values.len() {
            listed.extend_from_slice(&values[m][..64]);
            all.push(values[m][64..64 + len].to_vec());
            next.push(values[m][64 + len..].to_vec());
        }
        listed.extend_from_slice(&content::total(&g.row, &all));
        Ok((Listed { b: self, listed }, next))
    }
}

impl Listed {
    /// The Bind requests of the stamped form.
    pub fn bind(&self) -> Vec<Vec<u8>> {
        requests(&self.b.handles, &self.listed)
    }
    /// Takes the Bind values, and names a signer whose seed does not open its digest, unless a value is empty.
    pub fn bound(self, g: &Group, values: &[Vec<u8>]) -> Result<Ready, Abort> {
        if self.b.gid != g.gid || g.row.form() != Form::Stamped {
            return Err(Abort::Refused);
        }
        sized(&self.b.signers, values, 48)?;
        let mut sds = Vec::new();
        for m in 0..values.len() {
            sds.extend_from_slice(&values[m]);
        }
        let (dg, failed) = content::opened_batch(g, self.b.s, &self.listed, &sds);
        if failed == 0 { Ok(Ready { l: self, sds, dg }) } else { Err(Abort::Party(failed)) }
    }
    /// The plain Sign requests, for 32 fresh bytes, a context and a message. About 2^17 salts are tried.
    pub fn sign_plain(
        self,
        g: &Group,
        salt: &Key,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<(Signing, Vec<Vec<u8>>), Abort> {
        if self.b.gid != g.gid || g.row.form() != Form::Plain || ctx.len() > 255 {
            return Err(Abort::Refused);
        }
        let mu = g.mu(ctx, msg);
        let c = search_salt(g, &content::batch_digest(g, self.b.s, &self.listed, &mu), salt, &mu);
        if !c.passes {
            return Err(Abort::Nobody);
        }
        let head = pack::join(&self.listed, &c.key);
        Ok(signing(self, c, head, ctx, msg))
    }
}

/// The salt with count added to its last eight bytes.
fn counted_up(salt: &Key, count: u64) -> Vec<u8> {
    let mut last = [0; 8];
    last.copy_from_slice(&salt[24..]);
    pack::join(&salt[..24], &u64::from_le_bytes(last).wrapping_add(count).to_le_bytes())
}
/// The content of the first salt that passes, or that of the last one among 2^26.
fn search_salt(g: &Group, dg: &Digest, salt: &Key, mu: &Digest) -> Content {
    let (mut c, mut count) = (content::plain(g, dg, salt, mu), 1);
    while !c.passes && count < 1 << 26 {
        c = content::plain(g, dg, &counted_up(salt, count), mu);
        count += 1;
    }
    c
}
/// The Sign requests for a content that passes: head, then the context and the message.
fn signing(l: Listed, c: Content, head: Vec<u8>, ctx: &[u8], msg: &[u8]) -> (Signing, Vec<Vec<u8>>) {
    let mut body = head;
    body.push(ctx.len() as u8);
    body.extend_from_slice(ctx);
    body.extend_from_slice(msg);
    let out = requests(&l.b.handles, &body);
    (Signing { l, ctx: pack::join(&c.stamp, ctx), c, msg: msg.to_vec() }, out)
}

/// The content of the first counter that passes, or that of the last counter.
fn search(g: &Group, dg: &Digest, ctx: &[u8], msg: &[u8]) -> Content {
    let (mut c, mut ctr) = (content::stamped(g, dg, 0, ctx, msg), 0);
    while !c.passes && ctr < u16::MAX {
        ctr += 1;
        c = content::stamped(g, dg, ctr, ctx, msg);
    }
    c
}
impl Ready {
    /// The Sign requests for a context of at most 189 bytes and a message. About 500 counters are tried. A longer
    /// context is refused, and the batch comes back with the refusal, unused.
    pub fn sign(self, g: &Group, ctx: &[u8], msg: &[u8]) -> Result<(Signing, Vec<Vec<u8>>), Unsigned> {
        if self.l.b.gid != g.gid || ctx.len() > CONTEXT {
            return Err(Unsigned { ready: Box::new(self), abort: Abort::Refused });
        }
        let c = search(g, &self.dg, ctx, msg);
        if !c.passes {
            return Err(Unsigned { ready: Box::new(self), abort: Abort::Nobody });
        }
        let head = pack::join(&self.sds, &c.stamp[64..]);
        Ok(signing(self.l, c, head, ctx, msg))
    }
}

/// The number of accept bits that are set, and whether each has a pick.
fn counted(bits: &[u8], picks: &[Option<Pick>]) -> (usize, bool) {
    let (mut count, mut fine) = (0, true);
    for k in 0..bits.len() {
        count += usize::from(bits[k]);
        fine &= bits[k] == 0 || picks[k].is_some();
    }
    (count, fine)
}
/// Adds the responses z to the sums of their attempts, and clears in every each attempt that has none.
fn add_responses(l: usize, bits: &[u8], z: &[Poly], sums: &mut [Vec<Poly>], every: &mut [u8]) {
    let mut at = 0;
    for k in 0..bits.len() {
        if bits[k] == 1 {
            add_mod(1, &z[at..at + l], &mut sums[k]);
            at += l;
        }
        every[k] &= bits[k];
    }
}
/// Reads the Sign value of signer j.
fn take(
    g: &Group,
    j: Party,
    b: &[u8],
    picks: &[Option<Pick>],
    sums: &mut [Vec<Poly>],
    every: &mut [u8],
) -> Result<(), Abort> {
    let (mut r, l) = (Reader::new(Abort::Party(j)), g.row.level.l);
    let bits = r.codes(b, 1, picks.len())?;
    let (count, fine) = counted(&bits, picks);
    let z = r.mod_q(b, l * count)?;
    r.done(b)?;
    if !fine {
        return Err(Abort::Party(j));
    }
    add_responses(l, &bits, &z, sums, every);
    Ok(())
}
/// The signature of an attempt, from the sum of the fresh offset and the responses.
fn combined(g: &Group, pick: &Option<Pick>, z: &mut [Poly], ctx: &[u8], msg: &[u8]) -> Option<Vec<u8>> {
    match pick {
        Some(p) => {
            add_mod(1, &steer::offset(&g.row.level, p.shift), z);
            signature(g, p, z, ctx, msg)
        }
        None => None,
    }
}
impl Signing {
    /// The signature of the first attempt that all signers answered and that combines.
    fn combine(
        &self,
        g: &Group,
        picks: &[Option<Pick>],
        sums: &mut [Vec<Poly>],
        every: &[u8],
    ) -> Option<Vec<u8>> {
        let mut found = None;
        for k in 0..picks.len() {
            if found.is_none() && every[k] == 1 {
                found = combined(g, &picks[k], &mut sums[k], &self.ctx, &self.msg);
            }
        }
        found
    }
    /// Takes the Sign values. It gives the signature, after its stamp if it has one, or None if no attempt combines.
    pub fn signed(self, g: &Group, values: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        let (row, signers) = (&g.row, &self.l.b.signers);
        if self.l.b.gid != g.gid || values.len() != signers.len() {
            return Err(Abort::Refused);
        }
        let picks = content::picks(g, &self.l.listed[64 * signers.len()..], &self.c);
        let (mut sums, mut every, mut failed) = (Vec::new(), vec![1; row.attempts], 0);
        for k in 0..row.attempts {
            sums.push(content::fresh(row, &self.c, k));
        }
        for m in 0..values.len() {
            let read = take(g, signers[m], &values[m], &picks, &mut sums, &mut every);
            failed = sets::first(failed, signers[m], matches!(read, Ok(())));
        }
        if failed != 0 {
            return Err(pack::excused(Abort::Party(failed), values));
        }
        match self.combine(g, &picks, &mut sums, &every) {
            Some(sig) => Ok(Some(pack::join(&self.c.stamp, &sig))),
            None => Ok(None),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_accept_bit_needs_a_pick() {
        let all = crate::once::tests::signers();
        let picks: Vec<Option<Pick>> = (0..8).map(|_| None).collect();
        let read =
            |b: &[u8]| take(all[0].group(), 2, b, &picks, &mut vec![vec![[0; 256]; 7]; 8], &mut [1; 8]);
        assert_eq!(read(&[0]), Ok(()));
        assert_eq!(read(&[&[1][..], &[0; 5152]].concat()), Err(Abort::Party(2)));
    }

    #[test]
    fn a_refused_context_gives_the_batch_back() {
        let all = crate::once::tests::signers();
        let g = all[0].group();
        let (offers, handles): (Vec<_>, Vec<_>) = all.iter().map(|p| p.offer(&[3; 48])).unzip();
        let (batch, asked) = Batch::begin(g, 3, &handles, &[[0; 32]; 2]).unwrap();
        let each = all.iter().zip(offers).zip(asked);
        let made = each.map(|((p, o), q)| p.commit_once(o, &q, &[4; 48]).unwrap());
        let (drawn, values): (Vec<_>, Vec<_>) = made.map(|x| (x.0, x.2)).unzip();
        let listed = batch.committed(g, &values).unwrap().0;
        let each = all.iter().zip(drawn).zip(listed.bind());
        let seeds: Vec<_> = each.map(|((p, d), q)| p.bind(d, &q).unwrap().1).collect();
        let refused = listed.bound(g, &seeds).unwrap().sign(g, &[7; 190], b"m").err().unwrap();
        assert_eq!(refused.abort, Abort::Refused);
        assert!(refused.ready.sign(g, &[7; 189], b"m").is_ok());
    }

    #[test]
    fn a_signer_of_the_stamped_form_refuses_a_plain_request_that_passes() {
        let all = crate::once::tests::signers();
        let g = all[0].group();
        let (offers, handles): (Vec<_>, Vec<_>) = all.iter().map(|p| p.offer(&[3; 48])).unzip();
        let (batch, asked) = Batch::begin(g, 3, &handles, &[[0; 32]; 2]).unwrap();
        let each = all.iter().zip(offers).zip(asked);
        let made = each.map(|((p, o), q)| p.commit_once(o, &q, &[4; 48]).unwrap());
        let (mut drawn, values): (Vec<_>, Vec<_>) = made.map(|x| (x.0, x.2)).unzip();
        let (l, mu) = (batch.committed(g, &values).unwrap().0, g.mu(b"", b"m"));
        let c = search_salt(g, &content::batch_digest(g, 3, &l.listed, &mu), &[5; 32], &mu);
        let head = pack::join(&l.listed, &c.key);
        let asked = signing(l, c, head, b"", b"m").1;
        assert_eq!(all[0].ask_plain(drawn.remove(0), &asked[0]).err(), Some(Abort::Refused));
    }
}
