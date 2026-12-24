//! The public side of the five rounds, which parties, the coordinator and verifiers share: names, the record, the
//! certificate, the string of a run with its Load, and the coordinator.
use super::describe::Description;
use super::draw::hk;
use super::points::SHORT;
use super::record::Record;
use super::sets;
use super::store;
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Party;
use crate::ext;
use crate::ext::KEM;
use crate::ext::SIGNATURE;
use crate::group::Group;
use crate::pack::digest_at;
use crate::pack::join;
use crate::signer::Signer;
use crate::wipe::DEEP;
use crate::wipe::Wiped;
use crate::wipe::same;
use mldsa::Poly;
use mldsa::Xof;
use mldsa::ring;

/// The context of the signatures in a certificate.
pub(crate) const CONTEXT: &[u8] = b"glaze/certify";
/// The kind of a string of a run, under the host's keyed tag.
pub(crate) const OF_RUN: u8 = 1;
/// Bytes of a polynomial modulo q, and of a record before t: did, sid, lst, the salt and rho.
const PACKED: usize = 736;
const NAMES: usize = 288;

/// A place in a string whose length was tested.
pub(crate) struct Reader {
    pub at: usize,
}
impl Reader {
    pub(crate) fn take<'a>(&mut self, b: &'a [u8], len: usize) -> &'a [u8] {
        self.at += len;
        &b[self.at - len..self.at]
    }
}

/// A party in 2 bytes, and a set of parties in 8.
pub(crate) fn number(i: usize) -> [u8; 2] {
    (i as u16).to_le_bytes()
}
pub(crate) fn named(set: u32) -> [u8; 8] {
    u64::from(set).to_le_bytes()
}
/// The first N bytes of a hash, written in place in a holder.
pub(crate) fn secret<const N: usize>(x: Xof) -> Wiped<[u8; N]> {
    let mut out = Wiped::new([0; N]);
    x.finish().squeeze(&mut out.0[..]);
    out
}
/// The hash of a label, a name, sender, receiver and more, then an encapsulation.
pub(crate) fn keyed(
    label: &[u8],
    name: &Digest,
    from: usize,
    to: usize,
    more: &[u8],
    ct: &[u8],
    ss: &Key,
) -> Xof {
    hk(label).with(name).with(&number(from)).with(&number(to)).with(more).with(ct).with(ss)
}
/// The member of rank x mod h deals the seed of the set of h among n that stands at place x.
pub(crate) fn dealer(n: usize, set: u32) -> usize {
    let members = sets::members(set);
    members[sets::rank(sets::all(n), set) % members.len()]
}
/// (G0), on a description for runs.
pub(crate) fn for_runs(description: &[u8]) -> Result<Description, Abort> {
    let d = Description::read(description)?;
    if d.dealt { Err(Abort::Refused) } else { Ok(d) }
}
/// Whether j derives its point of the polynomial of i, as the T - 1 parties after i do. The others get it.
pub(crate) fn derives(d: &Description, i: usize, j: usize) -> bool {
    (j + d.class.n() - i) % d.class.n() < d.class.t()
}
/// Bytes of the point that i sends to j, of an opening and of a record.
pub(crate) fn sent_len(d: &Description, i: usize, j: usize) -> usize {
    if derives(d, i, j) { 0 } else { SHORT * d.class.l() }
}
pub(crate) fn opening_len(d: &Description) -> usize {
    PACKED * d.class.row.k2() + 32
}
fn record_len(d: &Description) -> usize {
    NAMES + PACKED * d.class.row.k2()
}
/// cm, sid and com.
pub(crate) fn coin(d: &Description, j: usize, coin: &[u8]) -> Digest {
    hk(b"coin").with(&d.did).with(&number(j)).with(coin).digest64()
}
pub(crate) fn view(d: &Description, listed: &[u8]) -> Digest {
    hk(b"view").with(&d.did).with(listed).digest64()
}
pub(crate) fn commitment(sid: &Digest, j: usize, opening: &[u8]) -> Digest {
    hk(b"commit").with(sid).with(&number(j)).with(opening).digest64()
}
/// (G3): whether each coin opens its commitment.
pub(crate) fn coins_open(d: &Description, listed: &[u8], coins: &[u8]) -> bool {
    let mut fine = true;
    for j in 0..d.class.n() {
        fine &= coin(d, j, &coins[64 * j..64 * j + 64])[..] == listed[64 * j..64 * j + 64];
    }
    fine
}
/// rho and the salt.
pub(crate) fn toss(d: &Description, sid: &Digest, coins: &[u8]) -> ([u8; 32], Digest) {
    let (mut stream, mut rho, mut salt) = (hk(b"toss").with(sid).with(coins).finish(), [0; 32], [0; 64]);
    stream.squeeze(&mut rho);
    stream.squeeze(&mut salt);
    (crate::rows::matrix_seed(&d.class.row, rho), salt)
}
/// Writes polynomials modulo q from place at on.
pub(crate) fn pack(x: &[Poly], out: &mut [u8], at: usize) {
    for j in 0..x.len() {
        mldsa::encode::pack(&x[j], 23, out, at + PACKED * j);
    }
}
/// The public polynomials from place at on, whose values may pass q.
fn unpack(b: &[u8], at: usize, count: usize) -> Vec<Poly> {
    let mut out = Vec::with_capacity(count);
    for j in 0..count {
        out.push(mldsa::encode::unpack(b, at + PACKED * j, 23));
    }
    out
}
/// Adds the image in an opening, if it opens the commitment and has values below q.
fn add_opening(sid: &Digest, j: usize, com: &[u8], op: &[u8], t: &mut [Poly]) -> bool {
    let image = unpack(op, 0, t.len());
    let fine = commitment(sid, j, op)[..] == *com && mldsa::verify::reduced(&image, t.len());
    if fine {
        for r in 0..t.len() {
            ring::add_assign(&mut t[r], &image[r]);
        }
    }
    fine
}
/// (G7) and the record of step 12, from the listed commitments and their openings.
pub(crate) fn record(
    d: &Description,
    sid: &Digest,
    rho: &[u8; 32],
    salt: &Digest,
    listed: &[u8],
    openings: &[u8],
) -> Result<Vec<u8>, Abort> {
    let (len, mut t, mut fine) = (opening_len(d), vec![[0u32; 256]; d.class.row.k2()], true);
    if openings.len() != len * d.class.n() {
        return Err(Abort::Malformed);
    }
    for j in 0..d.class.n() {
        fine &= add_opening(sid, j, &listed[64 * j..64 * j + 64], &openings[len * j..len * (j + 1)], &mut t);
    }
    if !fine {
        return Err(Abort::Nobody);
    }
    let lst = hk(b"list").with(sid).with(listed).digest64();
    let mut out = join(&join(&join(&join(&d.did, sid), &lst), salt), rho);
    out.resize(record_len(d), 0);
    pack(&t, &mut out, NAMES);
    Ok(out)
}
/// The name kid of a record, which stands for gid.
pub(crate) fn kid(record: &[u8]) -> Digest {
    hk(b"id").with(record).digest64()
}
/// What party j signs to certify a key.
pub(crate) fn certifies(kid: &Digest, j: usize) -> Vec<u8> {
    join(kid, &number(j))
}
/// The inner record, from a record of this description that passes the tests of a reader.
pub(crate) fn inner(d: &Description, record: &[u8]) -> Result<Record, Abort> {
    if record.len() != record_len(d) {
        return Err(Abort::Malformed);
    }
    let (t, mut rho) = (unpack(record, NAMES, d.class.row.k2()), [0; 32]);
    if !mldsa::verify::reduced(&t, t.len()) {
        return Err(Abort::Malformed);
    }
    if record[..64] != d.did {
        return Err(Abort::Refused);
    }
    rho.copy_from_slice(&record[256..NAMES]);
    Record::new(d, &digest_at(record, 64), &digest_at(record, 192), &rho, &t)
}
fn tag(kid: &Digest, i: usize, body: &[u8]) -> Wiped<Key> {
    secret(hk(b"store").with(kid).with(&number(i)).with(body))
}
/// The string of step 13.
pub(crate) fn string(kid: &Digest, i: usize, record: &[u8], body: &[u8]) -> Wiped<Vec<u8>> {
    let mut out = Wiped::new(Vec::with_capacity(2 + record.len() + body.len() + 32));
    out.0.extend_from_slice(&number(i));
    out.0.extend_from_slice(record);
    out.0.extend_from_slice(body);
    out.0.extend_from_slice(&tag(kid, i, body).0[..]);
    out
}
fn signed_by(d: &Description, kid: &Digest, j: usize, sig: &[u8]) -> bool {
    ext::verify(d.identity(j), CONTEXT, &certifies(kid, j), sig)
}
fn all_certify(d: &Description, kid: &Digest, certificate: &[u8]) -> bool {
    let mut fine = true;
    for j in 0..d.class.n() {
        fine = fine && signed_by(d, kid, j, &certificate[SIGNATURE * j..SIGNATURE * (j + 1)]);
    }
    fine
}
/// (G8).
fn certified(d: &Description, name: &Digest, record: &[u8], certificate: &[u8]) -> Result<Record, Abort> {
    let out = inner(d, record)?;
    if kid(record) != *name {
        return Err(Abort::Refused);
    }
    if certificate.len() != SIGNATURE * d.class.n() {
        return Err(Abort::Malformed);
    }
    if all_certify(d, name, certificate) { Ok(out) } else { Err(Abort::Nobody) }
}
/// The group of a record, for a coordinator or a relying party, if the record names the description that the caller
/// trusts, has the kid that the group uses, and all parties have certified it.
pub fn group(
    description: &[u8],
    kid: &Digest,
    record: &[u8],
    certificate: &[u8],
) -> Result<Box<Group>, Abort> {
    let d = for_runs(description)?;
    certified(&d, kid, record, certificate)?.group(kid)
}
/// Load: the key in the string that a run of party i left on disk under kid, beside the whole certificate. host_key is
/// the key of the host's tag. The host starts a Load, and no request does. A failed tag or Drawn is a fault.
pub fn load(
    description: &[u8],
    kid: &Digest,
    i: Party,
    string: &[u8],
    host_key: &Key,
    certificate: &[u8],
) -> Result<Signer, Abort> {
    ct::wiped!(DEEP, {
        let d = for_runs(description)?;
        let at = 2 + record_len(&d);
        let end = at + store::size(&d.class);
        if string.len() != end + 32 + store::SEAL {
            return Err(Abort::Malformed);
        }
        store::unseal(host_key, OF_RUN, string)?;
        ct::open_slice(&string[..at]);
        if string[..2] != i.to_le_bytes() {
            return Err(Abort::Refused);
        }
        let known = certified(&d, kid, &string[2..at], certificate)?;
        if !same(&tag(kid, usize::from(i), &string[at..end]).0[..], &string[end..end + 32]) {
            return Err(Abort::Fault);
        }
        store::load(&known, kid, usize::from(i), &string[at..end])
    })
}

/// The coordinator of a run. It holds no secret, and parties test all that it relays. No refusal names a party, but
/// for the place of an invalid key in a description.
pub struct Relay {
    d: Description,
    /// The values for all of each closed round.
    seen: Vec<Vec<u8>>,
    /// Bytes of the part from i to j in round 1, at place n i + j.
    parcels: Vec<usize>,
}
fn add_parcels(n: usize, set: u32, parcels: &mut [usize]) {
    let from = dealer(n, set);
    for j in 0..n {
        parcels[n * from + j] += 32 * ((set >> j) & 1) as usize;
    }
}
impl Relay {
    /// A coordinator for a description.
    pub fn new(description: &[u8]) -> Result<Relay, Abort> {
        let d = for_runs(description)?;
        let n = d.class.n();
        let (all, mut parcels) = (sets::subsets(sets::all(n), d.class.h()), vec![KEM + 32; n * n]);
        for x in 0..all.len() {
            add_parcels(n, all[x], &mut parcels);
        }
        Ok(Relay { d, seen: Vec::new(), parcels })
    }
    /// Bytes of the value for all in the open round.
    fn common_len(&self) -> usize {
        match self.seen.len() {
            3 => opening_len(&self.d),
            4 => SIGNATURE,
            _ => 64,
        }
    }
    /// Bytes of the part from i to j in the open round.
    fn part_len(&self, i: usize, j: usize) -> usize {
        if i == j {
            return 0;
        }
        match self.seen.len() {
            0 => self.parcels[self.d.class.n() * i + j],
            1 => 32,
            2 => sent_len(&self.d, i, j) + 32,
            _ => 0,
        }
    }
    fn message_len(&self, i: usize) -> usize {
        let mut sum = self.common_len();
        for j in 0..self.d.class.n() {
            sum += self.part_len(i, j);
        }
        sum
    }
    fn all_fit(&self, messages: &[Vec<u8>]) -> bool {
        let mut fine = true;
        for i in 0..messages.len() {
            fine &= messages[i].len() == self.message_len(i);
        }
        fine
    }
    /// Appends the parts of the message of party i to the replies.
    fn hand_on(&self, i: usize, message: &[u8], out: &mut [Vec<u8>]) {
        let mut r = Reader { at: self.common_len() };
        for j in 0..out.len() {
            out[j].extend_from_slice(r.take(message, self.part_len(i, j)));
        }
    }
    /// Takes the messages of all parties, and gives each the values sent to all, then those sent to it. The replies
    /// to round 5 are the certificate.
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let n = self.d.class.n();
        if messages.len() != n || self.seen.len() >= 5 {
            return Err(Abort::Refused);
        }
        if !self.all_fit(messages) {
            return Err(Abort::Malformed);
        }
        let mut common = Vec::with_capacity(n * self.common_len());
        for i in 0..n {
            common.extend_from_slice(&messages[i][..self.common_len()]);
        }
        let mut out = vec![common.clone(); n];
        for i in 0..n {
            self.hand_on(i, &messages[i], &mut out);
        }
        self.seen.push(common);
        Ok(out)
    }
    /// The record with its name kid, from round 4 on. It counts only beside the certificate.
    pub fn record(&self) -> Result<(Vec<u8>, Digest), Abort> {
        if self.seen.len() < 4 {
            return Err(Abort::Refused);
        }
        let sid = view(&self.d, &self.seen[0]);
        let (rho, salt) = toss(&self.d, &sid, &self.seen[1]);
        let out = record(&self.d, &sid, &rho, &salt, &self.seen[2], &self.seen[3])?;
        let name = kid(&out);
        Ok((out, name))
    }
}
