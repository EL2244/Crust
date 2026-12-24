//! A party's steps in a signing session. Each step takes the state that the step before it left and uses it up,
//! whatever the result, so that no state serves twice.
use crate::Abort;
use crate::Digest;
use crate::Party;
use crate::accept;
use crate::ext;
use crate::ext::KEM;
use crate::group::Group;
use crate::group::HEAD;
use crate::hash;
use crate::pack;
use crate::pack::Reader;
use crate::padded;
use crate::params::ANSWERS;
use crate::params::HASH;
use crate::params::K;
use crate::params::L;
use crate::params::PIECE;
use crate::params::RESPONSE;
use crate::piece;
use crate::piece::Pair;
use crate::steer;
use crate::steer::Pick;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::same;
use crate::wipe::xor;
use mldsa::Poly;
use mldsa::SignedPoly;
use mldsa::ring;
use mldsa::wipe::StackWipe;

/// Bytes of stack that each step but reveal overwrites when it returns, since its secrets pass through the stack.
const STACK: usize = 1 << 18;

/// A party that holds a piece of a key.
pub struct Signer {
    g: Group,
    pub(crate) i: Party,
    piece: Wiped<Pair>,
    /// 32 bytes for each party j: the lasting key at j = i, and else the key of the pair.
    keys: Wiped<Vec<u8>>,
}

/// The key and the party that a state belongs to. No other signer takes it.
#[derive(Clone, Copy)]
struct Owner {
    gid: Digest,
    i: Party,
}

/// The state after Commit: the nonces and the seed of their pads.
pub struct Committed {
    owner: Owner,
    token: Wiped<Digest>,
    nonces: Vec<Wiped<Pair>>,
    seed: Wiped<[u8; 48]>,
    digest: Digest,
}

/// The state after Reveal.
pub struct Revealed {
    c: Committed,
    mu: Digest,
    pub(crate) session: Digest,
    digests: Vec<u8>,
    sum: Vec<u8>,
}

/// The state after the accept bits.
pub struct Flagged {
    owner: Owner,
    label: Digest,
    nonces: Vec<Wiped<Pair>>,
    picks: Vec<Option<Pick>>,
    bits: Wiped<Vec<u8>>,
}

/// For each attempt, a byte that says whether it has a challenge, then its commitment hash or zeros.
fn hashes(picks: &[Option<Pick>]) -> Vec<u8> {
    let mut out = vec![0; (1 + HASH) * picks.len()];
    for k in 0..picks.len() {
        if let Some(p) = &picks[k] {
            let at = (1 + HASH) * k;
            out[at] = 1;
            out[at + 1..at + 1 + HASH].copy_from_slice(&p.hash);
        }
    }
    out
}

/// Value p of a run of polynomials.
fn value(v: &[SignedPoly], p: usize) -> i32 {
    v[p / 256][p % 256]
}

/// 2^40 mod q.
const HIGH: u64 = (1 << 40) % mldsa::Q as u64;

/// The five bytes from place at on, low end first.
fn half(b: &[u8], at: usize) -> u64 {
    let low = u64::from(b[at]) | (u64::from(b[at + 1]) << 8) | (u64::from(b[at + 2]) << 16);
    low | (u64::from(b[at + 3]) << 24) | (u64::from(b[at + 4]) << 32)
}

/// Adds to z, or takes from it, a mask whose values are ten bytes each, mod q.
fn add_mask(bytes: &[u8], up: bool, z: &mut [Poly]) {
    for p in 0..256 * z.len() {
        let high = u64::from(ring::reduce(half(bytes, 10 * p + 5)));
        let m = ring::reduce(half(bytes, 10 * p).wrapping_add(high.wrapping_mul(HIGH)));
        let x = z[p / 256][p % 256];
        z[p / 256][p % 256] = if up { ring::add(x, m) } else { ring::sub(x, m) };
    }
}

/// Whether the party accepted each listed attempt.
fn accepted(bits: &[u8], list: &[usize]) -> bool {
    let mut all = true;
    for m in 0..list.len() {
        all &= bits[list[m]] == 1;
    }
    all
}

/// The attempts that a Respond request lists: one or two numbers below count, in rising order.
pub(crate) fn wanted(request: &[u8], count: usize) -> Option<Vec<usize>> {
    if request.is_empty() || request.len() > 2 * ANSWERS || request.len() % 2 == 1 {
        return None;
    }
    let (mut out, mut fine, mut least) = (Vec::new(), true, 0);
    for m in 0..request.len() / 2 {
        let k = usize::from(request[2 * m]) + 256 * usize::from(request[2 * m + 1]);
        fine &= least <= k && k < count;
        least = k + 1;
        out.push(k);
    }
    if fine { Some(out) } else { None }
}

impl Signer {
    /// Party i, from its seed, the record that it trusts and its parcel. It tests the parcel and the piece. A seed
    /// serves one group.
    pub fn load(seed: &[u8; 64], i: Party, record: &[u8], parcel: &[u8]) -> Result<Signer, Abort> {
        let _wipe = StackWipe::<STACK>;
        Signer::load_body(seed, i, record, parcel)
    }
    #[inline(never)]
    fn load_body(seed: &[u8; 64], i: Party, record: &[u8], parcel: &[u8]) -> Result<Signer, Abort> {
        let g = Group::read(record)?;
        if i == 0 || i > g.row.n {
            return Err(Abort::Refused);
        }
        let end = KEM + g.row.share_len();
        if parcel.len() != end + 32 {
            return Err(Abort::Malformed);
        }
        let at = 32 * usize::from(i - 1);
        // V1
        if g.digests[at..at + 32] != hash::parcel_digest(parcel)[..] {
            return Err(Abort::Coordinator);
        }
        let shared = ext::decaps(seed, &parcel[..KEM]);
        // V2: the tag, then the piece
        if !same(&hash::parcel_tag(&shared.0, i, &record[..HEAD], &parcel[KEM..end]), &parcel[end..]) {
            return Err(Abort::Nobody);
        }
        let mut share = hash::parcel_pad(&shared.0, g.row.share_len());
        xor(&mut share.0, &parcel[KEM..end]);
        let piece = piece::take(&share.0);
        if !piece::passes(&g.row, &piece.0) {
            return Err(Abort::Nobody);
        }
        let keys = Wiped::new(share.0[PIECE..].to_vec());
        Ok(Signer { g, i, piece, keys })
    }
    /// The group of the key.
    pub fn group(&self) -> &Group {
        &self.g
    }
    pub(crate) fn key(&self, j: Party) -> &[u8] {
        &self.keys.0[32 * usize::from(j - 1)..32 * usize::from(j)]
    }
    /// Refuses a state of another key or party.
    fn owns(&self, o: &Owner) -> Result<(), Abort> {
        if o.gid[..] == self.g.gid[..] && o.i == self.i { Ok(()) } else { Err(Abort::Refused) }
    }

    /// Commit, ahead of the message: the nonces of all attempts, from 48 fresh bytes that serve once. The message is
    /// the digest of a seed, then the high bits of each nonce's image under a pad from that seed.
    pub fn commit(&self, fresh: &[u8; 48]) -> Result<(Committed, Vec<u8>), Abort> {
        let _wipe = StackWipe::<STACK>;
        self.commit_body(fresh)
    }
    #[inline(never)]
    fn commit_body(&self, fresh: &[u8; 48]) -> Result<(Committed, Vec<u8>), Abort> {
        let (g, row) = (&self.g, &self.g.row);
        let token = hash::token(&g.gid, self.i, &cut(self.key(self.i), 0).0, fresh);
        let seed = hash::seed(&token.0);
        let mut cells = Wiped::new(vec![[0; 256]; K * row.attempts]);
        let (mut nonces, mut good) = (Vec::new(), true);
        for k in 0..row.attempts {
            let pad = hash::commit_pad(&g.gid, self.i, &seed.0[..], k as u16, row.padded_len());
            let pad_cells = Wiped::new(pack::take(&pad.0, row.bits, K));
            cells.0[K * k..K * (k + 1)].copy_from_slice(&pad_cells.0);
            let mut y = piece::zero();
            let blocks = hash::nonce(&token.0, k as u16, g.nonce.blocks());
            good &= g.nonce.sample(&blocks.0, &mut y.0.one, &mut y.0.two);
            let mut w = piece::image(&g.key.a, &y.0);
            for l in 0..K {
                padded::high(row.bits, &mut w.0[l]);
            }
            padded::add(&w.0, row.bits, &mut cells.0[K * k..K * (k + 1)]);
            nonces.push(y);
        }
        if !ct::open(good) {
            return Err(Abort::Nobody);
        }
        let digest = ct::open(hash::commit(&g.gid, self.i, &seed.0[..]));
        let mut out = vec![0; 64 + row.attempts * row.padded_len()];
        out[..64].copy_from_slice(&digest);
        pack::put(&cells.0, row.bits, &mut out, 64);
        Ok((Committed { owner: Owner { gid: g.gid, i: self.i }, token, nonces, seed, digest }, out))
    }

    /// Reveal. The caller names the context and the message that it approves, and the request holds the digests of
    /// all parties and the padded sum. The reply is the seed.
    pub fn reveal(
        &self,
        c: Committed,
        request: &[u8],
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<(Revealed, Vec<u8>), Abort> {
        self.owns(&c.owner)?;
        let row = &self.g.row;
        let mut r = Reader::new();
        let digests = r.take(request, 64 * row.parties())?.to_vec();
        let sum = r.take(request, row.attempts * row.padded_len())?.to_vec();
        r.done(request)?;
        let at = 64 * usize::from(self.i - 1);
        // V4
        if digests[at..at + 64] != c.digest[..] {
            return Err(Abort::Coordinator);
        }
        // V3
        let mu = self.g.mu(ctx, msg)?;
        let session = hash::session(&self.g.gid, &mu, &digests, &sum);
        let seed = c.seed.0.to_vec();
        Ok((Revealed { c, mu, session, digests, sum }, seed))
    }

    /// Three draws for the pad of each attempt, and whether all draws are good.
    fn pads(&self, token: &Digest, label: &Digest) -> (Wiped<Vec<SignedPoly>>, bool) {
        let draws = (3 * self.g.row.attempts).div_ceil(256 * L);
        let (mut out, mut spare) = (Wiped::new(vec![[0; 256]; L * draws]), Wiped::new(vec![[0; 256]; K]));
        let mut good = true;
        for d in 0..draws {
            let blocks = hash::pad(token, label, d as u16, self.g.pad.blocks());
            good &= self.g.pad.sample(&blocks.0, &mut out.0[L * d..L * (d + 1)], &mut spare.0);
        }
        (out, good)
    }

    /// The accept bit for a nonce and a challenge.
    fn test(&self, y: &Pair, c: &Poly, pad: i64, coin: &[u8]) -> u8 {
        let v = piece::shift(c, &self.piece.0);
        let entry = accept::entry(&self.g.row, accept::weighed(y, &v.0), accept::weighed(&v.0, &v.0), pad);
        ct::open(accept::accept(entry, u64::from_le_bytes(*cut::<8>(coin, 0).0)))
    }

    /// Flag. The request lists the seeds of all parties. The party opens the sum, steers each attempt itself, and
    /// replies with one accept bit for each.
    pub fn flag(&self, r: Revealed, seeds: &[u8]) -> Result<(Flagged, Vec<u8>), Abort> {
        let _wipe = StackWipe::<STACK>;
        self.flag_body(r, seeds)
    }
    #[inline(never)]
    fn flag_body(&self, r: Revealed, seeds: &[u8]) -> Result<(Flagged, Vec<u8>), Abort> {
        self.owns(&r.c.owner)?;
        let (g, row) = (&self.g, &self.g.row);
        if seeds.len() != 48 * row.parties() {
            return Err(Abort::Malformed);
        }
        // V5. The coordinator tests each seed before it relays, so a false seed is no evidence against its party.
        if padded::unopened(g, &r.digests, seeds) != 0 {
            return Err(Abort::Coordinator);
        }
        let w = padded::open(g, &r.sum, seeds, 0, row.attempts);
        let mut picks = Vec::new();
        for k in 0..row.attempts {
            picks.push(steer::steer(&g.steer, row.hidden, &r.mu, &w[K * k..K * (k + 1)]));
        }
        let label = hash::label(&r.session, &hashes(&picks));
        let (pads, good) = self.pads(&r.c.token.0, &label);
        if !ct::open(good) {
            return Err(Abort::Nobody);
        }
        let coins = hash::coins(&r.c.token.0, &label, 8 * row.attempts);
        let mut bits = Wiped::new(vec![0; row.attempts]);
        for k in 0..row.attempts {
            if let Some(p) = &picks[k] {
                let pad =
                    accept::pad(value(&pads.0, 3 * k), value(&pads.0, 3 * k + 1), value(&pads.0, 3 * k + 2));
                bits.0[k] = self.test(&r.c.nonces[k].0, &p.c, pad, &coins.0[8 * k..8 * k + 8]);
            }
        }
        let out = pack::put_bits(&bits.0);
        Ok((Flagged { owner: r.c.owner, label, nonces: r.c.nonces, picks, bits }, out))
    }

    /// The first part of the nonce plus c times the piece, mod q, under the masks of attempt k.
    fn response(&self, label: &Digest, k: usize, c: &Poly, y: &Pair) -> Wiped<Vec<Poly>> {
        let mut z = Wiped::new(vec![[0; 256]; L]);
        for l in 0..L {
            z.0[l] = ring::lifted(&y.one[l]);
            ring::add_assign(&mut z.0[l], &ring::lifted(&ring::challenge_times(c, &self.piece.0.one[l])));
        }
        for j in 1..self.g.row.n + 1 {
            if j != self.i {
                add_mask(&hash::mask(self.key(j), label, k as u16, 2560 * L).0, self.i < j, &mut z.0);
            }
        }
        z
    }

    /// Respond. The request lists one or two attempts, and the party answers only if it accepted each.
    pub fn respond(&self, f: Flagged, request: &[u8]) -> Result<Vec<u8>, Abort> {
        let _wipe = StackWipe::<STACK>;
        self.respond_body(f, request)
    }
    #[inline(never)]
    fn respond_body(&self, f: Flagged, request: &[u8]) -> Result<Vec<u8>, Abort> {
        self.owns(&f.owner)?;
        // V6
        let list = match wanted(request, self.g.row.attempts) {
            Some(list) => list,
            None => return Err(Abort::Malformed),
        };
        // V7
        if !accepted(&f.bits.0, &list) {
            return Err(Abort::Refused);
        }
        let mut out = vec![0; RESPONSE * list.len()];
        for m in 0..list.len() {
            if let Some(p) = &f.picks[list[m]] {
                let z = self.response(&f.label, list[m], &p.c, &f.nonces[list[m]].0);
                pack::put(&z.0, 23, &mut out, RESPONSE * m);
            }
        }
        Ok(out)
    }
}

#[cfg(test)]
#[path = "../tests/unit/attacks.rs"]
mod attacks;
#[cfg(test)]
#[path = "../tests/unit/signer.rs"]
mod signer;
#[cfg(test)]
#[path = "../tests/unit/party.rs"]
mod tests;
