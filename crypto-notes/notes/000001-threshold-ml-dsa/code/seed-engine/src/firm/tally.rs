//! Tallies: commit, root, reveal and the test of the list. The name of a firm batch, and coins.
use crate::Abort;
use crate::Set;
use crate::fp;
use crate::fp::P;
use crate::fq::F;
use crate::hash;
use crate::hash::Digest;
use crate::k;
use crate::k::K;
use crate::keys::Terms;
use crate::lam::Lam;
use crate::name::Request;
use crate::program::Ring;
use crate::program::members;
use crate::small::Small;
use crate::store::Data;
use crate::wire;
use mldsa::keccak::Stream;
use zeroize::Zeroize;

/// The number of the tally of Join.
pub(crate) const JOIN: usize = 0xffff;

/// What fixes the name of a firm batch: the request, with digests of held and of the salts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Birth {
    /// The name of the key.
    pub kid: Digest,
    /// The name of the set-up.
    pub setup: Digest,
    /// The preparers.
    pub preparers: Set,
    /// The body of the request.
    pub body: Vec<u8>,
    /// The digest of what the parties take from memory.
    pub held: Digest,
    /// The digest of the salts.
    pub salts: Digest,
}

impl Birth {
    /// From a request and held.
    pub fn of(request: &Request, held: &[u8]) -> Birth {
        Birth {
            kid: request.kid,
            setup: request.setup,
            preparers: request.preparers,
            body: request.body.clone(),
            held: hash::digest("seed-engine/firm-held", &[held]),
            salts: hash::digest("seed-engine/firm-salts", &[request.salts.as_flattened()]),
        }
    }

    /// The name rid.
    pub fn rid(&self) -> Digest {
        hash::digest("seed-engine/firm-name", &[&self.kid, &self.setup, &self.encode()])
    }

    /// The preparers in four bytes, both digests and the body. A reader knows kid and the set-up.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = self.preparers.to_le_bytes().to_vec();
        out.extend_from_slice(&self.held);
        out.extend_from_slice(&self.salts);
        out.extend_from_slice(&self.body);
        out
    }

    /// From these bytes.
    pub fn decode(kid: &Digest, setup: &Digest, b: &[u8]) -> Result<Birth, Abort> {
        if b.len() < 132 {
            return Err(Abort::Malformed);
        }
        let (mut held, mut salts) = ([0; 64], [0; 64]);
        held.copy_from_slice(&b[4..68]);
        salts.copy_from_slice(&b[68..132]);
        let preparers = Set::from_le_bytes([b[0], b[1], b[2], b[3]]);
        Ok(Birth { kid: *kid, setup: *setup, preparers, body: b[132..].to_vec(), held, salts })
    }
}

/// The coins of a digest for one ring of one check: its weights, or the coin of a level.
pub(crate) fn coins(view: &Digest, check: usize, ring: Ring) -> Stream {
    let ring = [crate::program::firm::class(ring) as u8];
    hash::oracle("seed-engine/firm-coins", &[view, &(check as u16).to_le_bytes(), &ring])
}

/// The name of a tally, from rid, g_0 or g_a, the number of the attempt and that of the check.
pub(crate) fn name(run: &Digest, attempt: usize, check: usize) -> Digest {
    let (attempt, check) = ((attempt as u16).to_le_bytes(), (check as u16).to_le_bytes());
    hash::digest("seed-engine/firm-tally", &[run, &attempt, &check])
}

/// The commit of party j to its entry, which holds its elements and then its salt.
pub(crate) fn commit(name: &Digest, view: &Digest, j: usize, entry: &[u8]) -> Digest {
    hash::digest("seed-engine/firm-commit", &[name, view, &[j as u8], entry])
}

/// The root of all commits.
pub(crate) fn root(name: &Digest, view: &Digest, commits: &[Digest]) -> Digest {
    hash::digest("seed-engine/firm-root", &[name, view, commits.as_flattened()])
}

/// The note of a lock.
pub(crate) fn lock(rid: &Digest, j: usize, preimage: &[u8]) -> Digest {
    hash::digest("seed-engine/firm-lock", &[rid, &[j as u8], preimage])
}

/// One element for each ring, from the start of these bytes.
pub(crate) fn each(rings: &[Ring], b: &[u8]) -> Result<Vec<Data>, Abort> {
    let (mut out, mut at) = (Vec::with_capacity(rings.len()), 0);
    for i in 0..rings.len() {
        out.push(Data::decode(rings[i], 1, &b[at..at + rings[i].bytes(1)])?);
        at += rings[i].bytes(1);
    }
    Ok(out)
}

/// The elements of an entry, one for each ring.
pub(crate) fn elements(rings: &[Ring], entry: &[u8]) -> Result<Vec<Data>, Abort> {
    if entry.len() != Ring::elements(rings) + 32 {
        return Err(Abort::Malformed);
    }
    each(rings, entry)
}

/// The bits of the last ring over 2^n, or 1.
fn width(rings: &[Ring]) -> usize {
    let mut bits = 1;
    for i in 0..rings.len() {
        let ring = rings[i];
        if let Ring::L(n) = ring {
            bits = n;
        }
    }
    bits
}

/// One sum in each ring.
struct Sums {
    k: K,
    f: F,
    p: P,
    l: Lam,
}

impl Sums {
    fn add(&mut self, x: &Data, bits: usize) {
        match x {
            Data::K(x) => self.k = self.k.plus(&x[0]),
            Data::F(x) => self.f = self.f.plus(&x[0]),
            Data::L(x) => self.l = self.l.plus(&x[0], bits),
            x => self.p = self.p.plus(&x.p()[0]),
        }
    }

    fn entry(&mut self, rings: &[Ring], entry: &[u8], bits: usize) -> Result<(), Abort> {
        let each = elements(rings, entry)?;
        for i in 0..each.len() {
            self.add(&each[i], bits);
        }
        Ok(())
    }

    fn entries(&mut self, rings: &[Ring], entries: &[Vec<u8>], bits: usize) -> Result<(), Abort> {
        for j in 0..entries.len() {
            self.entry(rings, &entries[j], bits)?;
        }
        Ok(())
    }
}

/// Whether the entries of all senders sum to zero in each ring.
pub(crate) fn cancels(rings: &[Ring], entries: &[Vec<u8>]) -> Result<bool, Abort> {
    let mut sums = Sums { k: K::ZERO, f: F::ZERO, p: P::ZERO, l: Lam::ZERO };
    sums.entries(rings, entries, width(rings))?;
    Ok(sums.k == K::ZERO && sums.f == F::ZERO && sums.p == P::ZERO && sums.l.0 == [0; 256])
}

/// The root that the entries of all senders give.
pub(crate) fn root_of(name: &Digest, view: &Digest, senders: Set, entries: &[Vec<u8>]) -> Digest {
    let (list, mut commits) = (members(senders), Vec::with_capacity(entries.len()));
    for i in 0..entries.len() {
        commits.push(commit(name, view, list[i], &entries[i]));
    }
    root(name, view, &commits)
}

/// Adds x under a mask.
#[inline(always)]
fn add_masked(sum: &mut [u64; 4], x: &K, mask: u64) {
    for i in 0..4 {
        sum[i] ^= x.0[i] & mask;
    }
}

/// The element of E in a lane of m planes, in K.
pub(crate) fn lift(z: &[K; 8], m: usize, planes: &[u64], lane: usize) -> K {
    let (w, mut out) = (planes.len() / m, [0; 4]);
    for c in 0..m {
        let mask = core::hint::black_box(((planes[c * w + lane / 64] >> (lane % 64)) & 1).wrapping_neg());
        add_masked(&mut out, &z[c], mask);
    }
    K(out)
}

/// Copies the lanes of element i from each of m planes of w words.
fn gather(planes: &mut [u64; 32], words: &[u64], m: usize, w: usize, i: usize) {
    let each = 256 / m;
    planes.fill(0);
    for c in 0..m {
        wire::copy_bits(&mut planes[4 * c..4 * c + 4], 0, &words[c * w..(c + 1) * w], each * i, each);
    }
}

fn whole_k(e: Small, count: usize, words: &[u64]) -> Vec<K> {
    let (mut out, mut planes) = (Vec::with_capacity(count), [0u64; 32]);
    let (z, w) = (K::powers(e), words.len() / e.m);
    for i in 0..count {
        gather(&mut planes, words, e.m, w, i);
        out.push(k::pack(&z, e.m, &planes, 4, 0));
    }
    planes.zeroize();
    out
}

fn whole_f(count: usize, residues: &[u32]) -> Vec<F> {
    let mut out = vec![F::ZERO; count];
    for i in 0..count {
        out[i].0.copy_from_slice(&residues[11 * i..11 * (i + 1)]);
    }
    out
}

/// The words for count whole values of a ring as such values: 256 / m elements of E are the coefficients of x^0, x^1,
/// ... in K, as 256 / m points are in L. F and P26 take 11 and 26 residues. Other words stay as they are.
pub(crate) fn whole(terms: &Terms, ring: Ring, count: usize, words: Data) -> Data {
    if ring == Ring::K {
        Data::K(whole_k(terms.small(), count, words.words()))
    } else if ring == Ring::F {
        Data::F(whole_f(count, words.residues()))
    } else if ring == Ring::P26 {
        Data::P(fp::elements(words.residues()))
    } else if let Ring::L(_) = ring {
        super::sweep::packed(terms.small(), count, words.wide().to_vec())
    } else {
        words
    }
}

pub(crate) fn put_k(out: &mut Vec<u8>, x: &[K]) {
    for i in 0..x.len() {
        x[i].encode(out);
    }
}

pub(crate) fn put_f(out: &mut Vec<u8>, x: &[F]) {
    for i in 0..x.len() {
        wire::put_f(out, &x[i]);
    }
}

fn put_p(out: &mut Vec<u8>, x: &[P]) {
    for i in 0..x.len() {
        wire::put_values(out, &x[i].0, 10);
    }
}

fn put_l(out: &mut Vec<u8>, x: &[Lam], bits: usize) {
    for i in 0..x.len() {
        wire::put_wide(out, &x[i].0, bits);
    }
}

/// Appends whole elements in their byte form.
pub(crate) fn put(out: &mut Vec<u8>, x: &Data) {
    put_k(out, x.k());
    put_f(out, x.f());
    put_p(out, x.p());
}

/// The same for elements of the rings of a tally: K, F, P26 and L. It appends nothing for other rings.
pub(crate) fn put_in(out: &mut Vec<u8>, ring: Ring, x: &Data) {
    put(out, x);
    if let Ring::L(_) = ring {
        put_l(out, x.l(), ring.bytes(1) / 32);
    }
}

/// The root of Join for these commits, where an entry stands for its commit.
#[cfg(feature = "lab")]
pub fn root_of_join(rid: &Digest, from: &[(usize, &[u8], bool)]) -> Digest {
    let name = name(rid, 0, JOIN);
    let each =
        |x: &(usize, &[u8], bool)| if x.2 { commit(&name, rid, x.0, x.1) } else { x.1.try_into().unwrap() };
    root(&name, rid, &from.iter().map(each).collect::<Vec<_>>())
}
