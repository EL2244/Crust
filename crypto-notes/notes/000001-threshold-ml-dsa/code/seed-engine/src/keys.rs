//! What a holder stores of a set-up: its pair keys and its seeds.
use crate::Abort;
use crate::Set;
use crate::family::Family;
use crate::hash;
use crate::hash::Digest;
use crate::hash::Key;
use crate::small::Small;
use mldsa::keccak::Xof;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The most holders.
pub const MOST: usize = 31;
/// The most seeds of a holder.
pub const MOST_SEEDS: usize = 1 << 22;
/// The version of the specification, which the terms name. Each change of the specification, or of what another file
/// adds to the engine, raises it.
pub const VERSION: u8 = 1;

/// The version of this build.
#[cfg(not(feature = "lab"))]
fn version() -> u8 {
    VERSION
}
#[cfg(feature = "lab")]
use crate::lab::version;

/// The generator of long streams, which the set-up fixes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Long {
    /// AES-256 in counter mode.
    Aes,
    /// cSHAKE256, page by page.
    Keccak,
    /// AES-256 in counter mode from a secret start, with a secret block added to each output.
    #[cfg(feature = "whitened")]
    Whitened,
}

/// The public terms of a set-up, which are set outside the protocol.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Terms {
    /// Holders, numbered from 0.
    pub n: usize,
    /// The degree of all points. It bounds the cheaters on all sets, and a family has a lower bound of its own.
    pub f: usize,
    /// The digest from setup::holders, or firm::claims::holders for Setup::firm. A deal does not test it.
    pub holders: Digest,
    /// The generator of long streams.
    pub long: Long,
    /// The slots. With two or more, all holders prepare each batch that is not firm.
    pub slots: usize,
}

impl Terms {
    /// Whether 1 <= f, 2f + 1 <= n <= MOST, a holder has at most MOST_SEEDS seeds, and the slots number from 1 to
    /// f + 1 and to n - 2f.
    pub fn valid(&self) -> bool {
        let (n, f, k) = (self.n, self.f, self.slots);
        let sizes = 1 <= f && f < MOST && 2 * f < n && n <= MOST && self.seeds() <= MOST_SEEDS;
        sizes && 1 <= k && k <= f + 1 && 2 * f + k <= n
    }

    /// The field of the points of bits.
    pub fn small(&self) -> Small {
        Small::of(self.n + self.slots - 1)
    }

    /// The point of slot s.
    pub fn slot(&self, s: usize) -> u8 {
        if s == 0 { 0 } else { (self.n + s) as u8 }
    }

    /// The sets that have a key for covers, rising: an anchor and one more holder. The first f + g (k - 1) + 1 holders
    /// form g groups by their numbers modulo g, for the greatest g that n admits, and each set of k in a group is an
    /// anchor. So f holders miss one.
    pub fn covers(&self) -> Vec<Set> {
        self.covers_beside(self.f)
    }

    /// The same for another bound f on the cheaters.
    pub fn covers_beside(&self, f: usize) -> Vec<Set> {
        let (mut out, k) = (Vec::new(), self.slots);
        if k < 2 {
            return out;
        }
        let g = (self.n - f - 1) / (k - 1);
        for first in 0..g {
            let size = (f + g * (k - 1) + 1 - first).div_ceil(g);
            let picks = if size < k { Vec::new() } else { sets(size, k, 0) };
            for i in 0..picks.len() {
                let mut anchor: Set = 0;
                for b in 0..size {
                    anchor |= ((picks[i] >> b) & 1) << (first + g * b);
                }
                for j in 0..self.n {
                    if (anchor >> j) & 1 == 0 {
                        out.push(anchor | 1 << j);
                    }
                }
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    /// Those of them that hold this holder.
    pub fn covers_of(&self, me: usize) -> Vec<Set> {
        with(&self.covers(), me)
    }

    /// The seeds of a holder: the sets of f among n - 1.
    fn seeds(&self) -> usize {
        let mut out = 1u64;
        for i in 0..self.f as u64 {
            out = out * (self.n as u64 - 1 - i) / (i + 1);
        }
        out as usize
    }

    /// The 67 bytes that names hash. Valid terms have f < 16, and the version less one fills the byte of f.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = vec![
            self.n as u8,
            self.f as u8 | (version() - 1) << 4,
            (self.long == Long::Keccak) as u8 | (self.slots as u8).wrapping_sub(1) << 1,
        ];
        #[cfg(feature = "whitened")]
        if self.long == Long::Whitened {
            out[2] |= 128;
        }
        out.extend_from_slice(&self.holders);
        out
    }
}

/// Those sets that hold a holder.
fn with(all: &[Set], me: usize) -> Vec<Set> {
    let mut out = Vec::new();
    for i in 0..all.len() {
        if (all[i] >> me) & 1 == 1 {
            out.push(all[i]);
        }
    }
    out
}

/// What keys keep of the family of their seeds.
pub(crate) struct Tag {
    /// Its digest, or nothing for all sets.
    pub digest: Vec<u8>,
    /// The bound on cheaters.
    pub cheaters: usize,
    /// The signers of a family for signers, and the set of signers of each held seed.
    pub signers: Set,
    pub signed: Vec<Set>,
}

/// The sets of a holder's seeds, the sets of its keys for covers, and the tag.
pub(crate) fn lists(terms: &Terms, family: Option<&Family>, me: usize) -> (Vec<Set>, Vec<Set>, Tag) {
    match family {
        Some(family) => {
            let ((held, signed), digest) = (family.held(me), family.digest().to_vec());
            let tag = Tag { digest, cheaters: family.cheaters(), signers: family.signers(), signed };
            (held, with(&family.covers(terms), me), tag)
        }
        None => {
            let tag = Tag { digest: Vec::new(), cheaters: terms.f, signers: 0, signed: Vec::new() };
            (sets(terms.n, terms.f, 1 << me), terms.covers_of(me), tag)
        }
    }
}

/// The byte of the stored form that holds the holder's number, and in its top bit whether the keys lie on a family.
fn number(me: usize, on_family: bool) -> u8 {
    me as u8 | (on_family as u8) << 7
}

/// Whether terms are valid, and the family serves them.
pub(crate) fn serves(terms: &Terms, family: Option<&Family>) -> bool {
    if let Some(family) = family { family.fits(terms) } else { terms.valid() }
}

/// Where keys, or the shares of a signing key, come from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    /// A run among the holders.
    Run,
    /// A dealer or owner, by a digest of the key that authenticates its links.
    Dealt(Digest),
}

impl Origin {
    /// Overwrites the digest, or the bytes that Run leaves unset, which hold what lay on the stack. It serves the drop
    /// of a value that holds an origin.
    #[cfg(not(lean))]
    pub fn wipe(&mut self) {
        *self = Origin::Dealt([0; 64]);
        if let Origin::Dealt(dealer) = self {
            dealer.zeroize();
        }
    }

    /// Puts zeros in the bytes that Run leaves unset, so that a copy takes nothing along.
    #[cfg(not(lean))]
    pub(crate) fn clear(&mut self) {
        if *self == Origin::Run {
            self.wipe();
            *self = Origin::Run;
            core::hint::black_box(self);
        }
    }

    /// The origin of a dealer or owner, from the one public key that authenticates its links.
    pub fn of(key: &[u8]) -> Origin {
        Origin::Dealt(hash::digest("seed-engine/origin", &[key]))
    }

    /// One byte, and the digest or zeros.
    pub fn encode(&self) -> [u8; 65] {
        let mut out = [0; 65];
        if let Origin::Dealt(dealer) = self {
            out[0] = 1;
            out[1..].copy_from_slice(dealer);
        }
        out
    }

    /// From 65 bytes. Malformed on any other form.
    pub fn decode(b: &[u8]) -> Result<Origin, Abort> {
        if b.len() != 65 {
            return Err(Abort::Malformed);
        }
        let mut dealer = [0; 64];
        dealer.copy_from_slice(&b[1..]);
        #[cfg_attr(lean, allow(unused_mut))]
        let mut origin = if b[0] == 1 { Origin::Dealt(dealer) } else { Origin::Run };
        #[cfg(not(lean))]
        origin.clear();
        if origin.encode()[..] == b[..] { Ok(origin) } else { Err(Abort::Malformed) }
    }
}

/// What a holder reports of a signing key, on authenticated links.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    /// The name of the key.
    pub kid: Digest,
    /// The hash of its public key.
    pub tr: Digest,
    /// Its profile, as the signing layer writes it.
    pub profile: Vec<u8>,
    /// The digest of the holders.
    pub holders: Digest,
    /// The name of the set-up.
    pub setup: Digest,
    /// The origin of the set-up.
    pub keys: Origin,
    /// The origin of the shares.
    pub shares: Origin,
}

impl Report {
    /// For a key on these keys.
    pub fn of(keys: &Keys, kid: &Digest, tr: &Digest, profile: &[u8], shares: Origin) -> Report {
        let (holders, setup, profile) = (keys.terms.holders, keys.name, profile.to_vec());
        #[cfg_attr(lean, allow(unused_mut))]
        let mut out = Report { kid: *kid, tr: *tr, profile, holders, setup, keys: keys.origin, shares };
        #[cfg(not(lean))]
        out.keys.clear();
        #[cfg(not(lean))]
        out.shares.clear();
        out
    }

    /// The four digests, both origins and the profile.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = self.kid.to_vec();
        out.extend_from_slice(&self.tr);
        out.extend_from_slice(&self.holders);
        out.extend_from_slice(&self.setup);
        out.extend_from_slice(&self.keys.encode());
        out.extend_from_slice(&self.shares.encode());
        out.extend_from_slice(&self.profile);
        out
    }
}

/// A holder's keys.
pub struct Keys {
    /// The terms.
    pub terms: Terms,
    /// This holder's number.
    pub me: usize,
    /// The name of the set-up.
    pub name: Digest,
    /// The pair key with each holder, and zeros at its own number.
    pub(crate) pairs: Vec<Key>,
    /// The sets of f holders, or the members of the family, without this holder, as rising numbers.
    pub(crate) sets: Vec<Set>,
    /// The seed of each set.
    pub(crate) seeds: Vec<Key>,
    /// The sets B with this holder that have a key for covers, and these keys.
    pub(crate) crews: Vec<Set>,
    pub(crate) covers: Vec<Key>,
    pub(crate) tag: Tag,
    /// The origin, and the salt of a dealt name or zeros.
    pub(crate) origin: Origin,
    pub(crate) salt: Digest,
    #[cfg(feature = "sealed")]
    pub(crate) seal: Option<Box<crate::sealed::Hedge>>,
}

impl Drop for Keys {
    fn drop(&mut self) {
        self.pairs.zeroize();
        self.seeds.zeroize();
        self.covers.zeroize();
        #[cfg(not(lean))]
        self.origin.wipe();
    }
}

/// All sets of f among n holders that avoid the set without, as rising numbers.
pub fn sets(n: usize, f: usize, without: Set) -> Vec<Set> {
    let (mut out, mut u) = (Vec::new(), (1u64 << f) - 1);
    while u >> n == 0 {
        if u as Set & without == 0 {
            out.push(u as Set);
        }
        let low = u & u.wrapping_neg();
        let next = u + low;
        u = next | ((u ^ next) >> 2) >> low.trailing_zeros();
    }
    out
}

/// Bytes after the keys in the stored form.
const TAIL: usize = 193;

/// What ends a stored form with these bytes, after the digest of its family or nothing.
fn sealed(family: &[u8], stored: &[u8]) -> Zeroizing<Digest> {
    Zeroizing::new(hash::digest("seed-engine/stored", &[family, stored]))
}

/// Two numbers, the lower one first.
fn ends(a: usize, b: usize) -> [u8; 2] {
    if a < b { [a as u8, b as u8] } else { [b as u8, a as u8] }
}

/// Whether a label is one of the engine.
fn ours(label: &[u8]) -> bool {
    label.len() >= 12 && hash::same(&label[..12], b"seed-engine/")
}

impl Keys {
    /// Fills out from F under the pair key with another holder l, for a step outside the engine. It panics on the own
    /// number and on a label of the engine.
    pub fn pair(&self, l: usize, label: &str, parts: &[&[u8]], out: &mut [u8]) {
        ct::wiped!(1 << 13, {
            assert!(!ours(label.as_bytes()));
            self.stream(l, label, parts).squeeze(out)
        })
    }

    /// The same stream under any label, as a cheater reads it.
    #[cfg(feature = "lab")]
    pub fn pair_stream(&self, l: usize, label: &str, parts: &[&[u8]]) -> mldsa::keccak::Stream {
        self.stream(l, label, parts)
    }

    /// The input starts with the name of the set-up and both numbers, the lower one first.
    pub(crate) fn stream(&self, l: usize, label: &str, parts: &[&[u8]]) -> mldsa::keccak::Stream {
        assert!(l != self.me);
        let ends = ends(self.me, l);
        let mut x = Xof::kmac256(&self.pairs[l], label.as_bytes()).with(&self.name).with(&ends);
        #[cfg(feature = "sealed")]
        self.mark(l, &mut x);
        hash::absorb(&mut x, parts, 0);
        x.finish_kmac_xof()
    }

    /// Bytes of the stored form.
    pub fn stored_bytes(&self) -> usize {
        #[cfg(feature = "sealed")]
        if self.sealed() {
            let keys = self.terms.n - 1 + self.seeds.len() + self.covers.len();
            return 132 + 32 * keys + TAIL + 32 + 64 * self.terms.n;
        }
        132 + 32 * (self.terms.n - 1 + self.seeds.len() + self.covers.len()) + TAIL
    }

    /// The origin.
    pub fn origin(&self) -> Origin {
        #[cfg_attr(lean, allow(unused_mut))]
        let mut out = self.origin;
        #[cfg(not(lean))]
        out.clear();
        out
    }

    /// The stored form: the terms, the number, the name, the pair keys, the seeds, the keys for covers, the origin, the
    /// salt and the digest of the family and all these. The caller keeps it secret and under authentication.
    pub fn encode(&self) -> Zeroizing<Vec<u8>> {
        ct::wiped!(1 << 13, {
            let mut out = self.body();
            let end = sealed(&self.tag.digest, &out);
            out.extend_from_slice(&end[..]);
            #[cfg(feature = "sealed")]
            crate::sealed::append(self, &mut out);
            out
        })
    }

    /// The digest that ends the stored form. It is as secret as the keys.
    pub fn digest(&self) -> Zeroizing<Digest> {
        ct::wiped!(1 << 13, {
            #[cfg(feature = "sealed")]
            if let Some(seal) = &self.seal {
                return crate::sealed::digest(self, seal, &sealed(&self.tag.digest, &self.body())[..]);
            }
            sealed(&self.tag.digest, &self.body())
        })
    }

    /// A dealer's string: terms, number, salt, keys and their secret digest, with no name. None for keys of a run, and
    /// for sealed keys, whose holder keeps the sealed form alone.
    pub fn sent(&self) -> Option<Zeroizing<Vec<u8>>> {
        ct::wiped!(1 << 12, {
            let withheld = self.origin == Origin::Run || self.sealed();
            if withheld { None } else { Some(self.string()) }
        })
    }

    /// The digest of this string that a holder sends beside its report, to the dealer alone. The dealer forms it from
    /// the keys that it has stored for the number of the link. None as for sent.
    pub fn receipt(&self) -> Option<Zeroizing<Digest>> {
        ct::wiped!(1 << 13, {
            let Some(sent) = self.sent() else { return None };
            Some(Zeroizing::new(hash::digest("seed-engine/dealt-report", &[&sent])))
        })
    }

    /// Whether these bytes repeat the string from which the keys came, compared in constant time. False where sent
    /// gives none.
    pub fn repeats(&self, b: &[u8]) -> bool {
        ct::wiped!(1 << 13, {
            let Some(sent) = self.sent() else { return false };
            hash::same(&sent, b)
        })
    }

    fn string(&self) -> Zeroizing<Vec<u8>> {
        let mut out = self.written(&self.salt);
        hash::end("seed-engine/dealt-string", &mut out);
        out
    }

    fn body(&self) -> Zeroizing<Vec<u8>> {
        let mut out = self.written(&self.name);
        out.extend_from_slice(&self.origin.encode());
        out.extend_from_slice(&self.salt);
        out
    }

    fn written(&self, third: &Digest) -> Zeroizing<Vec<u8>> {
        let mut out = Zeroizing::new(Vec::with_capacity(self.stored_bytes()));
        out.extend_from_slice(&self.terms.encode());
        out.push(number(self.me, !self.tag.digest.is_empty()));
        out.extend_from_slice(third);
        for l in 0..self.terms.n {
            if l != self.me {
                out.extend_from_slice(&self.pairs[l]);
            }
        }
        out.extend_from_slice(self.seeds.as_flattened());
        out.extend_from_slice(self.covers.as_flattened());
        out
    }

    /// From the stored form of the own store. Malformed if it is torn or of another version, or if a dealt name does not
    /// fit its origin.
    pub fn decode(b: &[u8]) -> Result<Keys, Abort> {
        ct::wiped!(1 << 13, { Keys::stored(b, None) })
    }

    /// The same for keys on a family.
    pub fn decode_on(family: &Family, b: &[u8]) -> Result<Keys, Abort> {
        ct::wiped!(1 << 13, { Keys::stored(b, Some(family)) })
    }

    /// The digest of the family of the seeds, or nothing for all sets.
    pub fn family(&self) -> &[u8] {
        &self.tag.digest
    }

    /// Whether the keys are sealed, which takes the feature.
    #[cfg(not(feature = "sealed"))]
    pub fn sealed(&self) -> bool {
        false
    }

    /// The bound on cheaters: that of the family, or the degree on all sets.
    pub fn cheaters(&self) -> usize {
        self.tag.cheaters
    }

    /// Whether these keys have the terms, the holder and the pair keys of other ones.
    pub fn beside(&self, first: &Keys) -> bool {
        ct::wiped!(1 << 12, {
            let same = self.terms == first.terms && self.me == first.me;
            same && hash::same(self.pairs.as_flattened(), first.pairs.as_flattened())
        })
    }

    /// On a family for signers, the set of signers of each held seed.
    pub fn signed(&self) -> &[Set] {
        &self.tag.signed
    }

    fn stored(b: &[u8], on: Option<&Family>) -> Result<Keys, Abort> {
        if b.len() < 132 + TAIL {
            return Err(Abort::Malformed);
        }
        let (end, last) = (b.len() - TAIL, b.len() - 64);
        let mut keys = Keys::read(&b[..end], on)?;
        if !hash::same(&b[last..], &sealed(&keys.tag.digest, &b[..last])[..]) {
            return Err(Abort::Malformed);
        }
        keys.origin = Origin::decode(&b[end..end + 65])?;
        #[cfg(not(lean))]
        keys.origin.clear();
        keys.salt.copy_from_slice(&b[end + 65..last]);
        if keys.named() { Ok(keys) } else { Err(Abort::Malformed) }
    }

    /// Whether the name fits the origin.
    fn named(&self) -> bool {
        match self.origin {
            Origin::Run => self.salt == [0; 64],
            Origin::Dealt(dealer) => {
                self.name == dealt_name(&dealer, &self.terms, &self.salt, &self.tag.digest)
            }
        }
    }

    /// The terms, the number, 64 bytes for the name, and the keys.
    fn read(b: &[u8], on: Option<&Family>) -> Result<Keys, Abort> {
        if b.len() < 132 {
            return Err(Abort::Malformed);
        }
        let (mut holders, mut name, me) = ([0; 64], [0; 64], (b[67] & 127) as usize);
        holders.copy_from_slice(&b[3..67]);
        name.copy_from_slice(&b[68..132]);
        let (long, slots) = (if b[2] & 1 == 0 { Long::Aes } else { Long::Keccak }, (b[2] >> 1) as usize + 1);
        #[cfg(feature = "whitened")]
        let (long, slots) = if b[2] & 129 == 128 { (Long::Whitened, slots - 64) } else { (long, slots) };
        if b[1] >> 4 != version() - 1 {
            return Err(Abort::Malformed);
        }
        let terms = Terms { n: b[0] as usize, f: (b[1] & 15) as usize, holders, long, slots };
        if !serves(&terms, on) || me >= terms.n || b[67] != number(me, on.is_some()) {
            return Err(Abort::Malformed);
        }
        // A short input that names many holders must not cost a list of all their sets.
        if on.is_none() && b.len() < 132 + 32 * terms.seeds() {
            return Err(Abort::Malformed);
        }
        let (sets, crews, tag) = lists(&terms, on, me);
        let len = 132 + 32 * (terms.n - 1 + sets.len() + crews.len());
        if b.len() != len {
            return Err(Abort::Malformed);
        }
        let (mut pairs, mut seeds, mut at) = (vec![[0; 32]; terms.n], vec![[0; 32]; sets.len()], 132);
        for l in 0..terms.n {
            if l != me {
                pairs[l].copy_from_slice(&b[at..at + 32]);
                at += 32;
            }
        }
        let (mut covers, end) = (vec![[0; 32]; crews.len()], at + 32 * seeds.len());
        seeds.as_flattened_mut().copy_from_slice(&b[at..end]);
        covers.as_flattened_mut().copy_from_slice(&b[end..]);
        let (origin, salt) = (Origin::Run, [0; 64]);
        Ok(Keys {
            terms,
            me,
            name,
            pairs,
            sets,
            seeds,
            crews,
            covers,
            tag,
            origin,
            salt,
            #[cfg(feature = "sealed")]
            seal: None,
        })
    }

    /// From changed bytes of a stored form, with a new digest, and as keys of a run if the name does not fit.
    #[cfg(feature = "lab")]
    pub fn forged(b: &[u8]) -> Keys {
        let (mut b, last) = (b.to_vec(), b.len() - 64);
        for _ in 0..2 {
            let end = sealed(&[], &b[..last]);
            b[last..].copy_from_slice(&end[..]);
            if let Ok(keys) = Keys::decode(&b) {
                return keys;
            }
            b[last + 64 - TAIL..].fill(0);
        }
        panic!("no stored form")
    }

    /// The pair key with a holder, as a cheater reads it.
    #[cfg(feature = "lab")]
    pub fn pair_key(&self, l: usize) -> Key {
        self.pairs[l]
    }

    /// The seed of a set, if this holder has it.
    #[cfg(feature = "lab")]
    pub fn seed(&self, set: Set) -> Option<Key> {
        Some(self.seeds[self.sets.binary_search(&set).ok()?])
    }
}

/// The name of a dealt set-up, with the digest of its family or nothing.
fn dealt_name(dealer: &Digest, terms: &Terms, salt: &Digest, family: &[u8]) -> Digest {
    hash::digest("seed-engine/dealt-name", &[dealer, &terms.encode(), salt, family])
}

fn listed(names: &[Digest], name: &Digest) -> bool {
    let mut out = false;
    for i in 0..names.len() {
        out |= names[i] == *name;
    }
    out
}

/// A holder takes what a dealer sent, and forms the name itself. The caller gives the terms and the number from its own
/// record, the digest of the key that authenticated the link, and all dealt names that it ever held. Order if the string names
/// other terms or another number, Malformed if it is torn or of another version, and Used if the name is held.
pub fn take(terms: &Terms, me: usize, dealer: &Digest, held: &[Digest], sent: &[u8]) -> Result<Keys, Abort> {
    ct::wiped!(1 << 13, { taken((terms, None), me, dealer, held, sent) })
}

/// The same on a family, which the caller builds itself. Terms that it does not serve are Malformed.
pub fn take_on(
    (terms, family): (&Terms, &Family),
    me: usize,
    dealer: &Digest,
    held: &[Digest],
    sent: &[u8],
) -> Result<Keys, Abort> {
    ct::wiped!(1 << 13, { taken((terms, Some(family)), me, dealer, held, sent) })
}

fn taken(
    (terms, on): (&Terms, Option<&Family>),
    me: usize,
    dealer: &Digest,
    held: &[Digest],
    sent: &[u8],
) -> Result<Keys, Abort> {
    let Some(len) = hash::whole("seed-engine/dealt-string", sent) else { return Err(Abort::Malformed) };
    let mut keys = Keys::read(&sent[..len], on)?;
    if (keys.terms != *terms) | (keys.me != me) {
        return Err(Abort::Order);
    }
    (keys.origin, keys.salt) = (Origin::Dealt(*dealer), keys.name);
    keys.name = dealt_name(dealer, terms, &keys.salt, &keys.tag.digest);
    if listed(held, &keys.name) { Err(Abort::Used) } else { Ok(keys) }
}

/// A dealer's set-up, from the digest of the key that authenticates its links and 64 fresh bytes: the keys of all
/// holders, of which Keys::sent goes on private and authenticated links. None if the terms are not valid or the
/// bytes are all zero.
pub fn deal(terms: &Terms, dealer: &Digest, seed: &[u8; 64]) -> Option<Vec<Keys>> {
    ct::wiped!(1 << 14, { dealt(terms, None, dealer, seed) })
}

/// The same on a family.
pub fn deal_on(terms: &Terms, family: &Family, dealer: &Digest, seed: &[u8; 64]) -> Option<Vec<Keys>> {
    ct::wiped!(1 << 14, { dealt(terms, Some(family), dealer, seed) })
}

/// Whether these bytes are all zero, as a torn store or an unfilled buffer leaves them. The verdict is opened.
pub(crate) fn blank(x: &[u8]) -> bool {
    let mut acc = 0u8;
    for i in 0..x.len() {
        acc |= x[i];
    }
    ct::open(acc == 0)
}

fn dealt(terms: &Terms, on: Option<&Family>, dealer: &Digest, seed: &[u8; 64]) -> Option<Vec<Keys>> {
    if !serves(terms, on) {
        return None;
    }
    if blank(seed) {
        return None;
    }
    let salt = ct::open(hash::digest("seed-engine/dealt-salt", &[&terms.encode(), seed]));
    let family = if let Some(family) = on { family.digest().to_vec() } else { Vec::new() };
    let (name, origin) = (dealt_name(dealer, terms, &salt, &family), Origin::Dealt(*dealer));
    let mut out = Vec::with_capacity(terms.n);
    let mut key = [0u8; 32];
    hash::oracle("seed-engine/dealt-key", &[seed]).squeeze(&mut key);
    for me in 0..terms.n {
        let ((held, crews, tag), mut pairs) = (lists(terms, on, me), vec![[0u8; 32]; terms.n]);
        let mut seeds = Vec::with_capacity(held.len());
        for l in 0..terms.n {
            if l != me {
                let pair: Set = 1 << me | 1 << l;
                pairs[l] = hash::short(&key, "seed-engine/dealt-pair", &[&name, &pair.to_le_bytes()]);
            }
        }
        for i in 0..held.len() {
            seeds.push(hash::short(&key, "seed-engine/dealt-seed", &[&name, &held[i].to_le_bytes()]));
        }
        let mut covers = Vec::with_capacity(crews.len());
        for i in 0..crews.len() {
            covers.push(hash::short(&key, "seed-engine/dealt-cover", &[&name, &crews[i].to_le_bytes()]));
        }
        out.push(Keys {
            terms: *terms,
            me,
            name,
            pairs,
            sets: held,
            seeds,
            crews,
            covers,
            tag,
            origin,
            salt,
            #[cfg(feature = "sealed")]
            seal: None,
        });
    }
    key.zeroize();
    Some(out)
}
