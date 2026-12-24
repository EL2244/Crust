//! Keys: the record that all hold, the share of a helper, and key generation.
use crate::Abort;
use crate::draw;
use crate::forms::Both;
use crate::pairs::Pairs;
use crate::profile::Profile;
use crate::streams;
use frazil::key::GROUP_BYTES;
use frazil::key::Group;
use frazil::profile::BOTH;
use frazil::profile::GAMMA;
use mldsa::Q;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::keys::Terms;
use seed_engine::large;
use seed_engine::wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

const STACK: usize = 1 << 17;

/// The public part of a key.
#[derive(Clone)]
pub struct Record {
    pub(crate) profile: Profile,
    pub(crate) group: Group,
    tie: Digest,
    pub(crate) kid: Digest,
    pub(crate) name: Digest,
}

impl Record {
    /// The group of the helpers, with rho and t.
    pub fn group(&self) -> &Group {
        &self.group
    }

    /// The name of the key in all steps after key generation.
    pub fn kid(&self) -> &Digest {
        &self.kid
    }

    /// The hash of the record, which approvals and reports name.
    pub fn name(&self) -> &Digest {
        &self.name
    }

    /// From the bytes of a group, as a claim that reports must bear out. Order unless it names this profile.
    pub fn claim(p: &Profile, tie: &Digest, group: &[u8]) -> Result<Record, Abort> {
        let name = hash::digest("frazil-outside/record", &[&p.encode(), tie, group]);
        let group = Group::decode(group)?;
        let kid = hash::digest("frazil-outside/kid", &[&group.kid, tie]);
        if p.valid() && group.profile == p.inner {
            Ok(Record { profile: *p, group, tie: *tie, kid, name })
        } else {
            Err(Abort::Order)
        }
    }

    /// Whether it names the profile and the helpers of these pair keys.
    fn fits(&self, pairs: &Pairs) -> bool {
        self.profile == pairs.profile && self.group.holders == pairs.helpers
    }

    /// What a holder is told after key generation: the group and the sum of the MACs of all helpers. Test unless they
    /// hold. The caller refuses another message for a kid that it has stored, and stores the message.
    pub fn admit(pairs: &Pairs, message: &[u8]) -> Result<Record, Abort> {
        ct::wiped!(STACK, {
            if message.len() != GROUP_BYTES + 32 {
                return Err(Abort::Malformed);
            }
            let record = Record::claim(&pairs.profile, &pairs.tie(), &message[..GROUP_BYTES])?;
            if !record.fits(pairs) || pairs.me < pairs.profile.m {
                return Err(Abort::Order);
            }
            let (layer, mut want) = (pairs.layer(&record.kid), Zeroizing::new([0u8; 32]));
            for a in 0..pairs.profile.m {
                xor(
                    &mut want[..],
                    &streams::mac(&layer[a], "frazil-outside/key", &[], &record.name, a, pairs.me),
                );
            }
            if hash::same(&want[..], &message[GROUP_BYTES..]) { Ok(record) } else { Err(Abort::Test) }
        })
    }

    /// These messages for all holders, from the MACs of all helpers.
    pub fn tell(&self, macs: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let sums = sums(macs, self.profile.m, self.profile.n)?;
        let mut out = vec![self.group.encode(); sums.len()];
        for i in 0..out.len() {
            out[i].extend_from_slice(&sums[i]);
        }
        Ok(out)
    }
}

/// Adds b to a.
pub(crate) fn xor(a: &mut [u8], b: &[u8]) {
    for i in 0..a.len() {
        a[i] ^= b[i];
    }
}

/// The sums of count MACs from each of m helpers.
pub(crate) fn sums(macs: &[Vec<u8>], m: usize, count: usize) -> Result<Vec<Vec<u8>>, Abort> {
    let mut out = vec![vec![0; 32]; count];
    if macs.len() != m {
        return Err(Abort::Order);
    }
    for a in 0..m {
        if macs[a].len() != 32 * count {
            return Err(Abort::Malformed);
        }
        for i in 0..count {
            xor(&mut out[i], &macs[a][32 * i..]);
        }
    }
    Ok(out)
}

/// What a helper stores.
pub struct Share {
    pub(crate) record: Record,
    pub(crate) me: usize,
    pub(crate) own: Box<Key>,
    /// Its points of s_1 modulo q, whose values lie at the point -1.
    pub(crate) s1: Vec<u32>,
    /// The key in the ring, by slot.
    pub(crate) ring: Vec<Vec<u64>>,
    pub(crate) gamma: Vec<u64>,
    /// lambda and lambda', by slot.
    pub(crate) locks: Vec<Both>,
    bound: Box<Digest>,
}

impl Drop for Share {
    fn drop(&mut self) {
        self.own.zeroize();
        self.s1.zeroize();
        self.ring.zeroize();
        self.gamma.zeroize();
        self.bound.zeroize();
    }
}

/// Bytes of a stored share before its vectors.
const HEAD: usize = GROUP_BYTES + 161;

/// The digest of both stored forms.
fn stores(keys: &Keys, pairs: &Pairs) -> Digest {
    hash::digest("frazil-outside/stores", &[&pairs.encode(), &keys.encode()])
}

/// What stands for kid in the salts and the request of a key generation.
fn stand_in(p: &Profile, terms: &Terms, tie: &Digest) -> Digest {
    hash::digest("frazil-outside/stand-in", &[&p.encode(), &terms.encode(), tie])
}

/// Reads secret values, and notes in over a value out of range or a fill bit that is set.
fn read(b: &[u8], at: &mut usize, count: usize, bits: usize, bound: u64, over: &mut u64) -> Vec<u64> {
    let (mut out, len) = (vec![0; count], wire::bytes(count, bits));
    wire::add_wide(&mut out, &b[*at..*at + len], bits, true);
    for i in 0..count {
        *over |= (bound - 1).wrapping_sub(out[i]) >> 63;
    }
    *over |= b[*at + len - 1] as u64 >> (8 + count * bits - 8 * len);
    *at += len;
    out
}

impl Share {
    /// From a share of Frazil, which ends here. It draws the lock keys.
    fn of(from: frazil::key::Share, keys: &Keys, pairs: &Pairs, fresh: &Key) -> Result<Share, Abort> {
        let record = Record::claim(&pairs.profile, &pairs.tie(), &from.group().encode())?;
        let ((lanes, ring, gamma), locks) = (from.points(), draw::locks(keys, &record.kid));
        let (s1, ring, gamma) = (lanes[0].clone(), ring.to_vec(), gamma.to_vec());
        let (own, bound) = (Box::new([0; 32]), Box::new([0; 64]));
        let mut out = Share { record, me: keys.me, own, s1, ring, gamma, locks, bound };
        let vectors = out.vectors();
        let input: [&[u8]; 4] = [fresh, &out.record.kid, &[out.me as u8], &vectors];
        hash::oracle("frazil-outside/own", &input).squeeze(&mut out.own[..]);
        *out.bound = out.digest(keys, pairs);
        Ok(out)
    }

    /// s_1, g_0 Gamma and, slot by slot, the ring form and the lock keys.
    fn vectors(&self) -> Zeroizing<Vec<u8>> {
        let p = &self.record.profile;
        let mut out = Zeroizing::new(Vec::with_capacity(Share::stored_bytes(p) - HEAD + 16));
        wire::put_values(&mut out, &self.s1, 23);
        wire::put_wide(&mut out, &self.gamma, 49);
        for s in 0..p.slots() {
            wire::put_wide(&mut out, &self.ring[s], p.inner.held());
            wire::put_wide(&mut out, &self.locks[s].p, 49);
            self.locks[s].k[0].encode(&mut out);
        }
        out
    }

    /// The digest of the record, both stored forms, the own key and the vectors.
    fn digest(&self, keys: &Keys, pairs: &Pairs) -> Digest {
        let (stores, vectors) = (Zeroizing::new(stores(keys, pairs)), self.vectors());
        hash::digest("frazil-outside/keys", &[&self.record.name, &stores[..], &self.own[..], &vectors])
    }

    /// The public part, as a claim that reports must bear out.
    pub fn record(&self) -> &Record {
        &self.record
    }

    /// The same from a dealt share, for tests.
    #[cfg(feature = "lab")]
    pub fn dealt(from: frazil::key::Share, keys: &Keys, pairs: &Pairs) -> Share {
        Share::of(from, keys, pairs, &[keys.me as u8; 32]).unwrap()
    }

    /// One MAC on the record for each holder. The caller has stored the share. Order on other keys than its own.
    pub fn macs(&self, keys: &Keys, pairs: &Pairs) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            if !self.fits(keys, pairs) {
                return Err(Abort::Order);
            }
            let (p, layer) = (&self.record.profile, pairs.layer(&self.record.kid));
            let mut out = Vec::with_capacity(32 * p.n);
            for j in p.m..p.parties() {
                let name = &self.record.name;
                out.extend_from_slice(&streams::mac(&layer[j], "frazil-outside/key", &[], name, self.me, j));
            }
            ct::open_slice(&out);
            Ok(out)
        })
    }

    /// Bytes of the stored form.
    pub fn stored_bytes(p: &Profile) -> usize {
        let ring = wire::bytes(p.inner.small().m * BOTH, p.inner.held());
        HEAD + wire::bytes(1280, 23) + wire::bytes(GAMMA, 49) + p.slots() * (ring + 57)
    }

    /// The stored form.
    pub fn encode(&self) -> Zeroizing<Vec<u8>> {
        ct::wiped!(STACK, {
            let p = &self.record.profile;
            let mut out = Zeroizing::new(Vec::with_capacity(Share::stored_bytes(p) + 16));
            out.extend_from_slice(&self.record.group.encode());
            out.push(self.me as u8);
            out.extend_from_slice(&self.record.tie);
            out.extend_from_slice(&self.own[..]);
            out.extend_from_slice(&self.bound[..]);
            out.extend_from_slice(&self.vectors());
            out
        })
    }

    /// From the stored form, which must come from an authentic source.
    pub fn decode(p: &Profile, b: &[u8]) -> Result<Share, Abort> {
        ct::wiped!(STACK, {
            if !p.valid() {
                return Err(Abort::Order);
            }
            if b.len() != Share::stored_bytes(p) {
                return Err(Abort::Malformed);
            }
            let (me, mut tie) = (ct::open(b[GROUP_BYTES]) as usize, [0; 64]);
            tie.copy_from_slice(&b[GROUP_BYTES + 1..GROUP_BYTES + 65]);
            let record = Record::claim(p, &ct::open(tie), &b[..GROUP_BYTES])?;
            let (own, bound) = (Box::new([0; 32]), Box::new([0; 64]));
            let (s1, ring, locks) =
                (vec![0; 1280], Vec::with_capacity(p.slots()), Vec::with_capacity(p.slots()));
            let mut out = Share { record, me, own, s1, ring, gamma: Vec::new(), locks, bound };
            let (mut at, mut over) = (HEAD, 0);
            out.own.copy_from_slice(&b[at - 96..at - 64]);
            out.bound.copy_from_slice(&b[at - 64..at]);
            let s1 = Zeroizing::new(read(b, &mut at, 1280, 23, Q as u64, &mut over));
            for i in 0..1280 {
                out.s1[i] = s1[i] as u32;
            }
            out.gamma = read(b, &mut at, GAMMA, 49, large::P, &mut over);
            for _ in 0..p.slots() {
                let (count, bits) = (p.inner.small().m * BOTH, p.inner.held());
                out.ring.push(read(b, &mut at, count, bits, 1 << bits, &mut over));
                let lock = read(b, &mut at, 4, 49, large::P, &mut over);
                out.locks.push(Both { p: lock, k: vec![K::decode(&b[at..at + 32])] });
                at += 32;
            }
            if ct::open(over == 0) && me < p.m { Ok(out) } else { Err(Abort::Malformed) }
        })
    }

    /// Whether these are the keys on which the share was made, and its own values are whole.
    pub fn fits(&self, keys: &Keys, pairs: &Pairs) -> bool {
        ct::wiped!(STACK, {
            let names = self.record.fits(pairs) && keys.me == self.me && pairs.me == self.me;
            names && hash::same(&self.bound[..], &self.digest(keys, pairs))
        })
    }

    /// The lock keys by slot, as a cheater reads its own points.
    #[cfg(feature = "lab")]
    pub fn locks(&self) -> &[Both] {
        &self.locks
    }
}

/// A helper's key generation, which is that of Frazil under a name that hashes the profile, the lists and the run.
pub struct Keygen {
    inner: frazil::keygen::Keygen,
    stored: Box<Zeroizing<Digest>>,
}

impl Keygen {
    /// Order unless set-up and pair keys name one digest of the helpers' keys and one number. It gives the salt.
    pub fn new(keys: &Keys, pairs: &Pairs, fresh: &[u8; 64]) -> Result<(Keygen, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            if keys.terms.holders != pairs.helpers || keys.me != pairs.me {
                return Err(Abort::Order);
            }
            let (p, kid) = (&pairs.profile.inner, stand_in(&pairs.profile, &keys.terms, &pairs.tie()));
            let (inner, salt) = frazil::keygen::Keygen::named(p, keys, &kid, fresh)?;
            Ok((Keygen { inner, stored: Box::new(Zeroizing::new(stores(keys, pairs))) }, salt))
        })
    }

    /// Takes a message, and gives the next one.
    pub fn step(&mut self, keys: &Keys, message: &[u8]) -> Result<Vec<u8>, Abort> {
        self.inner.step(keys, message)
    }

    /// Whether the next reply goes to finish.
    pub fn waits_for_verdict(&self) -> bool {
        self.inner.waits_for_verdict()
    }

    /// Takes the reply to Verdict, and gives the share. Order on other keys than those of new.
    pub fn finish(self, keys: &Keys, pairs: &Pairs, reply: &[u8], fresh: &[u8; 32]) -> Result<Share, Abort> {
        ct::wiped!(STACK, {
            if !hash::same(&self.stored[..], &stores(keys, pairs)) {
                return Err(Abort::Order);
            }
            Share::of(self.inner.finish(keys, reply, fresh)?, keys, pairs, fresh)
        })
    }
}

/// The coordinator's part of a key generation.
pub struct Host {
    inner: frazil::keygen::Host,
    profile: Profile,
    tie: Digest,
    /// What stands for kid, until the request has gone.
    kid: Option<Digest>,
}

impl Host {
    /// For a profile, the terms and name of a set-up, and the digest of lists and run. Order unless the profile is valid
    /// and the terms fit it.
    pub fn new(p: &Profile, terms: &Terms, setup: &Digest, tie: &Digest) -> Result<Host, Abort> {
        if !p.valid() || !p.fits(terms) {
            return Err(Abort::Order);
        }
        let inner = frazil::keygen::Host::new(&p.inner, terms, setup)?;
        Ok(Host { inner, profile: *p, tie: *tie, kid: Some(stand_in(p, terms, tie)) })
    }

    /// Takes the salts and gives the request for each helper, and then takes messages and gives replies.
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        match self.kid.take() {
            Some(kid) => self.inner.named(&kid, messages),
            None => self.inner.round(messages),
        }
    }

    /// After the replies to Verdict, the record as the coordinator saw it. It is a claim that reports must bear out.
    pub fn record(&self) -> Result<Record, Abort> {
        let Some(group) = self.inner.group() else { return Err(Abort::Test) };
        Record::claim(&self.profile, &self.tie, &group.encode())
    }
}
