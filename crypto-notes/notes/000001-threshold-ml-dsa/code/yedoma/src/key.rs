//! Keys: what all know, and what a holder stores.
use crate::Abort;
use crate::profile::KEY;
use crate::profile::Profile;
use mldsa::Matrix;
use mldsa::Poly;
use mldsa::Q;
use mldsa::Set::MlDsa65;
use seed_engine::fp;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use seed_engine::keys::Origin;
use seed_engine::keys::Report;
use seed_engine::keys::Terms;
use seed_engine::setup;
use seed_engine::wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Bytes of a group.
pub const GROUP_BYTES: usize = 8 + 64 + 64 + 32 + 6 * 736;
/// Bytes of stack that a call on a share overwrites.
pub(crate) const STACK: usize = 1 << 16;

/// The public part of a key.
#[derive(Clone)]
pub struct Group {
    /// The profile.
    pub profile: Profile,
    /// The digest of the ordered holders, as in the terms of a set-up.
    pub holders: Digest,
    /// The name of the key.
    pub kid: Digest,
    /// The encoded ML-DSA-65 public key.
    pub pk: Vec<u8>,
    /// Its hash tr.
    pub tr: [u8; 64],
    /// The matrix.
    pub a: Box<Matrix>,
    /// t, in full.
    pub t: [Poly; 6],
}

/// What one holder stores of a key.
pub struct Share {
    /// The public part.
    pub(crate) group: Group,
    /// The holder's number.
    pub(crate) me: usize,
    /// Its points modulo q of the coefficients of s_1 and s_2, in slot 0.
    pub(crate) long: Vec<u32>,
    /// Its points modulo p of the same, slot by slot.
    pub(crate) short: Vec<Vec<u32>>,
    /// Whether it was generated or imported, and from which owner.
    pub(crate) origin: Origin,
    /// The digest of all the above and of the stored keys that serve it.
    pub(crate) setup: Box<Digest>,
}

impl Drop for Share {
    fn drop(&mut self) {
        self.long.zeroize();
        self.short.zeroize();
        self.setup.zeroize();
        #[cfg(not(lean))]
        self.origin.wipe();
    }
}

/// The digest that names the holder of this public key as an origin.
pub(crate) fn named(key: &[u8]) -> Digest {
    match Origin::of(key) {
        Origin::Dealt(digest) => digest,
        Origin::Run => [0; 64],
    }
}

/// Whether terms hold the digest of these ML-KEM keys, one for each holder.
pub(crate) fn lists(terms: &Terms, kems: &[Vec<u8>]) -> bool {
    if kems.len() != terms.n {
        return false;
    }
    match setup::holders(kems) {
        Some(digest) => digest == terms.holders,
        None => false,
    }
}

/// Whether keys come from the dealer with this public key, or from a run if there is none, and serve the holders of
/// these ML-KEM keys.
pub(crate) fn recorded(keys: &Keys, dealer: Option<&[u8]>, kems: &[Vec<u8>]) -> bool {
    let from = match dealer {
        Some(key) => Origin::of(key),
        None => Origin::Run,
    };
    (keys.origin() == from) & lists(&keys.terms, kems)
}

/// The digest of a share and of the digest that ends its holder's stored keys.
fn bound(share: &Share, stored: &[u8]) -> Zeroizing<Digest> {
    Zeroizing::new(hash::digest("yedoma/keys", &[&share.body(), stored]))
}

impl Group {
    /// From rho and t. None if ExpandA runs out of bytes.
    pub(crate) fn new(
        profile: &Profile,
        holders: &Digest,
        kid: &Digest,
        rho: &[u8; 32],
        t: &[Poly; 6],
    ) -> Option<Group> {
        let (a, whole) = mldsa::sample::try_expand_a(MlDsa65, rho);
        let (mut low, mut pk) = (*t, vec![0u8; MlDsa65.pk_len()]);
        mldsa::sign::split_public(MlDsa65, rho, &mut low, &mut pk);
        let (tr, a) = (mldsa::hash::tr(&pk), Box::new(a));
        if whole {
            Some(Group { profile: *profile, holders: *holders, kid: *kid, pk, tr, a, t: *t })
        } else {
            None
        }
    }

    /// The profile, the holders, kid, rho and t.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(GROUP_BYTES);
        out.extend_from_slice(&self.profile.encode());
        out.extend_from_slice(&self.holders);
        out.extend_from_slice(&self.kid);
        out.extend_from_slice(&self.pk[..32]);
        for i in 0..6 {
            wire::put_values(&mut out, &self.t[i], 23);
        }
        out
    }

    /// From its bytes, which must come from an authentic source.
    pub fn decode(b: &[u8]) -> Result<Group, Abort> {
        if b.len() != GROUP_BYTES {
            return Err(Abort::Malformed);
        }
        let profile = Profile::decode(&b[..8])?;
        let values = wire::take_residues(&b[168..], 1536)?;
        let (mut holders, mut kid, mut rho, mut t) = ([0; 64], [0; 64], [0; 32], [[0; 256]; 6]);
        holders.copy_from_slice(&b[8..72]);
        kid.copy_from_slice(&b[72..136]);
        rho.copy_from_slice(&b[136..168]);
        for i in 0..6 {
            t[i].copy_from_slice(&values[256 * i..256 * (i + 1)]);
        }
        Group::new(&profile, &holders, &kid, &rho, &t).ok_or(Abort::Malformed)
    }
}

/// Bytes of the secret vectors of a share.
pub(crate) fn vector_bytes(p: &Profile) -> usize {
    KEY * (23 + 10 * p.slots) / 8
}

/// Reads the 2,816 secret values of a vector, and notes in over whether one reaches the modulus.
fn secret(b: &[u8], bits: usize, modulus: u32, over: &mut u32) -> Vec<u32> {
    let (mut out, mut held, mut have, mut at) = (vec![0; KEY], 0u64, 0, 0);
    for i in 0..KEY {
        while have < bits {
            held |= (b[at] as u64) << have;
            at += 1;
            have += 8;
        }
        out[i] = held as u32 & ((1 << bits) - 1);
        *over |= (modulus - 1).wrapping_sub(out[i]) >> 31;
        held >>= bits;
        have -= bits;
    }
    out
}

impl Share {
    /// The public part. It changes only with the whole share.
    pub fn group(&self) -> &Group {
        &self.group
    }

    /// The holder's number.
    pub fn me(&self) -> usize {
        self.me
    }

    /// Bytes of the stored form.
    pub fn stored_bytes(&self) -> usize {
        GROUP_BYTES + 130 + vector_bytes(&self.group.profile)
    }

    /// Admits the keys whose stored form ends with this digest.
    pub(crate) fn bind(&mut self, origin: Origin, stored: &[u8]) {
        self.origin = origin;
        let digest = bound(self, stored);
        self.setup.copy_from_slice(&digest[..]);
    }

    fn body(&self) -> Zeroizing<Vec<u8>> {
        let mut out = Zeroizing::new(Vec::with_capacity(self.stored_bytes()));
        out.extend_from_slice(&self.group.encode());
        out.push(self.me as u8);
        self.put_vectors(&mut out);
        out.extend_from_slice(&self.origin.encode());
        out
    }

    /// Appends the points modulo q, and then those modulo p, slot by slot.
    pub(crate) fn put_vectors(&self, out: &mut Vec<u8>) {
        wire::put_values(out, &self.long, 23);
        for s in 0..self.short.len() {
            wire::put_values(out, &self.short[s], 10);
        }
    }

    /// From the bytes that put_vectors writes.
    pub(crate) fn of_vectors(group: Group, me: usize, b: &[u8]) -> Result<Share, Abort> {
        if me >= group.profile.n || b.len() != vector_bytes(&group.profile) {
            return Err(Abort::Malformed);
        }
        let (mut over, slots) = (0, group.profile.slots);
        let long = secret(b, 23, Q, &mut over);
        let (short, origin, setup) = (Vec::with_capacity(slots), Origin::Run, Box::new([0; 64]));
        let mut share = Share { group, me, long, short, origin, setup };
        for s in 0..slots {
            share.short.push(secret(&b[KEY * (23 + 10 * s) / 8..], 10, fp::MOD, &mut over));
        }
        if ct::open(over != 0) { Err(Abort::Malformed) } else { Ok(share) }
    }

    /// The stored form: the group, the holder's number, its vectors, its origin and the digest.
    pub fn encode(&self) -> Zeroizing<Vec<u8>> {
        ct::wiped!(STACK, {
            let mut out = self.body();
            out.extend_from_slice(&self.setup[..]);
            out
        })
    }

    /// From the stored form. It tests lengths and ranges only, so the store must be authenticated.
    pub fn decode(b: &[u8]) -> Result<Share, Abort> {
        ct::wiped!(STACK, {
            if b.len() < GROUP_BYTES + 130 {
                return Err(Abort::Malformed);
            }
            let (group, me, end) =
                (Group::decode(&b[..GROUP_BYTES])?, b[GROUP_BYTES] as usize, b.len() - 129);
            let mut share = Share::of_vectors(group, me, &b[GROUP_BYTES + 1..end])?;
            share.origin = Origin::decode(&b[end..end + 65])?;
            share.setup.copy_from_slice(&b[end + 65..]);
            Ok(share)
        })
    }

    fn matches(&self, keys: &Keys) -> bool {
        #[cfg(feature = "sealed")]
        let form = self.group.profile.sealed() == keys.sealed();
        #[cfg(not(feature = "sealed"))]
        let form = !keys.sealed();
        let (p, terms) = (&self.group.profile, &keys.terms);
        let kind = form && keys.family().is_empty();
        kind && p.fits(terms) && terms.holders == self.group.holders && keys.me == self.me
    }

    /// Whether these are the keys that the share has admitted, and the share is unchanged.
    pub fn fits(&self, keys: &Keys) -> bool {
        ct::wiped!(STACK, {
            self.matches(keys) && hash::same(&self.setup[..], &bound(self, &keys.digest()[..])[..])
        })
    }

    /// Binds a changed share to these keys, as a forger of the store does.
    #[cfg(feature = "lab")]
    pub fn forge(&mut self, keys: &Keys) {
        self.bind(self.origin, &keys.digest()[..]);
    }

    /// What the holder reports of its key. None unless these keys fit.
    pub fn report(&self, keys: &Keys) -> Option<Report> {
        let g = &self.group;
        if self.fits(keys) {
            Some(Report::of(keys, &g.kid, &g.tr, &g.profile.encode(), self.origin))
        } else {
            None
        }
    }

    /// The points modulo q and modulo p, for tests.
    #[cfg(feature = "lab")]
    pub fn opened(&self) -> (&[u32], &[Vec<u32>]) {
        (&self.long, &self.short)
    }
}
