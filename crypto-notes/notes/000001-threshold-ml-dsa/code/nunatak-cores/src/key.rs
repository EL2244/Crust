//! Keys: what all know, and what a holder stores.
use crate::Abort;
use crate::profile::Form;
use crate::profile::Profile;
use mldsa::Matrix;
use mldsa::Poly;
use mldsa::Q;
use mldsa::Set::MlDsa65;
use seed_engine::fq::DEGREE;
use seed_engine::fq::F;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::keys::Origin;
use seed_engine::keys::Report;
use seed_engine::keys::Terms;
use seed_engine::setup;
use seed_engine::wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Elements of F in a tag key: one for each slot of the transform.
pub const SLOTS: usize = 256;
/// Bytes of a polynomial modulo q.
const POLY: usize = 736;
/// Bytes of a group.
pub const GROUP_BYTES: usize = 4 + 64 + 64 + 32 + 6 * POLY;

/// The public part of a key. The key, tr, the matrix and t belong together, so a caller reads them and cannot change them.
#[derive(Clone)]
pub struct Group {
    /// The profile.
    pub profile: Profile,
    /// The digest of the ordered holders, as in the terms of a set-up.
    pub holders: Digest,
    /// The name of the key.
    pub kid: Digest,
    pub(crate) pk: Vec<u8>,
    pub(crate) tr: [u8; 64],
    pub(crate) a: Box<Matrix>,
    pub(crate) t: [Poly; 6],
}

/// What one holder stores of a key.
pub struct Share {
    /// The public part.
    pub(crate) group: Group,
    /// The holder's number.
    pub(crate) me: usize,
    /// Its points of s_1 and s_2, as transforms.
    pub(crate) s1: Vec<Poly>,
    pub(crate) s2: Vec<Poly>,
    /// Its own tag keys K and K'.
    pub(crate) tag: Vec<F>,
    pub(crate) bit_tag: Vec<K>,
    /// Its points of K_v, K'_v and sigma_v, holder by holder.
    pub(crate) tags: Vec<F>,
    pub(crate) bit_tags: Vec<K>,
    pub(crate) sigmas: Vec<F>,
    /// The lasting key that only this holder has.
    pub(crate) own: Box<Key>,
    /// Whether it was generated or imported, and from which owner.
    pub(crate) origin: Origin,
    /// The digest of all the above and of the stored keys that serve it.
    pub(crate) setup: Box<Digest>,
}

impl Drop for Share {
    fn drop(&mut self) {
        self.s1.zeroize();
        self.s2.zeroize();
        self.tag.zeroize();
        self.bit_tag.zeroize();
        self.tags.zeroize();
        self.bit_tags.zeroize();
        self.sigmas.zeroize();
        self.own.zeroize();
        self.setup.zeroize();
        #[cfg(not(lean))]
        self.origin.wipe();
    }
}

/// Whether terms hold the digest of these ML-KEM keys, one for each holder.
pub fn lists(terms: &Terms, kems: &[Vec<u8>]) -> bool {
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
pub fn recorded(keys: &Keys, dealer: Option<&[u8]>, kems: &[Vec<u8>]) -> bool {
    let from = match dealer {
        Some(key) => Origin::of(key),
        None => Origin::Run,
    };
    (keys.origin() == from) & lists(&keys.terms, kems)
}

/// The element of F in slot s of eleven transforms: five of a nonce's kind, then six of a core's kind.
pub fn slot(first: &[Poly], second: &[Poly], s: usize) -> F {
    let mut out = [0; DEGREE];
    for i in 0..5 {
        out[i] = first[i][s];
    }
    for i in 0..6 {
        out[5 + i] = second[i][s];
    }
    F(out)
}

/// The 256 elements <8 s_1, -16 s_2>, from transforms of the key's parts or of points of them.
pub(crate) fn scaled(s1: &[Poly], s2: &[Poly]) -> Vec<F> {
    let mut out = Vec::with_capacity(SLOTS);
    for s in 0..SLOTS {
        let mut x = slot(s1, s2, s);
        for i in 0..DEGREE {
            x.0[i] = mldsa::ring::mul(x.0[i], if i < 5 { 8 } else { Q - 16 });
        }
        out.push(x);
        x.zeroize();
    }
    out
}

/// The profile of four bytes.
pub fn profile_of(b: &[u8]) -> Result<Profile, Abort> {
    if b.len() != 4 {
        return Err(Abort::Malformed);
    }
    #[cfg(feature = "sealed")]
    if b[0] >= 128 {
        return Ok(profile_of(&[b[0] - 128, b[1], b[2], b[3]])?.with_seals());
    }
    let form = if b[0] & 1 == 0 { Form::Exact } else { Form::Coarse };
    let (f, stages) = (b[1] as usize & 31, b[3] as usize & 7);
    let row = if b[3] < 8 {
        Profile::row(form, f, b[2] as usize, stages)
    } else {
        Profile::packed(form, f, stages)
    };
    match row.ok_or(Abort::Order)?.approved_by(b[0] as usize >> 1) {
        Some(p) if p.encode() == b => Ok(p),
        _ => Err(Abort::Order),
    }
}

fn put_polys(out: &mut Vec<u8>, values: &[Poly]) {
    for i in 0..values.len() {
        wire::put_values(out, &values[i], 23);
    }
}

fn put_fs(out: &mut Vec<u8>, values: &[F]) {
    for i in 0..values.len() {
        wire::put_f(out, &values[i]);
    }
}

fn put_ks(out: &mut Vec<u8>, values: &[K]) {
    for i in 0..values.len() {
        values[i].encode(out);
    }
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

    /// The encoded ML-DSA-65 public key.
    pub fn pk(&self) -> &[u8] {
        &self.pk
    }

    /// Its hash tr.
    pub fn tr(&self) -> &[u8; 64] {
        &self.tr
    }

    /// The matrix.
    pub fn matrix(&self) -> &Matrix {
        &self.a
    }

    /// t, in full.
    pub fn t(&self) -> &[Poly; 6] {
        &self.t
    }

    /// The profile, the holders, kid, rho and t.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(GROUP_BYTES);
        out.extend_from_slice(&self.profile.encode());
        out.extend_from_slice(&self.holders);
        out.extend_from_slice(&self.kid);
        out.extend_from_slice(&self.pk[..32]);
        put_polys(&mut out, &self.t);
        out
    }

    /// From its bytes, which must come from an authentic source.
    pub fn decode(b: &[u8]) -> Result<Group, Abort> {
        if b.len() != GROUP_BYTES {
            return Err(Abort::Malformed);
        }
        let profile = profile_of(&b[..4])?;
        let values = wire::take_residues(&b[164..], 1536)?;
        let (mut holders, mut kid, mut rho, mut t) = ([0; 64], [0; 64], [0; 32], [[0; 256]; 6]);
        holders.copy_from_slice(&b[4..68]);
        kid.copy_from_slice(&b[68..132]);
        rho.copy_from_slice(&b[132..164]);
        for i in 0..6 {
            t[i].copy_from_slice(&values[256 * i..256 * (i + 1)]);
        }
        Group::new(&profile, &holders, &kid, &rho, &t).ok_or(Abort::Malformed)
    }
}

/// Bytes of the secret vectors of a share.
pub(crate) fn vector_bytes(p: &Profile) -> usize {
    let words = p.words()[p.slots];
    11 * POLY + 32 * (SLOTS + words) + 32 * p.n * (2 * SLOTS + words)
}

/// Reads count secret residues of 23 bits from place at, and notes in over whether one is q or more.
fn secret_residues(b: &[u8], at: usize, out: &mut [u32], over: &mut u32) {
    let (mut held, mut have, mut at) = (0u64, 0usize, at);
    for i in 0..out.len() {
        while have < 23 {
            held |= (b[at] as u64) << have;
            at += 1;
            have += 8;
        }
        out[i] = held as u32 & ((1 << 23) - 1);
        *over |= (Q - 1).wrapping_sub(out[i]) >> 31;
        held >>= 23;
        have -= 23;
    }
    *over |= held as u32;
}

fn secret_polys(b: &[u8], at: usize, count: usize, over: &mut u32) -> Vec<Poly> {
    let mut out = vec![[0; 256]; count];
    for i in 0..count {
        secret_residues(b, at + POLY * i, &mut out[i], over);
    }
    out
}

fn secret_f(b: &[u8], at: usize, count: usize, over: &mut u32) -> Vec<F> {
    let mut out = vec![F::ZERO; count];
    for i in 0..count {
        secret_residues(b, at + 32 * i, &mut out[i].0, over);
    }
    out
}

fn secret_k(b: &[u8], at: usize, count: usize) -> Vec<K> {
    let mut out = vec![K::ZERO; count];
    for i in 0..count {
        out[i] = K::decode(&b[at + 32 * i..at + 32 * (i + 1)]);
    }
    out
}

/// The key that only one holder has, from fresh bytes and the secret vectors of its share.
pub(crate) fn own_key(fresh: &[u8; 32], kid: &Digest, me: usize, vectors: &[u8]) -> Key {
    let mut out = [0; 32];
    seed_engine::hash::oracle("nunatak-cores/own", &[fresh, kid, &[me as u8], vectors]).squeeze(&mut out);
    out
}

/// Bytes of stack that a call on a share overwrites.
pub(crate) const STACK: usize = 1 << 17;

/// The digest of a share and of the digest that ends its holder's stored keys.
fn bound(share: &Share, stored: &[u8]) -> Zeroizing<Digest> {
    Zeroizing::new(hash::digest("nunatak-cores/keys", &[&share.body(), stored]))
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
        GROUP_BYTES + 162 + vector_bytes(&self.group.profile)
    }

    /// Appends the points of s_1 and s_2, the own tag keys, and the points of all K_v, K'_v and sigma_v.
    pub(crate) fn put_vectors(&self, out: &mut Vec<u8>) {
        put_polys(out, &self.s1);
        put_polys(out, &self.s2);
        put_fs(out, &self.tag);
        put_ks(out, &self.bit_tag);
        put_fs(out, &self.tags);
        put_ks(out, &self.bit_tags);
        put_fs(out, &self.sigmas);
    }

    /// From the bytes that put_vectors writes.
    pub(crate) fn of_vectors(group: Group, me: usize, own: &Key, b: &[u8]) -> Result<Share, Abort> {
        let (n, words) = (group.profile.n, group.profile.words()[group.profile.slots]);
        if me >= n || b.len() != vector_bytes(&group.profile) {
            return Err(Abort::Malformed);
        }
        let (mut over, at) = (0, 11 * POLY);
        let (tags, bit_tags) = (at + 32 * (SLOTS + words), at + 32 * (SLOTS + words + n * SLOTS));
        let share = Share {
            group,
            me,
            s1: secret_polys(b, 0, 5, &mut over),
            s2: secret_polys(b, 5 * POLY, 6, &mut over),
            tag: secret_f(b, at, SLOTS, &mut over),
            bit_tag: secret_k(b, at + 32 * SLOTS, words),
            tags: secret_f(b, tags, n * SLOTS, &mut over),
            bit_tags: secret_k(b, bit_tags, n * words),
            sigmas: secret_f(b, bit_tags + 32 * n * words, n * SLOTS, &mut over),
            own: Box::new(*own),
            origin: Origin::Run,
            setup: Box::new([0; 64]),
        };
        if ct::open(over != 0) { Err(Abort::Malformed) } else { Ok(share) }
    }

    /// The stored form: the group, the holder's number, its own key, its vectors, its origin and the digest.
    pub fn encode(&self) -> Zeroizing<Vec<u8>> {
        ct::wiped!(STACK, {
            let mut out = self.body();
            out.extend_from_slice(&self.setup[..]);
            out
        })
    }

    fn body(&self) -> Zeroizing<Vec<u8>> {
        let mut out = Zeroizing::new(Vec::with_capacity(self.stored_bytes()));
        out.extend_from_slice(&self.group.encode());
        out.push(self.me as u8);
        out.extend_from_slice(&self.own[..]);
        self.put_vectors(&mut out);
        out.extend_from_slice(&self.origin.encode());
        out
    }

    /// Admits the keys whose stored form ends with this digest.
    pub(crate) fn bind(&mut self, origin: Origin, stored: &[u8]) {
        self.origin = origin;
        let digest = bound(self, stored);
        self.setup.copy_from_slice(&digest[..]);
    }

    /// From the stored form. It tests lengths and ranges only, so the store must be authenticated.
    pub fn decode(b: &[u8]) -> Result<Share, Abort> {
        ct::wiped!(STACK, {
            if b.len() < GROUP_BYTES + 162 {
                return Err(Abort::Malformed);
            }
            let (group, mut own) = (Group::decode(&b[..GROUP_BYTES])?, Zeroizing::new([0; 32]));
            own.copy_from_slice(&b[GROUP_BYTES + 1..GROUP_BYTES + 33]);
            let (me, end) = (b[GROUP_BYTES] as usize, b.len() - 129);
            let mut share = Share::of_vectors(group, me, &own, &b[GROUP_BYTES + 33..end])?;
            share.origin = Origin::decode(&b[end..end + 65])?;
            share.setup.copy_from_slice(&b[end + 65..]);
            Ok(share)
        })
    }

    /// Takes the own key from sealed keys, on the group and the vectors. Order on plain keys.
    #[cfg(feature = "sealed")]
    pub(crate) fn derive_own(&mut self, keys: &Keys) -> Result<(), Abort> {
        let mut held = Zeroizing::new(Vec::with_capacity(vector_bytes(&self.group.profile)));
        self.put_vectors(&mut held);
        let named = Zeroizing::new(hash::digest("nunatak-cores/share", &[&self.group.encode(), &held]));
        self.own.copy_from_slice(&keys.own(&named).ok_or(Abort::Order)?[..]);
        Ok(())
    }

    pub(crate) fn matches(&self, keys: &Keys) -> bool {
        #[cfg(feature = "sealed")]
        let form = self.group.profile.sealed == keys.sealed();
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

    /// The points of s_1 and s_2 (transforms), and of K_v, K'_v and sigma_v, with the own tag keys, for tests.
    #[cfg(feature = "lab")]
    #[allow(clippy::type_complexity)]
    pub fn opened(&self) -> (&[Poly], &[Poly], [&[F]; 3], [&[K]; 2]) {
        (&self.s1, &self.s2, [&self.tags, &self.sigmas, &self.tag], [&self.bit_tags, &self.bit_tag])
    }
}
