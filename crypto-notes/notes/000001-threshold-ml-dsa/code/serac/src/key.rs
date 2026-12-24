//! Keys: what all know, and what a holder stores.
use crate::Abort;
use crate::deposits::GAMMA;
use crate::profile::Kind;
use crate::profile::NONCE;
use crate::profile::Profile;
use crate::profile::VERSION;
use mldsa::Matrix;
use mldsa::Poly;
use mldsa::Q;
use mldsa::Set::MlDsa65;
use nunatak_cores::key::SLOTS;
use seed_engine::fq::DEGREE;
use seed_engine::fq::F;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::keys::Origin;
use seed_engine::keys::Report;
use seed_engine::prime::P;
use seed_engine::wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Bytes of a polynomial modulo q.
const POLY: usize = 736;
/// Bytes of a group.
pub const GROUP_BYTES: usize = 5 + 3 * 64 + 32 + 6 * POLY;
/// Elements of K in a tag key.
pub(crate) const WORDS: usize = 24;
/// Bytes of stack that a call on a share overwrites, as a best effort.
pub(crate) const STACK: usize = 1 << 17;

/// The public part of a key. The key, t, A and tr belong together, so a caller reads them and cannot change them.
///
/// ```
/// fn read(group: &serac::key::Group) -> u8 {
///     group.pk()[0] ^ group.tr()[0]
/// }
/// ```
///
/// ```compile_fail
/// fn change(group: &mut serac::key::Group) {
///     group.pk.clear();
/// }
/// ```
///
/// ```compile_fail
/// fn change(group: &mut serac::key::Group) {
///     group.t[0][0] = 0;
/// }
/// ```
///
/// ```compile_fail
/// fn change(group: &mut serac::key::Group, other: serac::key::Group) {
///     group.a = other.a;
/// }
/// ```
///
/// ```compile_fail
/// fn change(group: &mut serac::key::Group) {
///     group.tr[0] = 0;
/// }
/// ```
#[derive(Clone)]
pub struct Group {
    /// The profile.
    pub profile: Profile,
    /// The digest of the holders.
    pub holders: Digest,
    /// The name of the one set-up that serves the key.
    pub setup: Digest,
    /// The name of the key.
    pub kid: Digest,
    pub(crate) pk: Vec<u8>,
    pub(crate) t: [Poly; 6],
    pub(crate) a: Box<Matrix>,
    pub(crate) tr: [u8; 64],
}

fn put_polys(out: &mut Vec<u8>, values: &[Poly]) {
    for i in 0..values.len() {
        wire::put_values(out, &values[i], 23);
    }
}

impl Group {
    /// From the names of holders, set-up and key, rho and t. None if ExpandA runs out of bytes.
    pub(crate) fn new(p: &Profile, names: [&Digest; 3], rho: &[u8; 32], t: &[Poly; 6]) -> Option<Group> {
        let (a, whole) = mldsa::sample::try_expand_a(MlDsa65, rho);
        let (mut low, mut pk) = (*t, vec![0u8; MlDsa65.pk_len()]);
        mldsa::sign::split_public(MlDsa65, rho, &mut low, &mut pk);
        let (tr, a, [holders, setup, kid]) = (mldsa::hash::tr(&pk), Box::new(a), names);
        if whole {
            Some(Group { profile: *p, holders: *holders, setup: *setup, kid: *kid, pk, t: *t, a, tr })
        } else {
            None
        }
    }

    /// The encoded ML-DSA-65 public key.
    pub fn pk(&self) -> &[u8] {
        &self.pk
    }

    /// All of t.
    pub fn t(&self) -> &[Poly; 6] {
        &self.t
    }

    /// A, transformed.
    pub fn matrix(&self) -> &Matrix {
        &self.a
    }

    /// tr.
    pub fn tr(&self) -> &[u8; 64] {
        &self.tr
    }

    /// tr, for tests that change it.
    #[cfg(feature = "lab")]
    pub fn forge(&mut self) -> &mut [u8; 64] {
        &mut self.tr
    }

    /// The profile, the holders, the set-up, kid, rho and t.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(GROUP_BYTES);
        out.extend_from_slice(&self.profile.encode());
        out.extend_from_slice(&self.holders);
        out.extend_from_slice(&self.setup);
        out.extend_from_slice(&self.kid);
        out.extend_from_slice(&self.pk[..32]);
        put_polys(&mut out, &self.t);
        out
    }

    /// From its bytes, which must come from an authentic source. Order on another version or no row.
    pub fn decode(b: &[u8]) -> Result<Group, Abort> {
        if b.len() != GROUP_BYTES {
            return Err(Abort::Malformed);
        }
        let row = Profile::row(b[0] as usize, b[1] as usize, b[2] as usize, b[3] as usize);
        #[cfg(not(feature = "sealed"))]
        let (Some(profile), VERSION) = (row, b[4]) else { return Err(Abort::Order) };
        #[cfg(feature = "sealed")]
        let (Some(profile), VERSION) = crate::sealed::form(row, b[4]) else { return Err(Abort::Order) };
        let values = wire::take_residues(&b[229..], 1536)?;
        let (mut holders, mut setup, mut kid) = ([0; 64], [0; 64], [0; 64]);
        let (mut rho, mut t) = ([0; 32], [[0; 256]; 6]);
        holders.copy_from_slice(&b[5..69]);
        setup.copy_from_slice(&b[69..133]);
        kid.copy_from_slice(&b[133..197]);
        rho.copy_from_slice(&b[197..229]);
        for i in 0..6 {
            t[i].copy_from_slice(&values[256 * i..256 * (i + 1)]);
        }
        Group::new(&profile, [&holders, &setup, &kid], &rho, &t).ok_or(Abort::Malformed)
    }
}

/// What a holder stores.
pub struct Share {
    /// The public part.
    pub(crate) group: Group,
    /// Its number.
    pub(crate) me: usize,
    /// The key that only this holder has.
    pub(crate) own: Box<Key>,
    /// Points modulo q of the transforms of s_1 and s_2.
    pub(crate) s1: Vec<Poly>,
    pub(crate) s2: Vec<Poly>,
    /// For each slot the m planes of its points of s_1 modulo 2^17.
    pub(crate) ring: Vec<Vec<u64>>,
    /// Points modulo P of Gamma_0 to Gamma_127.
    pub(crate) gamma: Vec<u64>,
    /// In the first kind its own tag keys over F and over K, its points of those of all holders, and of all sigma_v.
    pub(crate) tag: (Vec<F>, Vec<K>),
    pub(crate) tags: (Vec<F>, Vec<K>),
    pub(crate) sigmas: Vec<F>,
    /// Whether it was generated or dealt, and by whom.
    pub(crate) origin: Origin,
    /// The digest of all the above and of the stored keys of its set-up.
    pub(crate) keys: Box<Digest>,
}

impl Drop for Share {
    fn drop(&mut self) {
        self.own.zeroize();
        self.s1.zeroize();
        self.s2.zeroize();
        self.ring.zeroize();
        self.gamma.zeroize();
        self.tag.zeroize();
        self.tags.zeroize();
        self.sigmas.zeroize();
        self.keys.zeroize();
        #[cfg(not(lean))]
        self.origin.wipe();
    }
}

/// The holders that have tag keys.
pub(crate) fn tagged(p: &Profile) -> usize {
    if p.kind == Kind::First { p.cores.n } else { 0 }
}

/// Bytes of the secret vectors of a share.
pub(crate) fn vector_bytes(p: &Profile) -> usize {
    let (ring, n) = (p.cores.slots * wire::bytes(p.cores.small().m * NONCE, 17), tagged(p));
    11 * POLY
        + ring
        + wire::bytes(GAMMA, 49)
        + 32 * ((n > 0) as usize * (SLOTS + WORDS) + n * (2 * SLOTS + WORDS))
}

/// Secret values are read in order, and over notes a value out of range or a fill bit that is set.
#[derive(Default)]
struct Place {
    at: usize,
    over: u64,
}

/// The low halves of the words.
fn narrow(out: &mut [u32], wide: &[u64]) {
    for j in 0..out.len() {
        out[j] = wide[j] as u32;
    }
}

impl Place {
    fn values(&mut self, b: &[u8], out: &mut [u64], bits: usize, bound: u64) {
        let len = wire::bytes(out.len(), bits);
        out.fill(0);
        wire::add_wide(out, &b[self.at..self.at + len], bits, true);
        for i in 0..out.len() {
            self.over |= (bound - 1).wrapping_sub(out[i]) >> 63;
        }
        self.at += len;
        self.over |= b[self.at - 1] as u64 >> ((out.len() * bits - 1) % 8 + 1);
    }

    fn polys(&mut self, b: &[u8], count: usize) -> Vec<Poly> {
        let (mut out, mut wide) = (vec![[0; 256]; count], [0; 256]);
        for i in 0..count {
            self.values(b, &mut wide, 23, Q as u64);
            narrow(&mut out[i], &wide);
        }
        out
    }

    fn rings(&mut self, b: &[u8], count: usize, len: usize) -> Vec<Vec<u64>> {
        let mut out = vec![vec![0; len]; count];
        for s in 0..count {
            self.values(b, &mut out[s], 17, 1 << 17);
        }
        out
    }

    fn f(&mut self, b: &[u8], count: usize) -> Vec<F> {
        let (mut out, mut wide) = (vec![F::ZERO; count], [0; DEGREE]);
        for i in 0..count {
            self.values(b, &mut wide, 23, Q as u64);
            narrow(&mut out[i].0, &wide);
        }
        out
    }

    fn k(&mut self, b: &[u8], count: usize) -> Vec<K> {
        let mut out = vec![K::ZERO; count];
        for i in 0..count {
            out[i] = K::decode(&b[self.at + 32 * i..self.at + 32 * (i + 1)]);
        }
        self.at += 32 * count;
        out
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

/// The digest of a share and of the digest that ends its holder's stored keys.
fn bound(share: &Share, stored: &[u8]) -> Zeroizing<Digest> {
    Zeroizing::new(hash::digest("serac/keys", &[&share.body(), stored]))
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

    /// Appends the points of s_1 and s_2, of s_1 in each slot and of Gamma, the own tag keys, the points of all tag
    /// keys and those of all sigma_v.
    pub(crate) fn put_vectors(&self, out: &mut Vec<u8>) {
        put_polys(out, &self.s1);
        put_polys(out, &self.s2);
        for s in 0..self.ring.len() {
            wire::put_wide(out, &self.ring[s], 17);
        }
        wire::put_wide(out, &self.gamma, 49);
        put_fs(out, &self.tag.0);
        put_ks(out, &self.tag.1);
        put_fs(out, &self.tags.0);
        put_ks(out, &self.tags.1);
        put_fs(out, &self.sigmas);
    }

    /// From the bytes that put_vectors writes, with no own key and no admitted keys.
    pub(crate) fn of_vectors(group: Group, me: usize, b: &[u8]) -> Result<Share, Abort> {
        let p = group.profile;
        if me >= p.cores.n || b.len() != vector_bytes(&p) {
            return Err(Abort::Malformed);
        }
        let (mut at, n) = (Place::default(), tagged(&p));
        let (s1, s2) = (at.polys(b, 5), at.polys(b, 6));
        let (ring, mut gamma) = (at.rings(b, p.cores.slots, p.cores.small().m * NONCE), vec![0; GAMMA]);
        at.values(b, &mut gamma, 49, P);
        let tag = (at.f(b, (n > 0) as usize * SLOTS), at.k(b, (n > 0) as usize * WORDS));
        let (tags, sigmas) = ((at.f(b, n * SLOTS), at.k(b, n * WORDS)), at.f(b, n * SLOTS));
        let (own, origin, keys) = (Box::new([0; 32]), Origin::Run, Box::new([0; 64]));
        let share = Share { group, me, own, s1, s2, ring, gamma, tag, tags, sigmas, origin, keys };
        if ct::open(at.over != 0) { Err(Abort::Malformed) } else { Ok(share) }
    }

    /// Draws the key that only this holder has, from fresh bytes and its vectors.
    pub(crate) fn draw_own(&mut self, fresh: &[u8; 32]) {
        let mut vectors = Zeroizing::new(Vec::with_capacity(vector_bytes(&self.group.profile)));
        self.put_vectors(&mut vectors);
        let parts: [&[u8]; 4] = [fresh, &self.group.kid, &[self.me as u8], &vectors];
        hash::oracle("serac/own", &parts).squeeze(&mut self.own[..]);
    }

    /// The stored form: the group, the holder's number, its own key, its vectors, its origin and the digest.
    pub fn encode(&self) -> Zeroizing<Vec<u8>> {
        ct::wiped!(STACK, {
            let mut out = self.body();
            out.extend_from_slice(&self.keys[..]);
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
        self.keys.copy_from_slice(&digest[..]);
    }

    /// From the stored form. It tests lengths and ranges only, so the store must be authenticated.
    pub fn decode(b: &[u8]) -> Result<Share, Abort> {
        ct::wiped!(STACK, {
            if b.len() < GROUP_BYTES + 162 {
                return Err(Abort::Malformed);
            }
            let (group, end) = (Group::decode(&b[..GROUP_BYTES])?, b.len() - 129);
            let mut share = Share::of_vectors(group, b[GROUP_BYTES] as usize, &b[GROUP_BYTES + 33..end])?;
            share.own.copy_from_slice(&b[GROUP_BYTES + 1..GROUP_BYTES + 33]);
            share.origin = Origin::decode(&b[end..end + 65])?;
            share.keys.copy_from_slice(&b[end + 65..]);
            Ok(share)
        })
    }

    pub(crate) fn names(&self, keys: &Keys) -> bool {
        let (group, terms) = (&self.group, &keys.terms);
        #[cfg(feature = "sealed")]
        let form = group.profile.sealed == keys.sealed();
        #[cfg(not(feature = "sealed"))]
        let form = !keys.sealed();
        form && keys.family().is_empty()
            && group.profile.fits(terms)
            && terms.holders == group.holders
            && keys.name == group.setup
            && keys.me == self.me
    }

    /// Whether these are the keys that the share has admitted, and the share is unchanged.
    pub fn fits(&self, keys: &Keys) -> bool {
        ct::wiped!(STACK, {
            self.names(keys) && hash::same(&self.keys[..], &bound(self, &keys.digest()[..])[..])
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
}

/// What a cheater reads of its own share.
#[cfg(feature = "lab")]
impl Share {
    /// The points of s_1 and s_2 (transforms), of s_1 in each slot, and of Gamma.
    #[allow(clippy::type_complexity)]
    pub fn points(&self) -> (&[Poly], &[Poly], &[Vec<u64>], &[u64]) {
        (&self.s1, &self.s2, &self.ring, &self.gamma)
    }

    /// The own tag key over F, the points of all such keys and of all sigma_v, and the first two over K.
    pub fn tags(&self) -> ([&[F]; 3], [&[K]; 2]) {
        ([&self.tag.0, &self.tags.0, &self.sigmas], [&self.tag.1, &self.tags.1])
    }
}

/// The key test: the most that Gamma_0 and the sum of the squares of Gamma_1 to Gamma_127 may be.
pub const CAPS: [i64; 2] = [9125, 10_212_485];

/// Whether Gamma meets the key test. The verdict is as secret as Gamma.
pub fn meets(gamma: &[i64; 128]) -> bool {
    (CAPS[0].wrapping_sub(gamma[0]) | CAPS[1].wrapping_sub(spread(gamma))) >> 63 == 0
}

/// The first 128 coefficients of the sum of the v_l(X) v_l(1 / X), for polynomials with small coefficients.
pub fn correlation(v: &[[i32; 256]]) -> [i64; 128] {
    let mut out = [0i64; 128];
    for l in 0..v.len() {
        for i in 0..128 {
            out[i] = out[i].wrapping_add(lagged(&v[l], i) as i64);
        }
    }
    out
}

/// Coefficient i of v(X) v(1 / X).
fn lagged(v: &[i32; 256], i: usize) -> i32 {
    let mut sum = 0i32;
    for b in 0..256 - i {
        sum = sum.wrapping_add(v[b + i].wrapping_mul(v[b]));
    }
    for b in 256 - i..256 {
        sum = sum.wrapping_sub(v[b + i - 256].wrapping_mul(v[b]));
    }
    sum
}

/// The sum of the squares of the coefficients 1 to 127.
pub fn spread(v: &[i64; 128]) -> i64 {
    let mut sum = 0i64;
    for i in 1..128 {
        sum = sum.wrapping_add(v[i].wrapping_mul(v[i]));
    }
    sum
}
