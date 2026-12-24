//! Keys: what all know, and what a holder stores.
use crate::Abort;
use crate::profile::BOTH;
use crate::profile::GAMMA;
use crate::profile::PLACES;
use crate::profile::PROFILE_BYTES;
use crate::profile::Profile;
use mldsa::Matrix;
use mldsa::Poly;
use mldsa::Q;
use mldsa::Set::MlDsa65;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::keys::Keys;
use seed_engine::keys::Origin;
use seed_engine::keys::Report;
use seed_engine::large;
use seed_engine::wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Bytes of a group.
pub const GROUP_BYTES: usize = PROFILE_BYTES + 3 * 64 + 32 + 6 * 736;
/// Bytes of stack that a call on a share overwrites, as a best effort.
const STACK: usize = 1 << 16;
/// The key test: the most that Gamma_0 and the sum of the squares of Gamma_1 to Gamma_127 may be.
pub const CAPS: [u64; 2] = [138_100, 1_912_958_658];

/// The public part of a key. The key, t, A and tr belong together, so a caller reads them and cannot change them.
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

    /// The key and tr, for tests that change them.
    #[cfg(feature = "lab")]
    pub fn forge(&mut self) -> (&mut Vec<u8>, &mut [u8; 64]) {
        (&mut self.pk, &mut self.tr)
    }

    /// The profile, the holders, the set-up, kid, rho and t.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(GROUP_BYTES);
        out.extend_from_slice(&self.profile.encode());
        out.extend_from_slice(&self.holders);
        out.extend_from_slice(&self.setup);
        out.extend_from_slice(&self.kid);
        out.extend_from_slice(&self.pk[..32]);
        wire::put_values(&mut out, self.t.as_flattened(), 23);
        out
    }

    /// From its bytes, which must come from an authentic source.
    pub fn decode(b: &[u8]) -> Result<Group, Abort> {
        if b.len() != GROUP_BYTES {
            return Err(Abort::Malformed);
        }
        let Some(profile) = Profile::decode(&b[..PROFILE_BYTES]) else { return Err(Abort::Order) };
        let (mut names, mut rho, mut t, b) = ([[0; 64]; 3], [0; 32], [[0; 256]; 6], &b[PROFILE_BYTES..]);
        names.as_flattened_mut().copy_from_slice(&b[..192]);
        rho.copy_from_slice(&b[192..224]);
        t.as_flattened_mut().copy_from_slice(&wire::take_residues(&b[224..], 1536)?);
        Group::new(&profile, [&names[0], &names[1], &names[2]], &rho, &t).ok_or(Abort::Malformed)
    }
}

/// What a holder stores.
pub struct Share {
    /// The public part.
    pub(crate) group: Group,
    /// Its number.
    pub(crate) me: usize,
    /// The key that only this holder has, or zeros in a sealed share, whose own key comes from its keys.
    pub(crate) own: Box<Key>,
    /// For each lane, or at 0 alone with fixed signers, its points of the 1,280 coefficients of s_1 modulo q.
    pub(crate) lanes: Vec<Vec<u32>>,
    /// For each slot the m planes of its points of the 2,816 coefficients of s_1 and s_2, modulo 2^held.
    pub(crate) ring: Vec<Vec<u64>>,
    /// Its points of g_0 Gamma_0 to g_0 Gamma_127 modulo P.
    pub(crate) gamma: Vec<u64>,
    /// The digest of the group, the number, the own key, the vectors and the stored keys of its set-up.
    pub(crate) keys: Box<Digest>,
}

impl Drop for Share {
    fn drop(&mut self) {
        self.own.zeroize();
        self.lanes.zeroize();
        self.ring.zeroize();
        self.gamma.zeroize();
        self.keys.zeroize();
    }
}

/// Bytes of the secret vectors of a share.
fn vector_bytes(p: &Profile) -> usize {
    p.stored_lanes() * 3680 + p.slots * wire::bytes(p.small().m * BOTH, p.held()) + wire::bytes(GAMMA, 49)
}

/// Reads secret values, and notes in over a value out of range.
pub(crate) fn read(
    b: &[u8],
    at: &mut usize,
    count: usize,
    bits: usize,
    bound: u64,
    over: &mut u64,
) -> Vec<u64> {
    let (mut out, len) = (vec![0; count], wire::bytes(count, bits));
    wire::add_wide(&mut out, &b[*at..*at + len], bits, true);
    for i in 0..count {
        *over |= (bound - 1).wrapping_sub(out[i]) >> 63;
    }
    *at += len;
    out
}

/// The same for a vector of s_1 modulo q.
pub(crate) fn read_lane(b: &[u8], at: &mut usize, over: &mut u64) -> Vec<u32> {
    let (wide, mut lane) = (Zeroizing::new(read(b, at, PLACES[0], 23, Q as u64, over)), vec![0; PLACES[0]]);
    for i in 0..lane.len() {
        lane[i] = wide[i] as u32;
    }
    lane
}

fn bound(share: &Share, keys: &Keys) -> Digest {
    let mut vectors = Zeroizing::new(Vec::with_capacity(vector_bytes(&share.group.profile) + 8));
    share.put_vectors(&mut vectors);
    let (group, me) = (share.group.encode(), [keys.me as u8]);
    #[cfg(feature = "sealed")]
    if keys.sealed() {
        return hash::digest("frazil/keys", &[&group, &me, &share.own[..], &vectors, &keys.digest()[..]]);
    }
    hash::digest("frazil/keys", &[&group, &me, &share.own[..], &vectors, &keys.encode()])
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

    /// From the vectors that key generation has made on these keys. It draws the own key from fresh bytes. A sealed
    /// share stores zeros for it.
    pub(crate) fn new(
        group: Group,
        keys: &Keys,
        (lanes, ring, gamma): (Vec<Vec<u32>>, Vec<Vec<u64>>, Vec<u64>),
        fresh: &[u8; 32],
    ) -> Share {
        let (own, me, digest) = (Box::new([0; 32]), keys.me, Box::new([0; 64]));
        let mut out = Share { group, me, own, lanes, ring, gamma, keys: digest };
        #[cfg(feature = "sealed")]
        if out.group.profile.sealed() {
            *out.keys = bound(&out, keys);
            return out;
        }
        let mut vectors = Zeroizing::new(Vec::with_capacity(vector_bytes(&out.group.profile)));
        out.put_vectors(&mut vectors);
        let parts: [&[u8]; 4] = [fresh, &out.group.kid, &[me as u8], &vectors];
        hash::oracle("frazil/own", &parts).squeeze(&mut out.own[..]);
        *out.keys = bound(&out, keys);
        out
    }

    /// Bytes of the stored form.
    pub fn stored_bytes(&self) -> usize {
        GROUP_BYTES + 97 + vector_bytes(&self.group.profile)
    }

    fn put_vectors(&self, out: &mut Vec<u8>) {
        for s in 0..self.lanes.len() {
            wire::put_values(out, &self.lanes[s], 23);
        }
        for s in 0..self.ring.len() {
            wire::put_wide(out, &self.ring[s], self.group.profile.held());
        }
        wire::put_wide(out, &self.gamma, 49);
    }

    /// The stored form: the group, the holder's number, its own key, the digest of share and keys, and its vectors.
    pub fn encode(&self) -> Zeroizing<Vec<u8>> {
        ct::wiped!(STACK, {
            let mut out = Zeroizing::new(Vec::with_capacity(self.stored_bytes() + 8));
            out.extend_from_slice(&self.group.encode());
            out.push(self.me as u8);
            out.extend_from_slice(&self.own[..]);
            out.extend_from_slice(&self.keys[..]);
            self.put_vectors(&mut out);
            out
        })
    }

    /// From the stored form. It tests lengths and ranges only, so the store must be authenticated.
    pub fn decode(b: &[u8]) -> Result<Share, Abort> {
        ct::wiped!(STACK, { Share::read(b) })
    }

    fn read(b: &[u8]) -> Result<Share, Abort> {
        if b.len() < GROUP_BYTES + 97 {
            return Err(Abort::Malformed);
        }
        let (group, me) = (Group::decode(&b[..GROUP_BYTES])?, b[GROUP_BYTES] as usize);
        let (p, mut at, mut over) = (group.profile, GROUP_BYTES + 97, 0);
        if me >= p.n || b.len() != at + vector_bytes(&p) {
            return Err(Abort::Malformed);
        }
        let (own, keys, lanes, ring) = (Box::new([0; 32]), Box::new([0; 64]), Vec::new(), Vec::new());
        let mut out = Share { group, me, own, lanes, ring, gamma: Vec::new(), keys };
        out.own.copy_from_slice(&b[GROUP_BYTES + 1..GROUP_BYTES + 33]);
        out.keys.copy_from_slice(&b[GROUP_BYTES + 33..GROUP_BYTES + 97]);
        for _ in 0..p.stored_lanes() {
            out.lanes.push(read_lane(b, &mut at, &mut over));
        }
        for _ in 0..p.slots {
            out.ring.push(read(b, &mut at, p.small().m * BOTH, p.held(), 1 << p.held(), &mut over));
        }
        out.gamma = read(b, &mut at, GAMMA, 49, large::P, &mut over);
        if ct::open(over != 0) { Err(Abort::Malformed) } else { Ok(out) }
    }

    /// Whether these are the keys on which the share was made, and the share is unchanged.
    pub fn fits(&self, keys: &Keys) -> bool {
        ct::wiped!(STACK, {
            let (group, terms) = (&self.group, &keys.terms);
            #[cfg(feature = "sealed")]
            if group.profile.sealed() != keys.sealed() {
                return false;
            }
            #[cfg(not(feature = "sealed"))]
            if keys.sealed() {
                return false;
            }
            #[cfg(feature = "sealed")]
            if keys.sealed() && !hash::same(&self.own[..], &[0; 32]) {
                return false;
            }
            let names =
                group.profile.fits_keys(keys) && terms.holders == group.holders && keys.name == group.setup;
            names && keys.me == self.me && hash::same(&self.keys[..], &bound(self, keys))
        })
    }

    /// The digest of the group, the number and the vectors.
    #[cfg(feature = "sealed")]
    pub(crate) fn digest(&self) -> Zeroizing<Digest> {
        let mut vectors = Zeroizing::new(Vec::with_capacity(vector_bytes(&self.group.profile) + 8));
        self.put_vectors(&mut vectors);
        Zeroizing::new(hash::digest("frazil/share", &[&self.group.encode(), &[self.me as u8], &vectors]))
    }

    /// What the holder reports of its key. None unless these keys fit.
    pub fn report(&self, keys: &Keys) -> Option<Report> {
        let g = &self.group;
        if self.fits(keys) {
            Some(Report::of(keys, &g.kid, &g.tr, &g.profile.encode(), Origin::Run))
        } else {
            None
        }
    }

    /// The points of s_1 in each lane (at 0 with fixed signers), of the key in each slot and of g_0 Gamma.
    #[cfg(any(feature = "lab", feature = "parts"))]
    pub fn points(&self) -> (&[Vec<u32>], &[Vec<u64>], &[u64]) {
        (&self.lanes, &self.ring, &self.gamma)
    }
}

/// The keys of all pads outside batches, one for each other holder.
pub(crate) fn layer(keys: &Keys, kid: &Digest) -> Zeroizing<Vec<Key>> {
    let mut out = Zeroizing::new(vec![[0; 32]; keys.terms.n]);
    for l in 0..out.len() {
        if l != keys.me {
            keys.pair(l, "frazil/layer", &[kid], &mut out[l]);
        }
    }
    out
}
