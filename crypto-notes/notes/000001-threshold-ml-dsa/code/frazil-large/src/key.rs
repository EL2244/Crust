//! Keys: what all know, and what a holder stores.
use crate::Abort;
use crate::profile::BOTH;
use crate::profile::GAMMA;
use crate::profile::PLACES;
use crate::profile::PROFILE_BYTES;
use crate::profile::Profile;
use large_engine::base::Planes;
use large_engine::base::Q;
use large_engine::base::Ring;
use large_engine::base::Small;
use large_engine::base::Wide;
use large_engine::hash;
use large_engine::hash::Digest;
use large_engine::hash::Key;
use large_engine::keys::Keys;
use mldsa::Matrix;
use mldsa::Poly;
use mldsa::Set::MlDsa65;
use seed_engine::wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Bytes of a group.
pub const GROUP_BYTES: usize = PROFILE_BYTES + 2 * 64 + 32 + 6 * 736;
/// The most bytes of the vectors of a share.
pub const VECTOR_BYTES: usize = 8 * BOTH * 17 / 8 + 64 * GAMMA + 3680;
/// Bytes of stack that a call on a share overwrites, as a best effort.
const STACK: usize = 1 << 16;
/// The key test: the most that Gamma_0 and the sum of the squares of Gamma_1 to Gamma_127 may be.
pub const CAPS: [u64; 2] = [138_100, 1_912_958_658];

/// The public part of a key.
#[derive(Clone)]
pub struct Group {
    pub(crate) profile: Profile,
    pub(crate) setup: Digest,
    pub(crate) kid: Digest,
    pub(crate) pk: Vec<u8>,
    pub(crate) t: [Poly; 6],
    pub(crate) a: Box<Matrix>,
    pub(crate) tr: [u8; 64],
}

impl Group {
    /// From the names of the set-up and of the key, rho and t. None if ExpandA runs out of bytes.
    pub(crate) fn new(p: &Profile, names: [&Digest; 2], rho: &[u8; 32], t: &[Poly; 6]) -> Option<Group> {
        let (a, whole) = mldsa::sample::try_expand_a(MlDsa65, rho);
        let (mut low, mut pk) = (*t, vec![0u8; MlDsa65.pk_len()]);
        mldsa::sign::split_public(MlDsa65, rho, &mut low, &mut pk);
        let (tr, a) = (mldsa::hash::tr(&pk), Box::new(a));
        if whole {
            Some(Group { profile: *p, setup: *names[0], kid: *names[1], pk, t: *t, a, tr })
        } else {
            None
        }
    }

    /// The profile.
    pub fn profile(&self) -> &Profile {
        &self.profile
    }

    /// The name of the key.
    pub fn kid(&self) -> &Digest {
        &self.kid
    }

    /// tr.
    pub fn tr(&self) -> &Digest {
        &self.tr
    }

    public_under!(
        "parts",
        /// The name of the set-up, and A.
        fn parts(&self) -> (&Digest, &Matrix) {
            (&self.setup, &self.a)
        }
    );

    /// The encoded ML-DSA-65 public key.
    pub fn pk(&self) -> &[u8] {
        &self.pk
    }

    /// The profile, the name of the set-up, kid, rho and t.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(GROUP_BYTES);
        out.extend_from_slice(&self.profile.encode());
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
        let (mut names, mut rho, mut t, b) = ([[0; 64]; 2], [0; 32], [[0; 256]; 6], &b[PROFILE_BYTES..]);
        names.as_flattened_mut().copy_from_slice(&b[..128]);
        rho.copy_from_slice(&b[128..160]);
        t.as_flattened_mut().copy_from_slice(&wire::take_residues(&b[160..], 1536)?);
        Group::new(&profile, [&names[0], &names[1]], &rho, &t).ok_or(Abort::Malformed)
    }
}

/// Whether the keys were made among the holders of these ML-KEM keys, in this order.
pub(crate) fn listed(keys: &Keys, kems: &[Vec<u8>]) -> bool {
    if kems.len() != keys.terms().n {
        return false;
    }
    match large_engine::setup::holders(kems) {
        Some(holders) => *keys.holders() == holders,
        None => false,
    }
}

/// The digest of the stored keys. Each call of key generation tests it, and masks and the own key read it.
pub(crate) fn keys_digest(keys: &Keys) -> Zeroizing<Vec<u8>> {
    ct::wiped!(1 << 13, { Zeroizing::new(hash::digest("frazil-large/stored", &[&keys.encode()]).to_vec()) })
}

/// A holder's points of a key.
pub struct Vectors {
    /// Plain wires with equal slots of s_1 and s_2, modulo 2^17. With absent holders, single wires with lanes.
    pub ring: Planes<Small>,
    /// Plain single wires of Gamma_0 to Gamma_127.
    pub gamma: Planes<Wide>,
    /// The bundles of each turn of s_1, turn after turn. With absent holders, single wires of s_1.
    pub turns: Planes<Q>,
}

/// The stored wires modulo 2^17.
fn stored(p: &Profile) -> usize {
    if p.absent { BOTH / 4 } else { BOTH }
}

impl Vectors {
    pub(crate) fn put(&self, out: &mut Vec<u8>) {
        self.ring.encode(out, 17);
        self.gamma.encode(out, 64);
        self.turns.encode(out, 23);
    }

    /// From exactly these bytes. Time shows only whether a residue is out of range.
    pub(crate) fn take(p: &Profile, b: &[u8]) -> Result<Vectors, Abort> {
        let wires = stored(p);
        let (first, second) = (Ring::bytes(8, wires, 17), Ring::bytes(8, GAMMA, 64));
        if b.len() != first + second + 3680 {
            return Err(Abort::Malformed);
        }
        let ring = Planes::decode(&b[..first], 8, wires, 17)?;
        let gamma = Planes::decode(&b[first..first + second], 8, GAMMA, 64)?;
        let (mut turns, mut over) = (Planes::<Q>::new(1, PLACES[0]), 0);
        let mut wide = Zeroizing::new(vec![0; PLACES[0]]);
        wire::add_wide(&mut wide, &b[first + second..], 23, true);
        for i in 0..PLACES[0] {
            turns.data[i] = wide[i] as u32;
            over |= (mldsa::Q as u64 - 1).wrapping_sub(wide[i]) >> 63;
        }
        if ct::open(over != 0) { Err(Abort::Malformed) } else { Ok(Vectors { ring, gamma, turns }) }
    }
}

/// What a holder stores.
pub struct Share {
    pub(crate) group: Group,
    pub(crate) me: usize,
    /// The key that only this holder has.
    pub(crate) own: Box<Key>,
    pub(crate) vectors: Vectors,
    /// The digest of the group, the number, the own key, the vectors and the stored keys.
    keys: Box<Digest>,
}

impl Drop for Share {
    fn drop(&mut self) {
        self.own.zeroize();
        self.keys.zeroize();
    }
}

impl Share {
    /// The digest of all that it holds and of the stored keys.
    fn bound(&self, keys: &Keys) -> Zeroizing<Digest> {
        let mut bytes = Zeroizing::new(Vec::with_capacity(VECTOR_BYTES + 16));
        self.vectors.put(&mut bytes);
        let parts: [&[u8]; 5] =
            [&self.group.encode(), &[self.me as u8], &self.own[..], &bytes, &keys.encode()];
        Zeroizing::new(hash::digest("frazil-large/keys", &parts))
    }

    /// From the points that were made on these keys. The own key reads fresh bytes, the points and the stored keys.
    pub(crate) fn new(group: Group, keys: &Keys, vectors: Vectors, fresh: &[u8; 32]) -> Share {
        let (own, me) = (Box::new([0; 32]), keys.me());
        let mut out = Share { group, me, own, vectors, keys: Box::new([0; 64]) };
        let mut bytes = Zeroizing::new(Vec::with_capacity(VECTOR_BYTES + 16));
        out.vectors.put(&mut bytes);
        let kept = keys_digest(keys);
        let parts: [&[u8]; 5] = [fresh, &out.group.kid, &[me as u8], &bytes, &kept];
        hash::oracle("frazil-large/own", &parts).squeeze(&mut out.own[..]);
        *out.keys = *out.bound(keys);
        out
    }

    /// The public part.
    pub fn group(&self) -> &Group {
        &self.group
    }

    /// Bytes of the stored form.
    pub fn stored_bytes(&self) -> usize {
        GROUP_BYTES + 97 + VECTOR_BYTES - 17 * (BOTH - self.vectors.ring.count)
    }

    /// The stored form: the group, the holder's number, its own key, the digest of its keys and its vectors.
    pub fn encode(&self) -> Zeroizing<Vec<u8>> {
        ct::wiped!(STACK, {
            let mut out = Zeroizing::new(Vec::with_capacity(self.stored_bytes() + 16));
            out.extend_from_slice(&self.group.encode());
            out.push(self.me as u8);
            out.extend_from_slice(&self.own[..]);
            out.extend_from_slice(&self.keys[..]);
            self.vectors.put(&mut out);
            out
        })
    }

    /// From the stored form. It tests lengths and ranges only, so the store must be authenticated.
    pub fn decode(b: &[u8]) -> Result<Share, Abort> {
        ct::wiped!(4 * STACK, {
            if b.len() < GROUP_BYTES + 97 {
                return Err(Abort::Malformed);
            }
            let (group, me) = (Group::decode(&b[..GROUP_BYTES])?, b[GROUP_BYTES] as usize);
            if me >= group.profile.terms.n {
                return Err(Abort::Malformed);
            }
            let vectors = Vectors::take(&group.profile, &b[GROUP_BYTES + 97..])?;
            let mut out = Share { group, me, own: Box::new([0; 32]), vectors, keys: Box::new([0; 64]) };
            out.own.copy_from_slice(&b[GROUP_BYTES + 1..GROUP_BYTES + 33]);
            out.keys.copy_from_slice(&b[GROUP_BYTES + 33..GROUP_BYTES + 97]);
            Ok(out)
        })
    }

    /// Whether these are the keys on which the share was made, and the share is whole.
    pub fn fits(&self, keys: &Keys) -> bool {
        ct::wiped!(STACK, {
            let names = self.group.profile.fits(keys) && keys.name() == self.group.setup;
            names && keys.me() == self.me && hash::same(&self.keys[..], &self.bound(keys)[..])
        })
    }

    public_under!(
        "parts",
        /// The own number, the own key and the points.
        fn parts(&self) -> (usize, &Key, &Vectors) {
            (self.me, &self.own, &self.vectors)
        }
    );

    /// The points, as a cheater reads its own.
    #[cfg(feature = "lab")]
    pub fn points(&self) -> &Vectors {
        &self.vectors
    }
}

#[cfg(all(test, target_os = "linux"))]
#[allow(dead_code)]
#[path = "../../large-engine/tests/common/stack.rs"]
mod stack;

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::stack;

    /// Later steps of a call copy no word of the keys from these frames.
    #[test]
    fn the_digest_of_the_keys_wipes_its_frames() {
        stack::deep(|| {
            let terms = large_engine::points::Terms::new(7, 2, 2).encode();
            let all = [&terms[..], &[0], &[1; 128], &[0; 32], &[2; 192]].concat();
            let end = super::hash::digest("large-engine/keys", &[&all]);
            let keys = [super::Keys::decode(&[&all[..], &end].concat()).unwrap()];
            let mut digest = None;
            assert!(stack::left(&mut || digest = Some(super::keys_digest(&keys[0]))) <= stack::FEW);
        });
    }
}
