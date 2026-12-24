//! Import: the owner of an ML-DSA-65 key deals shares of it, and all parties rely on the owner.
use crate::Abort;
use crate::key::GROUP_BYTES;
use crate::key::Group;
use crate::key::STACK;
use crate::key::Share;
use crate::key::lists;
use crate::key::named;
use crate::key::recorded;
use crate::key::vector_bytes;
use crate::profile::KEY;
use crate::profile::Profile;
use mldsa::Poly;
use mldsa::Set::MlDsa65;
use mldsa::encode::SecretParts;
use mldsa::keccak::Stream;
use mldsa::ring;
use seed_engine::fp;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use seed_engine::keys::Origin;
use seed_engine::keys::Terms;
use zeroize::Zeroize;
use zeroize::Zeroizing;

mod copy;
pub use copy::keep;
pub use copy::test_copy;

/// The name of an imported key: the digest of its owner, of the names of the set-up and of the split, and of the group
/// with zeros for kid.
fn kid(owner: &Digest, setup: &Digest, name: &[u8], group: &Group) -> Digest {
    let mut b = group.encode();
    b[72..136].fill(0);
    hash::digest("yedoma/import", &[owner, setup, name, &b])
}

/// Whether a list holds a digest.
fn listed(list: &[Digest], x: &Digest) -> bool {
    let mut out = false;
    for i in 0..list.len() {
        out |= list[i] == *x;
    }
    out
}

/// Fills a vector by BelowP or BelowQ.
fn draw(s: &mut Stream, to: &mut [u32], short: bool) {
    if short {
        fp::residues(s, to);
    } else {
        hash::residues(s, to);
    }
}

/// One step of Horner's rule at the point x.
fn horner(sums: &mut [u32], x: u32, next: &[u32], short: bool) {
    for i in 0..KEY {
        sums[i] = if short {
            fp::add(fp::mul(sums[i], x), next[i])
        } else {
            ring::add(ring::mul(sums[i], x), next[i])
        };
    }
}

/// Adds s_2 to A s_1, opens t, and tells whether its low part differs from the stored t_0.
fn complete(parts: &SecretParts, t: &mut [Poly; 6]) -> bool {
    let mut differs = false;
    for i in 0..6 {
        ring::add_assign(&mut t[i], &parts.s2[i]);
        ct::open_slice(&t[i]);
        ct::open_slice(&parts.t0[i]);
        differs |= ring::lifted(&mldsa::round::power2rounds(&t[i]).1) != parts.t0[i];
    }
    differs
}

/// The group with zeros for kid. Malformed on a coefficient outside [-4, 4], and on a t_0 or tr that does not fit.
fn checked(profile: &Profile, holders: &Digest, parts: &SecretParts) -> Result<Group, Abort> {
    let long = ring::larger(ring::vector_norm(&parts.s1, 5), ring::vector_norm(&parts.s2, 6));
    if ct::open(4u32.wrapping_sub(long) >> 31 != 0) {
        return Err(Abort::Malformed);
    }
    let (rho, mut t) = (ct::open(parts.rho), [[0; 256]; 6]);
    mldsa::sample::expand_a(MlDsa65, &rho).times(&parts.s1[..5], &mut t);
    let differs = complete(parts, &mut t);
    let group = Group::new(profile, holders, &[0; 64], &rho, &t).ok_or(Abort::Malformed)?;
    if differs || group.tr != ct::open(parts.tr) { Err(Abort::Malformed) } else { Ok(group) }
}

/// The coefficients of s_1 and s_2 modulo q and modulo p.
fn coefficients(parts: &SecretParts) -> (Vec<u32>, Vec<u32>) {
    let (mut values, mut short) = (Vec::with_capacity(KEY), Vec::with_capacity(KEY));
    for i in 0..KEY {
        values.push(if i < 1280 { parts.s1[i / 256][i % 256] } else { parts.s2[i / 256 - 5][i % 256] });
        short.push(fp::sub(ring::add(values[i], 4), 4));
    }
    (values, short)
}

/// The points of all holders, vector by vector.
fn vectors(values: &[u32], short: &[u32], p: &Profile, s: &mut Stream) -> Vec<Vec<Vec<u32>>> {
    let mut out = Vec::with_capacity(1 + p.slots);
    out.push(share(values, p, 0, false, s));
    for slot in 0..p.slots {
        out.push(share(short, p, slot, true, s));
    }
    out
}

/// The string of holder j.
fn string(group: &Group, name: &[u8; 64], points: &[Vec<Vec<u32>>], j: usize) -> Zeroizing<Vec<u8>> {
    let mut b = Zeroizing::new(Vec::with_capacity(GROUP_BYTES + 129 + vector_bytes(&group.profile)));
    b.extend_from_slice(&group.encode());
    b.push(j as u8);
    b.extend_from_slice(name);
    for i in 0..points.len() {
        seed_engine::wire::put_values(&mut b, &points[i][j], if i == 0 { 23 } else { 10 });
    }
    hash::end("yedoma/string", &mut b);
    b
}

/// The points of all holders on polynomials of degree f in X + slot, with these values at the slot, by Horner's rule.
/// The stream gives the vector of the highest coefficients first.
fn share(values: &[u32], p: &Profile, slot: usize, short: bool, s: &mut Stream) -> Vec<Vec<u32>> {
    let (mut out, mut next) = (vec![vec![0u32; KEY]; p.n], vec![0u32; KEY]);
    for d in 0..p.f + 1 {
        if d == p.f {
            next.copy_from_slice(values);
        } else {
            draw(s, &mut next, short);
        }
        for j in 0..p.n {
            horner(&mut out[j], (j + 1 + slot) as u32, &next, short);
        }
    }
    next.zeroize();
    out
}

/// The owner's split of its key in the form that keep gave, from 64 fresh bytes: one string for each holder, for private
/// and authenticated links. kems are the holders' ML-KEM keys from the owner's record, owner is the public key that
/// authenticates the links, and terms and setup are those of the set-up that all holders have reported. Order unless
/// the terms fit the profile and these holders. Malformed if the key has another end or length, a coefficient outside
/// [-4, 4], or a t_0 or tr that does not fit.
pub fn split(
    profile: &Profile,
    terms: &Terms,
    (kems, owner, setup): (&[Vec<u8>], &[u8], &Digest),
    kept: &[u8],
    fresh: &[u8; 64],
) -> Result<Vec<Zeroizing<Vec<u8>>>, Abort> {
    ct::wiped!(4 * STACK, {
        if !profile.valid() {
            return Err(Abort::Order);
        }
        if !profile.fits(terms) || !lists(terms, kems) {
            return Err(Abort::Order);
        }
        let Some(len) = hash::whole("yedoma/kept", kept) else { return Err(Abort::Malformed) };
        let sk = &kept[..len];
        if sk.len() != MlDsa65.sk_len() {
            return Err(Abort::Malformed);
        }
        let parts = mldsa::encode::sk_decode(MlDsa65, sk);
        let mut group = checked(profile, &terms.holders, &parts)?;
        let owner = &named(owner);
        let (mut s, mut name) =
            (hash::oracle("yedoma/split", &[fresh, owner, setup, &group.encode(), sk]), [0u8; 64]);
        s.squeeze(&mut name);
        group.kid = kid(owner, setup, &ct::open(name), &group);
        let (mut values, mut short) = coefficients(&parts);
        let (mut points, mut out) =
            (vectors(&values, &short, profile, &mut s), Vec::with_capacity(profile.n));
        for j in 0..profile.n {
            out.push(string(&group, &name, &points, j));
        }
        values.zeroize();
        short.zeroize();
        points.zeroize();
        Ok(out)
    })
}

/// A holder takes the owner's string, and the share admits these keys for life. From its own knowledge the caller gives
/// the profile, the public key that authenticated the string, its keys with the public key of their dealer (none
/// for a run) and the holders' ML-KEM keys, and the public key. Order if the string names others, or if the keys do
/// not fit the profile, this origin or these holders, and Used if kid is among the names of stored keys.
pub fn take(
    profile: &Profile,
    (owner, stored): (&[u8], &[Digest]),
    (keys, dealer, kems): (&Keys, Option<&[u8]>, &[Vec<u8>]),
    pk: &[u8],
    dealt: &[u8],
) -> Result<Share, Abort> {
    ct::wiped!(STACK, {
        let Some(len) = hash::whole("yedoma/string", dealt) else { return Err(Abort::Malformed) };
        let dealt = &dealt[..len];
        if len < GROUP_BYTES + 65 {
            return Err(Abort::Malformed);
        }
        ct::open_slice(&dealt[..GROUP_BYTES + 65]);
        let (group, name) =
            (Group::decode(&dealt[..GROUP_BYTES])?, &dealt[GROUP_BYTES + 1..GROUP_BYTES + 65]);
        let same = (group.profile == *profile) & (group.holders == keys.terms.holders) & (group.pk == pk);
        let own = profile.fits(&keys.terms) & (dealt[GROUP_BYTES] as usize == keys.me);
        let own = own & recorded(keys, dealer, kems) & keys.family().is_empty();
        #[cfg(feature = "sealed")]
        let own = own & (profile.sealed() == keys.sealed());
        #[cfg(not(feature = "sealed"))]
        let own = own & !keys.sealed();
        let owner = &named(owner);
        if !same | !own | (group.kid != kid(owner, &keys.name, name, &group)) {
            return Err(Abort::Order);
        }
        if listed(stored, &group.kid) {
            return Err(Abort::Used);
        }
        let mut share = Share::of_vectors(group, keys.me, &dealt[GROUP_BYTES + 65..])?;
        share.bind(Origin::Dealt(*owner), &keys.digest()[..]);
        Ok(share)
    })
}

mod handed;
pub use handed::handed;
pub use handed::matched;

mod holds;
pub use holds::holds;
