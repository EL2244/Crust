//! Import: the owner of an ML-DSA-65 key deals shares of it, and all parties rely on the owner.
use crate::Abort;
use crate::key;
use crate::key::GROUP_BYTES;
use crate::key::Group;
use crate::key::SLOTS;
use crate::key::STACK;
use crate::key::Share;
use crate::profile::Profile;
use mldsa::Poly;
use mldsa::Set::MlDsa65;
use mldsa::encode::SecretParts;
use mldsa::keccak::Stream;
use mldsa::ring;
use seed_engine::fq::F;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::keys::Origin;
use seed_engine::keys::Terms;
use zeroize::Zeroize;
use zeroize::Zeroizing;

mod copy;
pub use copy::keep;
pub use copy::keep_link;
pub use copy::read_link;
pub use copy::test_copy;

/// The name of an imported key: the digest of its owner, the names of the set-up and of the split, and the group with
/// zeros for kid.
fn kid(owner: &Digest, setup: &Digest, name: &[u8], group: &Group) -> Digest {
    let mut b = group.encode();
    b[68..132].fill(0);
    hash::digest("nunatak-cores/import", &[owner, setup, name, &b])
}

/// The points of n holders on polynomials of degree f with these values at 0, by Horner's rule. The stream gives the
/// vector of coefficients of x^f first.
fn share_residues(values: &[u32], f: usize, n: usize, s: &mut Stream) -> Vec<Vec<u32>> {
    let (mut out, mut next) = (vec![vec![0u32; values.len()]; n], vec![0u32; values.len()]);
    for d in 0..f + 1 {
        if d < f {
            hash::residues(s, &mut next);
        } else {
            next.copy_from_slice(values);
        }
        for j in 0..n {
            horner(&mut out[j], j as u32 + 1, &next);
        }
    }
    next.zeroize();
    out
}

/// One step of Horner's rule at the point x.
fn horner(row: &mut [u32], x: u32, next: &[u32]) {
    for i in 0..row.len() {
        row[i] = ring::add(ring::mul(row[i], x), next[i]);
    }
}

/// The same over K, on the elements from from to to.
fn horner_k(row: &mut [K], x: &K, next: &[K], from: usize, to: usize) {
    for i in from..to {
        row[i] = row[i].times(x).plus(&next[i]);
    }
}

/// One step for holder j, on the tag keys of all holders.
fn horner_slots(row: &mut [K], p: &Profile, words: &[usize], j: usize, next: &[K]) {
    for slot in 0..p.slots {
        let x = K::embed(p.small(), (j as u8 + 1) ^ p.slot(slot));
        for v in 0..p.n {
            let at = v * words[p.slots];
            horner_k(row, &x, next, at + words[slot], at + words[slot + 1]);
        }
    }
}

fn draw_f(s: &mut Stream, out: &mut [F]) {
    for i in 0..out.len() {
        out[i] = F::draw(s);
    }
}

fn draw_k(s: &mut Stream, out: &mut [K]) {
    for i in 0..out.len() {
        out[i] = K::draw(s);
    }
}

/// The same over K, at the points of the holders in E, in powers of x less the slot of the element.
fn share_k(values: &[K], p: &Profile, s: &mut Stream) -> Vec<Vec<K>> {
    let (f, n, words) = (p.f, p.n, p.words());
    let (mut out, mut next) = (vec![vec![K::ZERO; values.len()]; n], vec![K::ZERO; values.len()]);
    for d in 0..f + 1 {
        if d < f {
            draw_k(s, &mut next);
        } else {
            next.copy_from_slice(values);
        }
        for j in 0..n {
            horner_slots(&mut out[j], p, &words, j, &next);
        }
    }
    next.zeroize();
    out
}

fn elements(values: &[u32], at: usize, count: usize) -> Vec<F> {
    let mut out = vec![F::ZERO; count];
    for i in 0..count {
        out[i].0.copy_from_slice(&values[at + 11 * i..at + 11 * (i + 1)]);
    }
    out
}

fn polys(values: &[u32], at: usize, count: usize) -> Vec<Poly> {
    let mut out = vec![[0; 256]; count];
    for i in 0..count {
        out[i].copy_from_slice(&values[at + 256 * i..at + 256 * (i + 1)]);
    }
    out
}

/// The encoded secret key in its stored form. Malformed on another end or length. The test of the end comes first, so
/// that no verdict on a changed copy depends on the key.
fn secret_key(kept: &[u8]) -> Result<&[u8], Abort> {
    let Some(len) = hash::whole("nunatak-cores/owner-key", kept) else { return Err(Abort::Malformed) };
    if len != MlDsa65.sk_len() {
        return Err(Abort::Malformed);
    }
    Ok(&kept[..len])
}

/// The group of a secret key, with zeros for kid. Malformed if a coefficient lies outside [-4, 4], or if t_0 or tr does
/// not fit.
fn group_of(profile: &Profile, holders: &Digest, parts: &SecretParts) -> Result<Group, Abort> {
    let long = ring::larger(ring::vector_norm(&parts.s1, 5), ring::vector_norm(&parts.s2, 6));
    if ct::open(4u32.wrapping_sub(long) >> 31 != 0) {
        return Err(Abort::Malformed);
    }
    let (rho, mut t, mut differs) = (ct::open(parts.rho), [[0; 256]; 6], false);
    mldsa::sample::expand_a(MlDsa65, &rho).times(&parts.s1, &mut t);
    for i in 0..6 {
        ring::add_assign(&mut t[i], &parts.s2[i]);
        ct::open_slice(&t[i]);
        ct::open_slice(&parts.t0[i]);
        differs |= ring::lifted(&mldsa::round::power2rounds(&t[i]).1) != parts.t0[i];
    }
    let group = Group::new(profile, holders, &[0; 64], &rho, &t).ok_or(Abort::Malformed)?;
    if differs || group.tr != ct::open(parts.tr) { Err(Abort::Malformed) } else { Ok(group) }
}

/// The residues of the transforms of s_1 and s_2, of all K_v and of all sigma_v.
fn values(parts: &SecretParts, tags: &[F]) -> Vec<u32> {
    let (mut s1, mut s2) = (Zeroizing::new([[0; 256]; 5]), Zeroizing::new([[0; 256]; 6]));
    s1.copy_from_slice(&parts.s1[..5]);
    s2.copy_from_slice(&parts.s2[..6]);
    ring::vector_ntt(&mut s1[..], 5);
    ring::vector_ntt(&mut s2[..], 6);
    let (mut scaled, mut out) = (key::scaled(&s1[..], &s2[..]), Vec::with_capacity(2816 + 22 * tags.len()));
    out.extend_from_slice(s1.as_flattened());
    out.extend_from_slice(s2.as_flattened());
    for i in 0..tags.len() {
        out.extend_from_slice(&tags[i].0);
    }
    for i in 0..tags.len() {
        out.extend_from_slice(&tags[i].times(&scaled[i % SLOTS]).0);
    }
    scaled.zeroize();
    out
}

/// The string of holder j, from its own tag keys and its points.
fn string(
    group: &Group,
    j: usize,
    name: &Digest,
    tag: &[F],
    bit_tag: &[K],
    points: &[u32],
    bit_points: &[K],
) -> Zeroizing<Vec<u8>> {
    let n = group.profile.n;
    let share = Share {
        group: group.clone(),
        me: j,
        s1: polys(points, 0, 5),
        s2: polys(points, 1280, 6),
        tag: tag.to_vec(),
        bit_tag: bit_tag.to_vec(),
        tags: elements(points, 2816, n * SLOTS),
        bit_tags: bit_points.to_vec(),
        sigmas: elements(points, 2816 * (1 + n), n * SLOTS),
        own: Box::new([0; 32]),
        origin: Origin::Run,
        setup: Box::new([0; 64]),
    };
    let mut b = Zeroizing::new(Vec::with_capacity(GROUP_BYTES + 129 + key::vector_bytes(&group.profile)));
    b.extend_from_slice(&group.encode());
    b.push(j as u8);
    b.extend_from_slice(name);
    share.put_vectors(&mut b);
    hash::end("nunatak-cores/string", &mut b);
    b
}

/// The owner's split of its secret key in the stored form that keep gave, from 64 fresh bytes: one string for each
/// holder, for private and authenticated links. kems are the holders' ML-KEM keys from the owner's record, owner is a
/// digest of the key that authenticates the links, and terms and setup are those of the set-up that all holders have
/// reported on them. Order unless the terms fit the profile and these holders. Malformed if the stored form has another
/// end, or the key has another length, a coefficient outside [-4, 4], or a t_0 or tr that does not fit.
pub fn split(
    profile: &Profile,
    terms: &Terms,
    (kems, owner, setup): (&[Vec<u8>], &Digest, &Digest),
    kept: &[u8],
    fresh: &[u8; 64],
) -> Result<Vec<Zeroizing<Vec<u8>>>, Abort> {
    ct::wiped!(4 * STACK, {
        if !profile.valid() {
            return Err(Abort::Order);
        }
        if !profile.fits(terms) || !key::lists(terms, kems) {
            return Err(Abort::Order);
        }
        let sk = secret_key(kept)?;
        let (parts, n, f) = (mldsa::encode::sk_decode(MlDsa65, sk), profile.n, profile.f);
        let mut group = group_of(profile, &terms.holders, &parts)?;
        let (mut s, mut name) =
            (hash::oracle("nunatak-cores/split", &[fresh, owner, setup, &group.encode(), sk]), [0u8; 64]);
        s.squeeze(&mut name);
        group.kid = kid(owner, setup, &ct::open(name), &group);
        let words = profile.words()[profile.slots];
        let (mut tags, mut bit_tags) = (vec![F::ZERO; n * SLOTS], vec![K::ZERO; n * words]);
        draw_f(&mut s, &mut tags);
        draw_k(&mut s, &mut bit_tags);
        let mut values = values(&parts, &tags);
        let (mut points, mut bit_points) =
            (share_residues(&values, f, n, &mut s), share_k(&bit_tags, profile, &mut s));
        let mut out = Vec::with_capacity(n);
        for j in 0..n {
            let (tag, bit_tag) = (&tags[j * SLOTS..(j + 1) * SLOTS], &bit_tags[j * words..(j + 1) * words]);
            out.push(string(&group, j, &name, tag, bit_tag, &points[j], &bit_points[j]));
        }
        values.zeroize();
        tags.zeroize();
        bit_tags.zeroize();
        points.zeroize();
        bit_points.zeroize();
        Ok(out)
    })
}

/// Whether a list holds a digest.
fn listed(list: &[Digest], x: &Digest) -> bool {
    let mut out = false;
    for i in 0..list.len() {
        out |= list[i] == *x;
    }
    out
}

/// A holder takes the owner's string, and the share takes these keys for life. The caller gives the profile and the
/// public key from its own knowledge, the digest of the authentic key at the other end of the link, the keys of the
/// set-up that it has reported, from its record the public key of their dealer (none for a run) and the holders' ML-KEM
/// keys, and 32 fresh bytes for its own key (a sealed profile drops them). Order if string or keys name others. After
/// all other tests, Used if kid is among the names of stored keys.
pub fn take(
    profile: &Profile,
    (owner, stored): (&Digest, &[Digest]),
    (keys, dealer, kems): (&Keys, Option<&[u8]>, &[Vec<u8>]),
    pk: &[u8],
    dealt: &[u8],
    fresh: &[u8; 32],
) -> Result<Share, Abort> {
    ct::wiped!(STACK, {
        let Some(len) = hash::whole("nunatak-cores/string", dealt) else { return Err(Abort::Malformed) };
        let dealt = &dealt[..len];
        if len < GROUP_BYTES + 65 {
            return Err(Abort::Malformed);
        }
        ct::open_slice(&dealt[..GROUP_BYTES + 65]);
        let (group, name) =
            (Group::decode(&dealt[..GROUP_BYTES])?, &dealt[GROUP_BYTES + 1..GROUP_BYTES + 65]);
        let (same, me) = (group.profile == *profile && group.pk == pk, keys.me);
        if !same || dealt[GROUP_BYTES] as usize != me || group.kid != kid(owner, &keys.name, name, &group) {
            return Err(Abort::Order);
        }
        let own = Zeroizing::new(key::own_key(fresh, &group.kid, me, &dealt[GROUP_BYTES + 65..]));
        let mut share = Share::of_vectors(group, me, &own, &dealt[GROUP_BYTES + 65..])?;
        if !share.matches(keys) || !key::recorded(keys, dealer, kems) {
            return Err(Abort::Order);
        }
        if listed(stored, &share.group.kid) {
            return Err(Abort::Used);
        }
        #[cfg(feature = "sealed")]
        if profile.sealed {
            share.derive_own(keys)?;
        }
        share.bind(Origin::Dealt(*owner), &keys.digest()[..]);
        Ok(share)
    })
}

mod handed;
pub use handed::handed;
pub use handed::matched;

mod holds;
pub use holds::holds;
