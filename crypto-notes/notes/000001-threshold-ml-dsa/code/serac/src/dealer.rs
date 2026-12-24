//! Keys from a dealer, on whom all holders rely.
use crate::Abort;
use crate::deposits::GAMMA;
use crate::key;
use crate::key::GROUP_BYTES;
use crate::key::Group;
use crate::key::STACK;
use crate::key::Share;
use crate::key::WORDS;
use crate::profile::NONCE;
use crate::profile::Profile;
use mldsa::Poly;
use mldsa::Q;
use mldsa::Set::MlDsa65;
use mldsa::SignedPoly;
use mldsa::keccak::Stream;
use mldsa::ring;
use nunatak_cores::key::SLOTS;
use nunatak_cores::key::lists;
use nunatak_cores::key::recorded;
use nunatak_cores::key::slot;
use seed_engine::fq::F;
use seed_engine::gr;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::keys::Origin;
use seed_engine::keys::Terms;
use seed_engine::prime;
use seed_engine::small::Small;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// One step of Horner's rule at the point x.
fn horner(row: &mut [u32], x: u32, next: &[u32]) {
    for i in 0..row.len() {
        row[i] = ring::add(ring::mul(row[i], x), next[i]);
    }
}

/// Points of polynomials of degree f modulo q with these values at 0. The stream gives the highest coefficients first.
fn share_q(values: &[u32], f: usize, n: usize, s: &mut Stream) -> Vec<Vec<u32>> {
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

/// One step on value i at all holders, modulo P.
fn horner_p(out: &mut [Vec<u64>], i: usize, next: u64) {
    for j in 0..out.len() {
        out[j][i] = prime::add(prime::mul(out[j][i], j as u64 + 1), next);
    }
}

/// As share_q, modulo P.
fn share_p(values: &[u64], f: usize, n: usize, s: &mut Stream) -> Vec<Vec<u64>> {
    let mut out = vec![vec![0u64; values.len()]; n];
    for d in 0..f + 1 {
        for i in 0..values.len() {
            let next = if d < f { prime::draw(s) } else { values[i] };
            horner_p(&mut out, i, next);
        }
    }
    out
}

/// One step on value i at all holders, over K.
fn horner_k(out: &mut [Vec<K>], e: Small, i: usize, next: &K) {
    for j in 0..out.len() {
        out[j][i] = out[j][i].times(&K::embed(e, j as u8 + 1)).plus(next);
    }
}

/// As share_q, over K, with the values at 0.
fn share_k(values: &[K], p: &Profile, s: &mut Stream) -> Vec<Vec<K>> {
    let (e, mut out) = (p.cores.small(), vec![vec![K::ZERO; values.len()]; p.cores.n]);
    for d in 0..p.cores.f + 1 {
        for i in 0..values.len() {
            let next = if d < p.cores.f { K::draw(s) } else { values[i] };
            horner_k(&mut out, e, i, &next);
        }
    }
    out
}

/// The low 17 bits of each three bytes.
fn coordinates(bytes: &[u8], next: &mut [u64]) {
    for i in 0..next.len() {
        next[i] = bytes[3 * i] as u64 | (bytes[3 * i + 1] as u64) << 8 | (bytes[3 * i + 2] as u64 & 1) << 16;
    }
}

/// One step at all holders, modulo 2^17 and in powers of X less the slot.
fn horner_ring(out: &mut [Vec<u64>], e: Small, slot: u8, next: &[u64]) {
    for j in 0..out.len() {
        let (mut sum, x) = (next.to_vec(), gr::sub(&gr::lift(j as u8 + 1), &gr::lift(slot)));
        gr::add_scaled(e, &mut sum, &out[j], &x, 17);
        seed_engine::lifts::cut(&mut sum, 17);
        out[j].zeroize();
        out[j] = sum;
    }
}

/// As share_q, modulo 2^17 and in powers of X less the slot, with m values of three bytes a coefficient.
fn share_ring(values: &[u64], p: &Profile, at: usize, s: &mut Stream) -> Vec<Vec<u64>> {
    let (e, count) = (p.cores.small(), values.len());
    let (mut out, mut next) = (vec![vec![0u64; e.m * count]; p.cores.n], vec![0u64; e.m * count]);
    let mut bytes = vec![0u8; 3 * next.len()];
    for d in 0..p.cores.f + 1 {
        if d < p.cores.f {
            s.squeeze(&mut bytes);
            coordinates(&bytes, &mut next);
        } else {
            next.fill(0);
            next[..count].copy_from_slice(values);
        }
        horner_ring(&mut out, e, p.cores.slot(at), &next);
    }
    next.zeroize();
    bytes.zeroize();
    out
}

fn elements(values: &[u32], at: usize, count: usize) -> Vec<F> {
    let mut out = vec![F::ZERO; count];
    for i in 0..count {
        out[i].0.copy_from_slice(&values[at + 11 * i..at + 11 * (i + 1)]);
    }
    out
}

/// The next value in [-4, 4]: 4 less the low four bits of the first byte in which they lie under 9.
fn small(s: &mut Stream) -> i32 {
    let mut b = [15u8];
    while !ct::open(b[0] & 15 < 9) {
        s.squeeze(&mut b);
    }
    4i32.wrapping_sub((b[0] & 15) as i32)
}

/// Fills polynomials with such values.
fn smalls(s: &mut Stream, out: &mut [SignedPoly]) {
    for l in 0..256 * out.len() {
        out[l / 256][l % 256] = small(s);
    }
}

/// The coefficients modulo q.
fn lift(from: &[SignedPoly], out: &mut [Poly]) {
    for i in 0..out.len() {
        out[i] = ring::lifted(&from[i]);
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

fn polys(values: &[u32], at: usize, count: usize) -> Vec<Poly> {
    let mut out = vec![[0; 256]; count];
    for i in 0..count {
        out[i].copy_from_slice(&values[at + 256 * i..at + 256 * (i + 1)]);
    }
    out
}

type Strings = Vec<Zeroizing<Vec<u8>>>;

/// The strings for all holders from 64 fresh bytes, for private and authenticated links. kems are the holders' ML-KEM
/// keys from the dealer's record, terms and setup are those of the set-up that all holders have reported, and dealer is
/// the digest that holders put into kid. Order unless the profile is a plain row and the terms fit it and these
/// holders, Malformed on bytes that are all zero, and Test if the key fails its test. The caller counts each call as a
/// run, and starts again on new bytes.
pub fn deal(
    profile: &Profile,
    terms: &Terms,
    kems: &[Vec<u8>],
    (setup, dealer): (&Digest, &Digest),
    fresh: &[u8; 64],
) -> Result<Strings, Abort> {
    ct::wiped!(2 * STACK, {
        if !profile.valid() {
            return Err(Abort::Order);
        }
        #[cfg(feature = "sealed")]
        if profile.sealed {
            return Err(Abort::Order);
        }
        if !profile.fits(terms) || !lists(terms, kems) {
            return Err(Abort::Order);
        }
        if hash::same(fresh, &[0; 64]) {
            return Err(Abort::Malformed);
        }
        dealt(profile, &terms.holders, setup, dealer, fresh)
    })
}

/// The group with the salt in the place of kid, from the next bytes of the stream. Test if ExpandA runs out of bytes.
fn group_of(
    p: &Profile,
    holders: &Digest,
    setup: &Digest,
    s1: &[Poly; 5],
    s2: &[Poly; 6],
    s: &mut Stream,
) -> Result<Group, Abort> {
    let mut rho = [0u8; 32];
    s.squeeze(&mut rho);
    let (a, whole) = mldsa::sample::try_expand_a(MlDsa65, &ct::open(rho));
    if !whole {
        return Err(Abort::Test);
    }
    let (mut t, mut salt) = ([[0; 256]; 6], [0u8; 64]);
    a.times(s1, &mut t);
    for i in 0..6 {
        ring::add_assign(&mut t[i], &s2[i]);
        ct::open_slice(&t[i]);
    }
    s.squeeze(&mut salt);
    Group::new(p, [holders, setup, &ct::open(salt)], &ct::open(rho), &t).ok_or(Abort::Test)
}

/// The residues of the transforms of s_1 and s_2, of all K_v and of all sigma_v.
fn values_q(s1: &[Poly; 5], s2: &[Poly; 6], tags: &[F]) -> Vec<u32> {
    let mut values = Vec::with_capacity(2816 + 22 * tags.len());
    values.extend_from_slice(s1.as_flattened());
    values.extend_from_slice(s2.as_flattened());
    for i in 0..tags.len() {
        values.extend_from_slice(&tags[i].0);
    }
    for i in 0..tags.len() {
        let x = slot(&[[0; 256]; 5], s2, i % SLOTS).scale(Q - 16);
        values.extend_from_slice(&tags[i].times(&x).0);
    }
    values
}

/// s_1 modulo 2^17, and Gamma modulo P.
fn values_wide(first: &[SignedPoly; 5], gamma: &[i64; GAMMA]) -> (Vec<u64>, Vec<u64>) {
    let (mut plain, mut high) = (vec![0u64; NONCE], vec![0u64; GAMMA]);
    for l in 0..NONCE {
        plain[l] = first[l / 256][l % 256] as u64 & gr::mask(17);
    }
    for i in 0..GAMMA {
        high[i] = prime::reduce((gamma[i].wrapping_add(prime::P as i64)) as u128);
    }
    (plain, high)
}

/// Takes the points of holder j in each slot.
fn ring_of(rings: &mut [Vec<Vec<u64>>], j: usize) -> Vec<Vec<u64>> {
    let mut out = Vec::new();
    for at in 0..rings.len() {
        out.push(core::mem::take(&mut rings[at][j]));
    }
    out
}

/// The string of holder j, from its own tag keys and its points.
fn string(
    group: &Group,
    j: usize,
    tag: (Vec<F>, Vec<K>),
    points: &[u32],
    bit_points: Vec<K>,
    gamma: Vec<u64>,
    ring: Vec<Vec<u64>>,
) -> Zeroizing<Vec<u8>> {
    let keyed = key::tagged(&group.profile);
    let share = Share {
        group: group.clone(),
        me: j,
        own: Box::new([0; 32]),
        s1: polys(points, 0, 5),
        s2: polys(points, NONCE, 6),
        ring,
        gamma,
        tag,
        tags: (elements(points, 2816, keyed * SLOTS), bit_points),
        sigmas: elements(points, 2816 * (1 + keyed), keyed * SLOTS),
        origin: Origin::Run,
        keys: Box::new([0; 64]),
    };
    let mut b = Zeroizing::new(Vec::with_capacity(share.stored_bytes()));
    b.extend_from_slice(&group.encode());
    b.push(j as u8);
    share.put_vectors(&mut b);
    hash::end("serac/string", &mut b);
    b
}

/// Draws the tag keys and all polynomials, and gives the strings. s1 and s2 are transforms.
fn strings(
    group: &Group,
    first: &[SignedPoly; 5],
    gamma: &[i64; GAMMA],
    s1: &[Poly; 5],
    s2: &[Poly; 6],
    s: &mut Stream,
) -> Strings {
    let p = &group.profile;
    let (n, f, keyed) = (p.cores.n, p.cores.f, key::tagged(p));
    let (mut tags, mut bit_tags) = (vec![F::ZERO; keyed * SLOTS], vec![K::ZERO; keyed * WORDS]);
    draw_f(s, &mut tags);
    draw_k(s, &mut bit_tags);
    let (mut values, (mut plain, mut high)) = (values_q(s1, s2, &tags), values_wide(first, gamma));
    let (mut points, mut bit_points) = (share_q(&values, f, n, s), share_k(&bit_tags, p, s));
    let (mut high_points, mut rings, mut out) = (share_p(&high, f, n, s), Vec::new(), Vec::new());
    for at in 0..p.cores.slots {
        rings.push(share_ring(&plain, p, at, s));
    }
    let each = (keyed > 0) as usize;
    for j in 0..n {
        let tag = (
            tags[each * j * SLOTS..each * (j + 1) * SLOTS].to_vec(),
            bit_tags[each * j * WORDS..each * (j + 1) * WORDS].to_vec(),
        );
        let (bits, high) = (core::mem::take(&mut bit_points[j]), core::mem::take(&mut high_points[j]));
        out.push(string(group, j, tag, &points[j], bits, high, ring_of(&mut rings, j)));
    }
    values.zeroize();
    tags.zeroize();
    bit_tags.zeroize();
    plain.zeroize();
    high.zeroize();
    points.zeroize();
    out
}

fn dealt(
    p: &Profile,
    holders: &Digest,
    setup: &Digest,
    dealer: &Digest,
    fresh: &[u8; 64],
) -> Result<Strings, Abort> {
    let mut s = hash::oracle("serac/deal", &[fresh, &p.encode(), holders, setup, dealer]);
    let (mut first, mut second) = ([[0; 256]; 5], [[0; 256]; 6]);
    smalls(&mut s, &mut first);
    smalls(&mut s, &mut second);
    let gamma = key::correlation(&first);
    if !ct::open(key::meets(&gamma)) {
        return Err(Abort::Test);
    }
    let (mut s1, mut s2) = ([[0; 256]; 5], [[0; 256]; 6]);
    lift(&first, &mut s1);
    lift(&second, &mut s2);
    let group = group_of(p, holders, setup, &s1, &s2, &mut s)?;
    ring::vector_ntt(&mut s1, 5);
    ring::vector_ntt(&mut s2, 6);
    Ok(strings(&group, &first, &gamma, &s1, &s2, &mut s))
}

/// What a holder's caller knows before it takes a string.
pub struct Known {
    /// The profile.
    pub profile: Profile,
    /// The holders' ML-KEM keys in its record.
    pub kems: Vec<Vec<u8>>,
    /// The public key of the dealer of the set-up, which it trusts with this key, or none for a run.
    pub setup: Option<Vec<u8>>,
    /// The digest of the authentic key of the dealer at the other end of the link, which no other dealer has.
    pub dealer: Digest,
}

/// The name of a dealt key, from the digest of its dealer and the first GROUP_BYTES bytes of a string.
pub fn kid(dealer: &Digest, group: &[u8]) -> Digest {
    hash::digest("serac/dealt", &[dealer, group])
}

impl Known {
    /// Whether the profile is plain, and keys have the origin and the holders of the record.
    fn meets(&self, keys: &Keys) -> bool {
        #[cfg(feature = "sealed")]
        if self.profile.sealed {
            return false;
        }
        match &self.setup {
            Some(key) => recorded(keys, Some(key), &self.kems),
            None => recorded(keys, None, &self.kems),
        }
    }
}

/// Takes a dealer's string, forms kid and the own key, and admits keys for life. Order on a sealed profile or sealed
/// keys, and if string or keys differ from known or from each other. Used if stored holds kid.
pub fn take(
    known: &Known,
    stored: &[Digest],
    keys: &Keys,
    dealt: &[u8],
    fresh: &[u8; 32],
) -> Result<Share, Abort> {
    ct::wiped!(STACK, {
        let Some(len) = hash::whole("serac/string", dealt) else { return Err(Abort::Malformed) };
        let dealt = &dealt[..len];
        if len <= GROUP_BYTES {
            return Err(Abort::Malformed);
        }
        ct::open_slice(&dealt[..GROUP_BYTES + 1]);
        let mut group = Group::decode(&dealt[..GROUP_BYTES])?;
        let named = group.profile == known.profile && known.meets(keys);
        if !named || group.holders != keys.terms.holders || dealt[GROUP_BYTES] as usize != keys.me {
            return Err(Abort::Order);
        }
        group.kid = kid(&known.dealer, &dealt[..GROUP_BYTES]);
        if stored.contains(&group.kid) {
            return Err(Abort::Used);
        }
        let mut share = Share::of_vectors(group, keys.me, &dealt[GROUP_BYTES + 1..])?;
        if !share.names(keys) {
            return Err(Abort::Order);
        }
        share.draw_own(fresh);
        share.bind(Origin::Dealt(known.dealer), &keys.digest()[..]);
        Ok(share)
    })
}

mod handed;
pub use handed::handed;
pub use handed::matched;

mod holds;
pub use holds::holds;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_key_test_holds_up_to_both_bounds() {
        let mut gamma = [0; 128];
        gamma[..5].copy_from_slice(&[9125, 3195, -66, 10, 2]);
        let moved = |at: usize| key::meets(&core::array::from_fn(|i| gamma[i] + (i == at) as i64));
        assert!(
            key::spread(&gamma) == 10_212_485 && key::meets(&gamma) && !moved(0) && !moved(127) && moved(2)
        );
    }

    #[test]
    fn a_dealer_ends_the_run_if_the_test_fails() {
        let p = Profile::row(3, 3, 1, 2).unwrap();
        let long = seed_engine::keys::Long::Aes;
        let kems = [1, 2, 3].map(|j| vec![j; 1568]);
        let holders = seed_engine::setup::holders(&kems).unwrap();
        let terms = Terms { n: 3, f: 1, holders, long, slots: p.cores.slots };
        let first = |fresh: &[u8; 64]| {
            let mut s = hash::oracle("serac/deal", &[fresh, &p.encode(), &holders, &[1; 64], &[9; 64]]);
            key::correlation(&[(); 5].map(|_| [(); 256].map(|_| small(&mut s))))
        };
        for meets in [true, false] {
            let mut all = (0u32..).map(|i| hash::digest("serac/test", &[&i.to_le_bytes()]));
            let fresh = all.find(|x| key::meets(&first(x)) == meets).unwrap();
            assert_eq!(
                deal(&p, &terms, &kems, (&[1; 64], &[9; 64]), &fresh).err(),
                (!meets).then_some(Abort::Test)
            );
        }
        let (mut s, mut seen) = (hash::oracle("serac/test", &[]), [0i32; 9]);
        (0..90_000).for_each(|_| seen[(small(&mut s) + 4) as usize] += 1);
        assert!(seen.iter().all(|x| (x - 10_000).abs() < 400));
    }
}
