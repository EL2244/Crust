//! Keys from a dealer, on whom all holders rely.
use crate::Abort;
use crate::key::CAPS;
use crate::key::GROUP_BYTES;
use crate::key::Group;
use crate::key::Share;
use crate::key::VECTOR_BYTES;
use crate::key::Vectors;
use crate::key::listed;
use crate::profile::BOTH;
use crate::profile::GAMMA;
use crate::profile::PLACES;
use crate::profile::Profile;
use crate::view;
use large_engine::base::Base;
use large_engine::base::Planes;
use large_engine::base::Q;
use large_engine::base::Small;
use large_engine::base::Wide;
use large_engine::hash;
use large_engine::hash::Digest;
use large_engine::keys::Keys;
use large_engine::points;
use large_engine::points::Terms;
use mldsa::Set::MlDsa65;
use mldsa::keccak::Stream;
use mldsa::ring;
use zeroize::Zeroizing;

/// Bytes of stack that a call overwrites, as a best effort.
const STACK: usize = 1 << 17;

public_under!(
    "lab",
    /// The points of all holders on polynomials through these slots, from slot 0 on, and uniform points of f holders.
    fn share<B: Base>(p: &Profile, slots: &Planes<B>, s: &mut Stream) -> Vec<Planes<B>> {
        let (w, n, f, words) = (B::RING.planes(), p.terms.n, p.terms.f, slots.words());
        let (mut nodes, mut holders, mut out) = (Vec::new(), Vec::with_capacity(n), Vec::with_capacity(n));
        let mut known = Planes::<B>::new(slots.planes + f * w, slots.count);
        known.data[..slots.data.len()].copy_from_slice(&slots.data);
        for c in slots.planes..known.planes {
            B::draw(s, known.plane_mut(c), slots.count, B::RING.bits());
        }
        for i in 0..slots.planes / w {
            nodes.push(p.terms.slot::<B>(i));
        }
        for j in 0..n {
            holders.push(j);
        }
        nodes.extend_from_slice(&view::nodes::<B>(p, &holders[..f]));
        let weights = points::lagrange::<B>(&nodes, &view::nodes::<B>(p, &holders[f..]));
        let rest = points::expand::<B>(&weights, nodes.len()).times(&known);
        for j in 0..n {
            let (from, at) = if j < f { (&known, slots.planes + j * w) } else { (&rest, (j - f) * w) };
            out.push(Planes {
                planes: w,
                count: slots.count,
                data: from.data[at * words..(at + w) * words].to_vec(),
            });
        }
        out
    }
);

public_under!(
    "lab",
    /// The first 128 coefficients of Gamma.
    fn correlation(s: &[i64]) -> [i64; GAMMA] {
        let mut out = [0i64; GAMMA];
        for i in 0..GAMMA {
            for at in 0..BOTH {
                let (b, weight) = (at % 256, if at < PLACES[0] { 1 } else { 12 });
                let term = s[at].wrapping_mul(s[at - b + (b + i) % 256]);
                out[i] = out[i].wrapping_add(term.wrapping_mul(if b + i < 256 { weight } else { -weight }));
            }
        }
        out
    }
);

public_under!(
    "lab",
    /// Whether the key test holds.
    fn meets(gamma: &[i64; GAMMA]) -> bool {
        let mut spread = 0i64;
        for i in 1..GAMMA {
            spread = spread.wrapping_add(gamma[i].wrapping_mul(gamma[i]));
        }
        ((CAPS[0] as i64).wrapping_sub(gamma[0]) | (CAPS[1] as i64).wrapping_sub(spread)) >> 63 == 0
    }
);

/// The next value in [-4, 4]: 4 less the low four bits of the first byte in which they lie under 9.
fn small(s: &mut Stream) -> i64 {
    let mut b = [15u8];
    while !ct::open(b[0] & 15 < 9) {
        s.squeeze(&mut b);
    }
    4i64.wrapping_sub((b[0] & 15) as i64)
}

/// The digest that ends a string.
fn ending(b: &[u8]) -> Zeroizing<Digest> {
    Zeroizing::new(hash::digest("frazil-large/string", &[b]))
}

type Strings = Vec<Zeroizing<Vec<u8>>>;

/// The strings for all holders from 64 fresh bytes, for private and authenticated links. terms and setup are
/// those that all holders reported. Order unless the profile is valid on these terms, Malformed on 64 zeros,
/// and Test if the key fails its test. The caller counts each call as a run, and starts again on new bytes.
pub fn deal(profile: &Profile, terms: &Terms, setup: &Digest, fresh: &[u8; 64]) -> Result<Strings, Abort> {
    ct::wiped!(3 * STACK, {
        if !profile.valid() || profile.terms != *terms {
            return Err(Abort::Order);
        }
        if hash::same(fresh, &[0; 64]) {
            return Err(Abort::Malformed);
        }
        Ok(dealt(profile, setup, fresh)?.0)
    })
}

/// The slots of the key on equal wires, and those of its turns.
pub(crate) fn loaded(p: &Profile, key: &[i64]) -> (Planes<Small>, Planes<Q>) {
    let (slots, turns, each) = (p.terms.slots, p.turns(), p.bundles());
    let (mut equal, mut turned) = (Planes::<Small>::new(8 * slots, BOTH), Planes::<Q>::new(slots, PLACES[0]));
    for i in 0..slots * BOTH {
        equal.plane_mut(8 * (i / BOTH))[i % BOTH] = key[i % BOTH] as u32;
    }
    for k in 0..turns * PLACES[0] {
        let (turn, i) = (k / PLACES[0], k % PLACES[0]);
        let x = ring::from_signed(key[i - i % 256 + (i + 256 - turn) % 256] as i32);
        turned.plane_mut(i % turns)[turn * each + i / turns] =
            if i % 256 < turn { ring::sub(0, x) } else { x };
    }
    (equal, turned)
}

/// The values of single wires: four coefficients in the lanes of each, and s_1 modulo q.
fn single(key: &[i64]) -> (Planes<Small>, Planes<Q>) {
    let (mut lanes, mut long) = (Planes::<Small>::new(8, BOTH / 4), Planes::<Q>::new(1, PLACES[0]));
    for k in 0..8 * BOTH {
        let (c, i) = (k / BOTH, k % BOTH);
        Small::put(lanes.plane_mut(c), i / 4, Small::mul(points::IN[i % 4][c], key[i] as u64));
    }
    for i in 0..PLACES[0] {
        long.data[i] = ring::from_signed(key[i] as i32);
    }
    (lanes, long)
}

pub(crate) fn dealt(
    p: &Profile,
    setup: &Digest,
    fresh: &[u8; 64],
) -> Result<(Strings, Zeroizing<Vec<i64>>), Abort> {
    let mut s = hash::oracle("frazil-large/deal", &[fresh, &p.encode(), setup]);
    let (mut key, mut parts) = (Zeroizing::new(vec![0; BOTH]), Zeroizing::new([[0; 256]; 11]));
    for i in 0..BOTH {
        key[i] = small(&mut s);
        parts[i / 256][i % 256] = ring::from_signed(key[i] as i32);
    }
    let gamma = Zeroizing::new(correlation(&key));
    if !ct::open(meets(&gamma)) {
        return Err(Abort::Test);
    }
    let (mut rho, mut salt, mut t) = ([0u8; 32], [0u8; 64], [[0; 256]; 6]);
    s.squeeze(&mut rho);
    s.squeeze(&mut salt);
    let (a, whole) = mldsa::sample::try_expand_a(MlDsa65, &ct::open(rho));
    if !whole {
        return Err(Abort::Test);
    }
    a.times(&parts[..5], &mut t);
    for i in 0..6 {
        ring::add_assign(&mut t[i], &parts[5 + i]);
        ct::open_slice(&t[i]);
    }
    let group = Group::new(p, [setup, &ct::open(salt)], &ct::open(rho), &t).ok_or(Abort::Test)?;
    let ((equal, turned), mut high) =
        (if p.absent { single(&key) } else { loaded(p, &key) }, Planes::<Wide>::new(8, GAMMA));
    for i in 0..GAMMA {
        high.data[i] = gamma[i] as u64;
    }
    let (mut first, mut second, mut third) =
        (share(p, &equal, &mut s), share(p, &high, &mut s), share(p, &turned, &mut s));
    let mut out = Vec::with_capacity(p.terms.n);
    for j in 0..p.terms.n {
        let mut b = Zeroizing::new(Vec::with_capacity(GROUP_BYTES + VECTOR_BYTES + 96));
        b.extend_from_slice(&group.encode());
        b.push(j as u8);
        Vectors { ring: first.remove(0), gamma: second.remove(0), turns: third.remove(0) }.put(&mut b);
        let end = ending(&b);
        b.extend_from_slice(&end[..]);
        out.push(b);
    }
    Ok((out, key))
}

/// A holder takes a dealer's string on its pair keys, forms kid and draws its own key from 32 fresh bytes. kems are
/// the authentic ML-KEM keys of the caller's record, and dealer is the digest of the authentic key of the dealer at the
/// other end of the link. Malformed unless the digest that ends the string holds, Order if it names another profile,
/// set-up or holder, or if the keys were made among other holders, and Used if kid or tr is among the stored ones.
pub fn take(
    (profile, kems, keys, dealer): (&Profile, &[Vec<u8>], &Keys, &Digest),
    stored: &[Digest],
    dealt: &[u8],
    fresh: &[u8; 32],
) -> Result<Share, Abort> {
    ct::wiped!(2 * STACK, {
        if dealt.len() <= GROUP_BYTES + 64 {
            return Err(Abort::Malformed);
        }
        let (dealt, end) = dealt.split_at(dealt.len() - 64);
        if !hash::same(&ending(dealt)[..], end) {
            return Err(Abort::Malformed);
        }
        ct::open_slice(&dealt[..GROUP_BYTES + 1]);
        let mut group = Group::decode(&dealt[..GROUP_BYTES])?;
        let named = group.profile == *profile && profile.fits(keys) && group.setup == keys.name();
        if !named || !listed(keys, kems) || dealt[GROUP_BYTES] as usize != keys.me() {
            return Err(Abort::Order);
        }
        group.kid = hash::digest("frazil-large/dealt", &[dealer, &dealt[..GROUP_BYTES]]);
        if stored.contains(&group.kid) || stored.contains(&group.tr) {
            return Err(Abort::Used);
        }
        Ok(Share::new(group, keys, Vectors::take(profile, &dealt[GROUP_BYTES + 1..])?, fresh))
    })
}
