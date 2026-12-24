//! Two moves of a party that holds more of a set-up than the model grants.
#![allow(dead_code)]
use crate::kit::common::hand::Ask;
use crate::kit::common::replay::{minus, preimage, solve, started};
use crate::kit::common::{Fail, World};
use crate::kit::{ALL, honest, signs};
use harness::meter::Silence;
use harness::{Meter, seed::Seeds};
use mldsa::ring;
use seed_engine::keys::{Keys, Origin, Terms, sets};
use seed_engine::name::Request;
use seed_engine::{Abort, Set, fp, hash, rule};
use std::ops::Range;
use yedoma::Party;
use yedoma::ideal::open;
use yedoma::key::{GROUP_BYTES, Group, Share};
use yedoma::keygen::{Host, Keygen};
use yedoma::profile::{KEY, Profile};

/// The bytes of the name in a stored form of keys, and of the salt in a dealer's string.
pub const NAME: Range<usize> = 68..132;
/// The bytes after the seeds in a stored form: origin, salt and digest.
pub const TAIL: usize = 193;
/// The bytes of kid and of rho in a group.
pub const KID: Range<usize> = 72..136;
pub const RHO: Range<usize> = 136..168;
/// The bytes of the number and of the name of a split, after the group in an owner's string.
pub const HEAD: usize = 65;
/// The bytes after the vectors in a stored share: origin and digest.
pub const END: usize = 129;

/// The call that refused, and its reason.
pub type Refused = (&'static str, Abort);

pub fn copy(share: &Share) -> Share {
    Share::decode(&share.encode()).unwrap()
}

/// The points modulo p of s_2 in a share.
pub fn short(share: &Share) -> (usize, Vec<u32>) {
    (share.me(), share.opened().1[0][1280..].to_vec())
}

pub fn equal(a: &[u32], b: &[u32]) -> usize {
    a.iter().zip(b).filter(|x| x.0 == x.1).count()
}

/// The values at x of the polynomials modulo p through the points of these holders.
fn through(points: &[(usize, Vec<u32>)], x: usize) -> Vec<u32> {
    let at = |l: usize| l as u32 + 1;
    let factor = |l, o| fp::mul(fp::sub(x as u32, at(o)), fp::inverse(fp::sub(at(l), at(o))));
    let weight = |l| points.iter().filter(|o| o.0 != l).fold(1, |w, o| fp::mul(w, factor(l, o.0)));
    let weights: Vec<_> = points.iter().map(|y| weight(y.0)).collect();
    let sum = |i| points.iter().zip(&weights).fold(0, |s, (y, &w)| fp::add(s, fp::mul(w, y.1[i])));
    (0..points[0].1.len()).map(sum).collect()
}

/// Whether these points of s_2 give a key that signs: s_2 is their value at 0, and A s_1 is t less s_2.
pub fn key(g: &Group, points: &[(usize, Vec<u32>)]) -> bool {
    let lift = |x: u32| ring::from_signed(x as i32 - (x > fp::MOD / 2) as i32 * fp::MOD as i32);
    let s2: Vec<_> = through(points, 0).into_iter().map(lift).collect();
    preimage(&g.a, &minus(g.t.as_flattened(), &s2)).is_some_and(|s1| signs(g, &s1))
}

/// A share of zeros for a line that the adversary holds.
pub fn zeros(g: &Group, keys: &Keys) -> Share {
    let mut b = [g.encode(), vec![keys.me as u8]].concat();
    b.resize(GROUP_BYTES + 1 + END + KEY * (23 + 10 * g.profile.slots) / 8, 0);
    let mut share = Share::decode(&b).unwrap();
    share.forge(keys);
    share
}

pub fn why(fail: Fail) -> Abort {
    match fail {
        Fail::Party(_, Silence::Aborted(e)) | Fail::Coordinator(e) => e,
        other => panic!("{other:?}"),
    }
}

/// An honest holder starts on its share and its keys, and the adversary plays all other lines, on these keys and shares
/// of zeros. After one batch it starts one run on five attempts, in which the holder is a helper and approves nothing.
/// Only the holder adds a term to Fetch on w, and the adversary opens this wire and the vectors b_j from its own points.
/// It gives the least count of attempts that fixes the holder's points of s_2 modulo p, and these points.
pub fn points(share: Share, own: Keys, others: &[Keys]) -> Result<(usize, Vec<u32>), Refused> {
    Party::new(copy(&share), started(&own)).map_err(|e| ("Party::new", e))?;
    let (g, j, n) = (share.group().clone(), share.me(), others.len() + 1);
    let (mut shares, mut keys): (Vec<_>, Vec<_>) = others.iter().map(|k| (zeros(&g, k), started(k))).unzip();
    shares.insert(j, share);
    keys.insert(j, own);
    let mut w = World::of(shares, keys, Seeds::Fixed("strangers"));
    w.batch(&mut Meter::new(n), 6).map_err(|e| ("the batch", why(e)))?;
    let mine: Vec<_> = (0..n).filter(|&l| l != j).collect();
    let approvers: Set = mine[..g.profile.approvers].iter().map(|l| 1 << l).sum();
    let attempts = w.coordinator.ready().0[..5].to_vec();
    let at_j = |a| {
        let b = |&l: &usize| (l, w.parties[l].attempt(a).unwrap().0.near.b.clone());
        through(&mine[..=g.profile.f].iter().map(b).collect::<Vec<_>>(), j + 1)
    };
    let b: Vec<_> = attempts.iter().map(at_j).collect();
    let ask = Ask { approvers, approve: approvers, attempts, rounds: 3, ..w.ask(0, 0) };
    let seen = w.run(&ask, ALL, &mut honest);
    seen.refused.map_or(Ok(()), |e| Err(("the run", e.1)))?;
    let (weight, mut rows) = (fp::lagrange_at((1 << n) - 1, j, 0), vec![Vec::new(); 6]);
    for (a, t) in seen.script.as_ref().unwrap().tries.iter().enumerate() {
        let mut point =
            |&l: &usize| (l, w.parties[l].flight().unwrap().1.residues(t.parts[0].fetched[0]).to_vec());
        let y = through(&mine[..=g.profile.f].iter().map(&mut point).collect::<Vec<_>>(), 0);
        let c: Vec<_> = t.c.iter().map(|&x| ring::centre(x).rem_euclid(fp::MOD as i32) as u32).collect();
        for (h, slot) in (0..24).flat_map(|h| (0..26).map(move |slot| (h, slot))) {
            let mut row = vec![0; 257];
            for iota in 0..64 {
                let (k, factor) = (64 * (h % 4) + iota, fp::mul(weight, b[a][64 * slot + iota]));
                for i in 0..256 {
                    let x = if i <= k { c[k - i] } else { fp::sub(0, c[256 + k - i]) };
                    row[i] = fp::add(row[i], fp::mul(factor, x));
                }
            }
            row[256] = y[26 * h + slot];
            rows[h / 4].push(row);
        }
        let all: Option<Vec<_>> = rows.iter().map(|r| solve(r.clone(), 256, fp::MOD as u64)).collect();
        if let Some(all) = all {
            return Ok((a + 1, all.concat()));
        }
    }
    panic!("five attempts have full rank")
}

/// Whoever knows all seeds of a set-up runs a recorded key generation again, on pair keys of zeros, which cancel in all
/// sums. It needs the request alone. Whether the key that it gets signs under the public key of the group.
pub fn again(
    g: &Group,
    name: &[u8; 64],
    terms: &Terms,
    seed: &dyn Fn(Set) -> [u8; 32],
    request: &[u8],
) -> bool {
    let (p, n): (&Profile, _) = (&g.profile, terms.n);
    let one = |j: usize| {
        let mut b = [&terms.encode()[..], &[j as u8], name, &vec![0; 32 * (n - 1)]].concat();
        sets(n, terms.f, 1 << j).into_iter().for_each(|u| b.extend(seed(u)));
        Keys::forged(&[b, vec![0; TAIL]].concat())
    };
    let keys: Vec<_> = (0..n).map(one).collect();
    let start = |k: &Keys| {
        let mut x = Keygen::new(p, crate::kit::record(terms, Origin::Run).with(k), &[1; 64]).unwrap().0;
        x.leave_out(rule::OWN_SALT);
        x
    };
    let (mut all, mut host): (Vec<_>, _) =
        (keys.iter().map(start).collect(), Host::new(p, terms, name).unwrap());
    let salts: Vec<_> = Request::decode(request).unwrap().salts.iter().map(|s| s.to_vec()).collect();
    let mut replies = host.round(&salts).unwrap();
    while !all[0].waits_for_verdict() {
        let sent: Vec<_> = (0..n).map(|j| all[j].step(&keys[j], &replies[j]).unwrap()).collect();
        replies = host.round(&sent).unwrap();
    }
    let shares: Vec<_> = all.into_iter().zip(&replies).map(|(x, r)| x.finish(r).unwrap()).collect();
    signs(g, &open((1 << n) - 1, 0, &shares.iter().map(|x| x.opened().0).collect::<Vec<_>>())[..1280])
}

/// The seeds in these stores, and zeros for those that they lack.
pub fn seeds<'a>(stores: &'a [&Keys]) -> impl Fn(Set) -> [u8; 32] + 'a {
    |u| stores.iter().find_map(|k| k.seed(u)).unwrap_or([0; 32])
}

/// A dealer's string with these bytes in the field of the salt, under a new digest.
pub fn salted(keys: &Keys, field: &[u8]) -> Vec<u8> {
    let mut b = keys.sent().unwrap().to_vec();
    b.truncate(b.len() - 64);
    b[NAME].copy_from_slice(field);
    hash::end("seed-engine/dealt-string", &mut b);
    b
}

/// All but entry j.
pub fn without<T>(mut all: Vec<T>, j: usize) -> (T, Vec<T>) {
    (all.remove(j), all)
}
