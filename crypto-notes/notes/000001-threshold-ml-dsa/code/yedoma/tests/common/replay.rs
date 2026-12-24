//! Replays of recorded batches to copied processes, and linear algebra for the reader.
use mldsa::Set::MlDsa65;
use mldsa::encode::{SecretParts, sk_encode};
use mldsa::{Matrix, Poly, Q, ring};
use seed_engine::hash::{self, Digest};
use seed_engine::keys::Keys;
use seed_engine::program::{Place, Plan, Public, members};
use seed_engine::relay::Relay;
use seed_engine::{Abort, Set, sealed, wire};
use yedoma::key::Group;

/// All messages and replies of a batch among the first holders, and the digest before each round. Step 0 is Join.
#[derive(Default)]
pub struct Record {
    pub request: Vec<u8>,
    pub fresh: Vec<[u8; 64]>,
    pub sent: Vec<Vec<Vec<u8>>>,
    pub replies: Vec<Vec<Vec<u8>>>,
    pub views: Vec<Digest>,
}

/// A new process on the store of these keys.
pub fn started(keys: &Keys) -> Keys {
    let b = keys.encode();
    if keys.sealed() {
        sealed::load(&b, &mut seed_engine::sealed::Process::new(&super::keys::BUILD))
    } else {
        Keys::decode(&b)
    }
    .unwrap()
}

/// Adds the stream of the seal of sender j on this view, under the tags in these messages of all senders.
pub fn seal(plan: &Plan, r: usize, view: &Digest, j: usize, tags: &[Vec<u8>], message: &mut [u8]) {
    let (all, guards) = (plan.sealers(r).0, plan.guards());
    if all >> j & 1 == 0 {
        return;
    }
    let count = |l: usize| (guards >> l & 1) as usize * (all & !(1 << l)).count_ones() as usize;
    let tag = |l: usize| {
        let at =
            tags[l].len() - 32 * count(l) + 32 * (all & !(1 << l) & ((1 << j) - 1)).count_ones() as usize;
        tags[l][at..at + 32].to_vec()
    };
    let all: Vec<u8> = members(guards & !(1 << j)).into_iter().flat_map(tag).collect();
    let head = [&guards.to_le_bytes()[..], &(r as u16).to_le_bytes(), &[j as u8]].concat();
    let mut stream = vec![0; message.len() - 32 * count(j)];
    hash::oracle("seed-engine/seal", &[&head, view, &all]).squeeze(&mut stream);
    message.iter_mut().zip(stream).for_each(|(a, b)| *a ^= b);
}

/// Puts bytes at a place of all replies.
pub fn put(plan: &Plan, replies: &mut [Vec<u8>], place: Place, b: &[u8]) {
    replies.iter_mut().enumerate().for_each(|(v, x)| x[plan.reply_at(place, v)].copy_from_slice(b));
}

/// The next message of a party on a reply, and its digest.
pub type Step<'a> = &'a mut dyn FnMut(usize, &[u8]) -> Result<(Vec<u8>, Digest), Abort>;
/// A change of the replies to a round.
pub type Edit<'a> = &'a mut dyn FnMut(usize, &mut [Vec<u8>]);

/// Replays a record to the parties of set up to round last. The others repeat their messages, and places that need
/// them get the old replies. A message that the tags at hand do not open counts as the old one before round last. It
/// gives the last messages, as far as these tags open them, and the sums if the relay takes them. None if a party stops.
pub fn replay(
    plan: &Plan,
    rec: &Record,
    set: Set,
    last: usize,
    step: Step,
    edit: Edit,
) -> Option<(Vec<Vec<u8>>, Option<Relay>)> {
    let (mut relay, mut replies, mut plain) =
        (Relay::open(plan.clone(), &rec.views[1]), rec.replies[0].clone(), Vec::new());
    for r in 1..=last {
        let (mut now, mut views) = (rec.sent[r].clone(), vec![rec.views[r]; rec.sent[r].len()]);
        for j in members(set) {
            (now[j], views[j]) = step(j, &replies[j]).ok()?;
        }
        plain = now.clone();
        let mut again = now.clone();
        for j in 0..now.len() {
            let tags = if set >> j & 1 == 1 { &now } else { &rec.sent[r] };
            seal(plan, r, &views[j], j, tags, &mut plain[j]);
            again[j] = plain[j].clone();
            if r < last
                && views[j] != rec.views[r]
                && plan.guards() & !set != 0
                && plan.sealers(r).0 >> j & 1 == 1
            {
                let (mut old, mut blank) = (rec.sent[r][j].clone(), now[j].clone());
                seal(plan, r, &rec.views[r], j, &rec.sent[r], &mut old);
                seal(plan, r, &views[j], j, tags, &mut blank);
                let body = (0..old.len()).rev().find(|&i| blank[i] != now[j][i]).map_or(0, |i| i + 1);
                again[j][..body].copy_from_slice(&old[..body]);
            }
            seal(plan, r, &relay.digest(), j, &now, &mut again[j]);
        }
        let Ok(next) = relay.round(&again) else {
            assert_eq!(r, last);
            return Some((plain, None));
        };
        replies = next;
        for (place, _, _) in plan.places(r).into_iter().filter(|x| x.1 & !set != 0) {
            for v in members(set) {
                let at = plan.reply_at(place, v);
                replies[v][at.clone()].copy_from_slice(&rec.replies[r][v][at]);
            }
        }
        edit(r, &mut replies);
    }
    Some((plain, Some(relay)))
}

/// The recorded reply to an open place, as values of this many bits.
pub fn recorded(plan: &Plan, rec: &Record, p: Public, count: usize, bits: usize) -> Vec<u32> {
    let place = plan.place_of_public(p);
    let v = plan.targets()[0];
    wire::take_values(&rec.replies[plan.round(place)][v][plan.reply_at(place, v)], count, bits).unwrap()
}

pub fn power(x: u64, mut e: u64, m: u64) -> u64 {
    let (mut out, mut b) = (1, x % m);
    while e > 0 {
        if e & 1 == 1 {
            out = out * b % m;
        }
        b = b * b % m;
        e >>= 1;
    }
    out
}

/// Solves rows (coefficients, then the right side) modulo a prime under 2^24. None if the rank is short.
pub fn solve(mut rows: Vec<Vec<u32>>, n: usize, m: u64) -> Option<Vec<u32>> {
    for c in 0..n {
        let p = (c..rows.len()).find(|&r| rows[r][c] != 0)?;
        rows.swap(c, p);
        let inv = power(rows[c][c] as u64, m - 2, m);
        rows[c].iter_mut().for_each(|x| *x = (*x as u64 * inv % m) as u32);
        let pivot = rows[c].clone();
        for r in c + 1..rows.len() {
            let k = rows[r][c] as u64;
            if k != 0 {
                let neg = m - k;
                for i in c..=n {
                    rows[r][i] = ((rows[r][i] as u64 + neg * pivot[i] as u64) % m) as u32;
                }
            }
        }
    }
    let mut x = vec![0u32; n];
    for c in (0..n).rev() {
        let mut s = rows[c][n] as u64;
        for i in c + 1..n {
            s = (s + (m - rows[c][i] as u64) * x[i] as u64) % m;
        }
        x[c] = s as u32;
    }
    Some(x)
}

/// The columns of a matrix on coefficients: column i is A times unit vector i.
pub fn columns(a: &Matrix) -> Vec<Vec<u32>> {
    let one = |i: usize| {
        let (mut v, mut w) = ([[0; 256]; 5], [[0; 256]; 6]);
        v[i / 256][i % 256] = 1;
        a.times(&v, &mut w);
        w.as_flattened().to_vec()
    };
    (0..1280).map(one).collect()
}

/// y with A y = w, slot by slot, from the first five rows. None unless the sixth fits.
pub fn preimage(a: &Matrix, w: &[u32]) -> Option<Vec<u32>> {
    let mut hat: Vec<Poly> = w.as_chunks().0.to_vec();
    hat.iter_mut().for_each(ring::ntt);
    let mut cols = Vec::new();
    for s in 0..5 {
        let (mut v, mut out) = ([[0; 256]; 5], [[0; 256]; 6]);
        v[s] = [1; 256];
        a.times_ntt(&v, &mut out);
        cols.push(out);
    }
    let mut y = [[0u32; 256]; 5];
    for k in 0..256 {
        let rows = (0..6).map(|r| (0..5).map(|s| cols[s][r][k]).chain([hat[r][k]]).collect()).collect();
        let x = solve(rows, 5, Q as u64)?;
        (0..5).for_each(|s| y[s][k] = x[s]);
    }
    y.iter_mut().for_each(ring::intt);
    let mut back = [[0; 256]; 6];
    a.times(&y, &mut back);
    (back.as_flattened() == w).then(|| y.as_flattened().to_vec())
}

/// x / c in the ring, polynomial by polynomial.
pub fn divide(x: &[u32], c: &Poly) -> Option<Vec<u32>> {
    let mut one = [0; 256];
    one[0] = 1;
    let (mut chat, mut unit) = (*c, one);
    ring::ntt(&mut chat);
    ring::ntt(&mut unit);
    let mut out = Vec::new();
    for p in x.as_chunks::<256>().0 {
        let mut h = *p;
        ring::ntt(&mut h);
        for k in 0..256 {
            if chat[k] == 0 {
                return None;
            }
            h[k] = (h[k] as u64 * power(chat[k] as u64, Q as u64 - 2, Q as u64) % Q as u64 * unit[k] as u64
                % Q as u64) as u32;
        }
        ring::intt(&mut h);
        out.extend(h);
    }
    Some(out)
}

/// Whether s_1 is short, gives a short s_2, and signs a fresh message under the stock verifier.
pub fn forges(g: &Group, s1: &[u32]) -> bool {
    let short = |v: &[u32]| v.iter().all(|&x| ring::centre(x).abs() <= 4);
    if s1.len() != 1280 || !short(s1) {
        return false;
    }
    let mut s = SecretParts {
        rho: g.pk[..32].try_into().unwrap(),
        key: [1; 32],
        tr: g.tr,
        s1: [[0; 256]; mldsa::MAX_L],
        s2: [[0; 256]; mldsa::MAX_K],
        t0: [[0; 256]; mldsa::MAX_K],
    };
    s.s1[..5].as_flattened_mut().copy_from_slice(s1);
    let mut w = [[0; 256]; 6];
    g.a.times(&s.s1[..5], &mut w);
    for i in 0..6 {
        s.s2[i] = g.t[i];
        ring::sub_assign(&mut s.s2[i], &w[i]);
        s.t0[i] = ring::lifted(&mldsa::round::power2rounds(&g.t[i]).1);
    }
    if !short(s.s2[..6].as_flattened()) {
        return false;
    }
    let (mut sk, mut sig) = (vec![0; MlDsa65.sk_len()], vec![0; MlDsa65.sig_len()]);
    sk_encode(MlDsa65, &s, &mut sk);
    mldsa::sign(MlDsa65, &sk, b"", b"never approved", &[0; 32], &mut sig)
        && mldsa::verify(MlDsa65, &g.pk, b"", b"never approved", &sig)
}

pub fn minus(a: &[u32], b: &[u32]) -> Vec<u32> {
    a.iter().zip(b).map(|(&a, &b)| ring::sub(a, b)).collect()
}

pub fn plus(a: &[u32], b: &[u32]) -> Vec<u32> {
    a.iter().zip(b).map(|(&a, &b)| ring::add(a, b)).collect()
}

pub fn scaled(a: &[u32], k: u32) -> Vec<u32> {
    a.iter().map(|&a| ring::mul(a, k)).collect()
}
