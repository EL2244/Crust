//! Tools for plays by copies.
use super::{World, keys};
use mldsa::Set::MlDsa65;
use mldsa::{Poly, Q, ring};
use seed_engine::fq;
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use seed_engine::name::Salt;
use seed_engine::program::{Plan, members};
use serac::Party;
use serac::key::{Group, Share};

/// The store of a holder, read by a new process.
pub fn store(w: &World, j: usize) -> (Share, Keys) {
    let (share, keys) = w.parties[j].secrets();
    (Share::decode(&share.encode()).unwrap(), keys::again(keys))
}

pub fn copy(w: &World, j: usize) -> Party {
    let (share, keys) = store(w, j);
    let mut out = Party::new(share, keys).unwrap();
    out.admit_signers(&[super::hand::set(&w.signers)]);
    out
}

/// The first salt of a new process on these bytes.
pub fn salt((share, keys): &(Share, Keys), bytes: &[u8; 64]) -> Salt {
    let kid = &share.group().kid;
    Salt::sealed(&mut keys::again(keys), kid, &[0; 64], bytes)
        .unwrap_or_else(|_| Salt::draw(keys, kid, bytes))
}

/// The message of j in round r on a view, with its seal taken off by the tags in the messages at hand.
pub fn unseal(plan: &Plan, r: usize, view: &Digest, j: usize, at_hand: &[&Vec<u8>], tags: bool) -> Vec<u8> {
    let (sealers, guards, mut known) = (plan.sealers(r).0, plan.guards(), Vec::new());
    let tail = |l: usize| 32 * (guards >> l & 1) as usize * (sealers & !(1 << l)).count_ones() as usize;
    let mut out = at_hand[j][..at_hand[j].len() - tail(j)].to_vec();
    if sealers >> j & 1 == 1 {
        for l in members(guards & !(1 << j)).into_iter().filter(|_| tags) {
            let rank = (sealers & !(1 << l) & ((1 << j) - 1)).count_ones() as usize;
            known.extend_from_slice(&at_hand[l][at_hand[l].len() - tail(l) + 32 * rank..][..32]);
        }
        seed_engine::sealed::open(guards, r, view, j, &known, &mut out);
    }
    out
}

/// Solves m x = b modulo q, with at least as many rows as columns. None if the rank is short.
pub fn solve(mut m: Vec<Vec<u32>>, mut b: Vec<u32>) -> Option<Vec<u32>> {
    let (n, q) = (m[0].len(), Q as u64);
    for at in 0..n {
        let pivot = (at..m.len()).find(|&r| m[r][at] != 0)?;
        m.swap(at, pivot);
        b.swap(at, pivot);
        let inverse = fq::inverse(m[at][at]);
        m[at].iter_mut().for_each(|x| *x = ring::mul(*x, inverse));
        b[at] = ring::mul(b[at], inverse);
        let (top, rest) = m.split_at_mut(at + 1);
        for (k, row) in rest.iter_mut().enumerate() {
            let by = q - row[at] as u64;
            (at..n).for_each(|c| row[c] = ring::reduce(row[c] as u64 + by * top[at][c] as u64));
            b[at + 1 + k] = ring::reduce(b[at + 1 + k] as u64 + by * b[at] as u64);
        }
    }
    let mut x = vec![0u32; n];
    for r in (0..n).rev() {
        x[r] = (r + 1..n).fold(b[r], |s, c| ring::sub(s, ring::mul(m[r][c], x[c])));
    }
    Some(x)
}

/// Whether s_1 gives a signature on a message that nobody approved.
pub fn forges(g: &Group, s1: &[Poly]) -> bool {
    let (mut product, mut s2) = ([[0; 256]; 6], *g.t());
    g.matrix().times(s1, &mut product);
    (0..6).for_each(|i| ring::sub_assign(&mut s2[i], &product[i]));
    if s1.iter().chain(&s2).flatten().any(|&x| ring::centre(x).abs() > 4) {
        return false;
    }
    let (rho, empty) = (g.pk()[..32].try_into().unwrap(), [[0; 256]; 8]);
    let mut parts = mldsa::encode::SecretParts {
        rho,
        key: [1; 32],
        tr: *g.tr(),
        s1: [[0; 256]; 7],
        s2: empty,
        t0: empty,
    };
    parts.s1[..5].copy_from_slice(s1);
    parts.s2[..6].copy_from_slice(&s2);
    (0..6).for_each(|i| parts.t0[i] = ring::lifted(&mldsa::round::power2rounds(&g.t()[i]).1));
    let (mut sk, mut sig) = (vec![0; MlDsa65.sk_len()], vec![0; MlDsa65.sig_len()]);
    mldsa::encode::sk_encode(MlDsa65, &parts, &mut sk);
    mldsa::sign(MlDsa65, &sk, b"", b"never approved", &[0; 32], &mut sig)
        && harness::stock::verifies(g.pk(), b"", b"never approved", &sig)
}
