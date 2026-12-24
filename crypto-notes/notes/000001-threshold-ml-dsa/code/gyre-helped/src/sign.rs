//! A signer: it gives out nonces, takes hand-offs, and signs an attempt in three rounds.
//!
//! Each message carries a pad from pair keys that sums to zero over S, keyed on a chain of digests: d_1 hashes the
//! label, group, lane and the formatted message M', and d_{r+1} hashes d_r and the coordinator's reply. So a sum opens
//! only if every signer saw one message and one chain of replies, and a signer answers each round of an attempt once.
//! 1. On the formatted message M' that its caller approved for S, signer j removes the attempt from the held ones and
//!    sends [E]. The reply E* gives w1* and c*: the signer reads the five low digits of base 16 of each element of E*,
//!    while the lock covers the whole element.
//! 2. It sends [psi(c*)] and [psi'(c*)]. The reply is the claimed psi* and psi'*.
//! 3. If the test passes on V* = (E*, psi*, psi'*), it draws g_j in F and sends [m] + G(d_3, j, g_j), and for each i
//!    in S the lock [tau_i] + <c*, [sigma_i]>, to which it adds g_j + <K_j, P(c*) - V*> at i = j.
//!
//! Lock i sums to g_i + <K_i, V(c*) - V*>. If every claim is true it is g_i, and the coordinator removes G; if not,
//! it is g_i plus a value that only K_i gives, and the mask m stays hidden.
use crate::extension::F11;
use crate::field::{add, mul, sub};
use crate::hand_off::{Share, accept, live_place};
use crate::hash::{Digest, bytes_of, digest, values};
use crate::key::{
    E_VALUES, HolderKey, M_VALUES, N1, N2, OUTPUTS, Public, SET, against, inner, poly_of, vector,
};
use crate::pack::{point, weights};
use crate::public_test::{test, w1_of};
use crate::wire::{Abort, Reader, Writer};
use alloc::vec::Vec;
use mldsa::ring::{Poly, intt, ntt, product};
use mldsa::{hash, sample};
use zeroize::Zeroize;

mod among;

/// The place of xi in a share.
pub const AT_XI: usize = 0;
/// The place of x in a share.
pub const AT_X: usize = N1;
/// The place of E in a share.
pub const AT_E: usize = N1 + N2;
/// The place of m in a share.
pub const AT_M: usize = N1 + N2 + E_VALUES;
/// The place of the tags in a share.
pub const AT_TAGS: usize = OUTPUTS;

/// Where an attempt stands at a signer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Stage {
    /// Handed off, with no round answered.
    Held,
    /// Round 1 answered.
    First,
    /// Round 2 answered.
    Second,
}

/// An attempt that a signer holds, with what its rounds have fixed.
struct Attempt {
    share: Share,
    stage: Stage,
    mu: [u8; 64],
    chain: Digest,
    e: Vec<u32>,
    w1: Vec<u32>,
    c_tilde: [u8; 64],
    c_hat: Poly,
}

/// A holder that signs: its key, the nonces that it gave out and has not used, and the attempts that it holds.
pub struct Signer {
    key: HolderKey,
    nonces: Vec<Digest>,
    /// Nonces given out so far, which each nonce hashes, so that a repeated seed gives a new one.
    issued: u64,
    attempts: Vec<Attempt>,
}

/// The digest that starts an attempt's chain: its label, group, lane and the formatted message M'.
pub fn first_link(label: &Digest, group: u32, lane: u32, formatted: &[u8]) -> Digest {
    digest(b"gyre-helped/attempt", &[label, &group.to_le_bytes(), &lane.to_le_bytes(), formatted])
}

/// The next digest of the chain, after the coordinator's reply.
pub fn next_link(chain: &Digest, reply: &[u32]) -> Digest {
    digest(b"gyre-helped/reply", &[chain, &bytes_of(reply)])
}

/// g_j = PRF(private seed of j; d_3, j): the seed of signer j's lock on an attempt. It reads no fresh byte,
/// so a stuck or known random source cannot show it, and it differs for each attempt since d_3 does.
pub fn draw(private: &[u8; 32], chain: &Digest, signer: u32) -> F11 {
    let mut v = values(b"gyre-helped/draw", &[private, chain, &signer.to_le_bytes()], 11);
    let g = F11::at(&v, 0);
    v.zeroize();
    g
}

/// G(d_3, j, g): the pad on signer j's share of m, which the coordinator can remove only once it reads g from lock j.
pub fn unlocking(chain: &Digest, signer: u32, g: &F11) -> Vec<u32> {
    let mut seed = bytes_of(&g.0);
    let out = values(b"gyre-helped/lock", &[chain, &signer.to_le_bytes(), &seed], M_VALUES);
    seed.zeroize();
    out
}

/// The Lagrange weight at 0 of the signer at place at of S, for shares of degree T - 1 at the points i + 1.
pub fn weight_of(signers: &[u32], at: usize) -> u32 {
    let mut nodes = Vec::with_capacity(signers.len());
    for q in 0..signers.len() {
        nodes.push(point(signers[q] as usize));
    }
    weights(&nodes, &[0])[0][at]
}

/// The name of an attempt in a request: label, group and lane.
fn put_name(w: &mut Writer, label: &Digest, group: u32, lane: u32) {
    w.bytes(label);
    w.number(group as usize);
    w.number(lane as usize);
}

/// FIPS 204's formatted message M' = 0 || |ctx| || ctx || M of pure signing, or None for a context above 255 bytes.
pub fn formatted(context: &[u8], message: &[u8]) -> Option<Vec<u8>> {
    if context.len() > 255 {
        return None;
    }
    let mut out = Vec::with_capacity(2 + context.len() + message.len());
    out.push(0);
    out.push(context.len() as u8);
    out.extend_from_slice(context);
    out.extend_from_slice(message);
    Some(out)
}

/// The request of round 1: the attempt and the formatted message M'.
pub fn request_one(label: &Digest, group: u32, lane: u32, formatted: &[u8]) -> Vec<u8> {
    let mut w = Writer::new();
    put_name(&mut w, label, group, lane);
    w.number(formatted.len());
    w.bytes(formatted);
    w.finish()
}

/// The request of round 2: the attempt and the claimed E*, five digits to an element.
pub fn request_two(label: &Digest, group: u32, lane: u32, e: &[u32]) -> Vec<u8> {
    let mut w = Writer::new();
    put_name(&mut w, label, group, lane);
    w.values(e);
    w.finish()
}

/// The request of round 3: the attempt and the claimed psi* and psi'*.
pub fn request_three(label: &Digest, group: u32, lane: u32, psi: &[u32], psi2: &[u32]) -> Vec<u8> {
    let mut w = Writer::new();
    put_name(&mut w, label, group, lane);
    w.values(psi);
    w.values(psi2);
    w.finish()
}

/// Reads the name of an attempt.
fn read_name(r: &mut Reader) -> Result<(Digest, u32, u32), Abort> {
    let label = r.digest()?;
    let group = r.number(u32::MAX as usize)? as u32;
    let lane = r.number(u32::MAX as usize)? as u32;
    Ok((label, group, lane))
}

/// The 1,536 digits of E*: the five low digits of base 16 of each element, and the lowest of the last. Higher bits are
/// not read here; the lock covers the whole element.
pub fn digits_of(e: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(N2);
    for c in 0..N2 {
        let x = if c / 5 < e.len() { e[c / 5] } else { 0 };
        out.push((x >> (4 * (c % 5))) % 16);
    }
    out
}

/// w1 as six polynomials.
pub fn w1_polys(w1: &[u32]) -> [Poly; 6] {
    let mut out = [[0u32; 256]; 6];
    for c in 0..N2 {
        out[c / 256][c % 256] = w1[c];
    }
    out
}

/// The challenge hash of mu and w1, and the transform of c.
pub fn challenge(mu: &[u8; 64], w1: &[u32]) -> ([u8; 64], Poly) {
    let c_tilde = hash::commitment_hash(SET, mu, &w1_polys(w1));
    let mut c_hat = sample::challenge(SET, &c_tilde);
    ntt(&mut c_hat);
    (c_tilde, c_hat)
}

impl Signer {
    /// A signer with its lasting key, no nonce and no attempt.
    pub fn new(key: HolderKey) -> Signer {
        Signer { key, nonces: Vec::new(), issued: 0, attempts: Vec::new() }
    }

    /// A signer that goes on after a restart, from the last stored count of its nonces, which must not lag.
    pub fn resume(key: HolderKey, issued: u64) -> Signer {
        let mut signer = Signer::new(key);
        signer.issued = issued;
        signer
    }

    /// The nonces given out so far. The caller stores this count after each call of nonce, before the nonce leaves.
    pub fn issued(&self) -> u64 {
        self.issued
    }

    /// The holder's number.
    pub fn me(&self) -> usize {
        self.key.me
    }

    /// A fresh nonce from a seed, kept until a hand-off uses it. It hashes the signer's private seed and a count of
    /// the nonces given out beside the fresh seed, so that a stuck, known or repeated seed neither gives it away nor
    /// repeats it within one signer. At the count 2^64 - 1 it refuses, with no change.
    pub fn nonce(&mut self, seed: &[u8; 32]) -> Result<Digest, Abort> {
        ct::wiped!(crate::STACK, {
            if self.issued == u64::MAX {
                return Err(Abort::Rule);
            }
            let count = self.issued.to_le_bytes();
            self.issued += 1;
            // The nonce is given out, so it is public.
            let n = ct::open(digest(
                b"gyre-helped/signer-nonce",
                &[&self.key.holders[self.key.me], &(self.key.me as u32).to_le_bytes(), seed, &count],
            ));
            self.nonces.push(n);
            Ok(n)
        })
    }

    /// Strikes a nonce that no hand-off has used, and says whether it was live. No hand-off on it is taken after.
    pub fn forget_nonce(&mut self, nonce: &Digest) -> bool {
        let live = live_place(&self.nonces, nonce);
        let found = live < self.nonces.len();
        let mut kept = Vec::with_capacity(self.nonces.len());
        for i in 0..self.nonces.len() {
            if i != live {
                kept.push(self.nonces[i]);
            }
        }
        self.nonces = kept;
        found
    }

    /// The attempts held, at any stage.
    pub fn held(&self) -> usize {
        self.attempts.len()
    }

    /// The label, group and lane of each attempt held, as close takes them.
    pub fn names(&self) -> Vec<(Digest, u32, u32)> {
        let mut out = Vec::with_capacity(self.attempts.len());
        for i in 0..self.attempts.len() {
            let s = &self.attempts[i].share;
            out.push((s.label, s.group, s.lane));
        }
        out
    }

    /// Takes a hand-off (hand_off::accept) and holds one attempt for each lane that is not void. It returns their
    /// number.
    pub fn take(&mut self, public: &Public, incoming: &[u8]) -> Result<usize, Abort> {
        ct::wiped!(crate::STACK, {
            let mut shares = accept(public, &self.key, &mut self.nonces, incoming)?;
            let n = shares.len();
            for _ in 0..n {
                if let Some(share) = shares.pop() {
                    self.attempts.push(Attempt {
                        share,
                        stage: Stage::Held,
                        mu: [0; 64],
                        chain: [0; 64],
                        e: Vec::new(),
                        w1: Vec::new(),
                        c_tilde: [0; 64],
                        c_hat: [0; 256],
                    });
                }
            }
            Ok(n)
        })
    }

    /// Drops an attempt at any stage with its share, and says whether it was held. The take struck the nonce of its
    /// hand-off, so the attempt cannot be taken again. This is not the close of section 7 of the proof file, which
    /// ends only an attempt whose psi has not left, so no vouch for reuse of a nonce may rest on this call.
    pub fn close(&mut self, label: &Digest, group: u32, lane: u32) -> bool {
        let i = self.find(label, group, lane);
        if i == self.attempts.len() {
            return false;
        }
        let _ = self.take_attempt(i);
        true
    }

    /// The place of an attempt, or the number of attempts if there is none.
    fn find(&self, label: &Digest, group: u32, lane: u32) -> usize {
        let mut at = self.attempts.len();
        for i in 0..self.attempts.len() {
            let s = &self.attempts[i].share;
            if at == self.attempts.len() && s.label == *label && s.group == group && s.lane == lane {
                at = i;
            }
        }
        at
    }

    /// Takes the attempt at place i out of the list, and keeps the others in their order.
    fn take_attempt(&mut self, i: usize) -> Option<Attempt> {
        let n = self.attempts.len();
        let mut after = Vec::with_capacity(n);
        for _ in i + 1..n {
            if let Some(a) = self.attempts.pop() {
                after.push(a);
            }
        }
        let taken = self.attempts.pop();
        for _ in 0..after.len() {
            if let Some(a) = after.pop() {
                self.attempts.push(a);
            }
        }
        taken
    }

    /// The place of an attempt at the given stage, or an abort.
    fn at_stage(&self, label: &Digest, group: u32, lane: u32, stage: Stage) -> Result<usize, Abort> {
        let i = self.find(label, group, lane);
        if i == self.attempts.len() || self.attempts[i].stage != stage {
            return Err(Abort::Step);
        }
        Ok(i)
    }

    /// The pad on a message of n values under the chain: it sums to zero over S.
    fn pad(&self, signers: &[u32], chain: &Digest, n: usize) -> Vec<u32> {
        let me = self.key.me as u32;
        let mut out = alloc::vec![0u32; n];
        for q in 0..signers.len() {
            let other = signers[q];
            if other != me {
                let (low, high) = if me < other { (me, other) } else { (other, me) };
                let key = &self.key.holders[other as usize];
                let mut v =
                    values(b"gyre-helped/pad", &[key, &low.to_le_bytes(), &high.to_le_bytes(), chain], n);
                for c in 0..n {
                    out[c] = if me < other { add(out[c], v[c]) } else { sub(out[c], v[c]) };
                }
                v.zeroize();
            }
        }
        out
    }

    /// Adds the pad and writes the values.
    fn padded(&self, signers: &[u32], chain: &Digest, mut values: Vec<u32>) -> Vec<u8> {
        let mut pad = self.pad(signers, chain, values.len());
        for c in 0..values.len() {
            values[c] = add(values[c], pad[c]);
        }
        pad.zeroize();
        let mut w = Writer::new();
        w.values(&values);
        values.zeroize();
        w.finish()
    }

    /// Round 1 after the test of the set, which round1_among makes: it refuses public data other than its key's, a
    /// request that names another message, and an attempt that it does not hold or has begun.
    fn round1(&mut self, public: &Public, formatted: &[u8], incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::STACK, {
            if !self.key.serves(public) {
                return Err(Abort::Rule);
            }
            let mut r = Reader::new(incoming);
            let (label, group, lane) = read_name(&mut r)?;
            let len = r.number(u32::MAX as usize)?;
            let named = r.bytes(len)?;
            r.end()?;
            if named != formatted {
                return Err(Abort::Message);
            }
            let i = self.at_stage(&label, group, lane, Stage::Held)?;
            let chain = first_link(&label, group, lane, formatted);
            let values = self.attempts[i].share.values[AT_E..AT_E + E_VALUES].to_vec();
            let out = self.padded(&self.attempts[i].share.signers.clone(), &chain, values);
            let a = &mut self.attempts[i];
            a.stage = Stage::First;
            a.mu = hash::mu_internal(&public.stock.tr, formatted);
            a.chain = chain;
            Ok(out)
        })
    }

    /// Round 2: on the claimed E*, the signer fixes w1* and c*, and sends its shares of psi(c*) and psi'(c*).
    pub fn round2(&mut self, public: &Public, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::STACK, {
            if !self.key.serves(public) {
                return Err(Abort::Rule);
            }
            let mut r = Reader::new(incoming);
            let (label, group, lane) = read_name(&mut r)?;
            let e = r.values(E_VALUES)?;
            r.end()?;
            let digits = digits_of(&e);
            let i = self.at_stage(&label, group, lane, Stage::First)?;
            let w1 = w1_of(&self.attempts[i].share.d_low, &digits);
            let (c_tilde, c_hat) = challenge(&self.attempts[i].mu, &w1);
            let chain = next_link(&self.attempts[i].chain, &e);
            let signers = self.attempts[i].share.signers.clone();
            let lambda = weight_of(&signers, crate::hand_off::place_of(&signers, self.key.me as u32));
            let values = responses(public, &self.key, &self.attempts[i].share, lambda, &c_hat);
            let out = self.padded(&signers, &chain, values);
            let a = &mut self.attempts[i];
            a.stage = Stage::Second;
            a.chain = chain;
            a.e = e;
            a.w1 = w1;
            a.c_tilde = c_tilde;
            a.c_hat = c_hat;
            Ok(out)
        })
    }

    /// Round 3: on the claimed psi* and psi'*, the attempt ends. If the test passes on the claims, the signer sends
    /// its share of m under G and its locks; if not, it sends nothing and gives Failed.
    pub fn round3(&mut self, public: &Public, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::STACK, {
            if !self.key.serves(public) {
                return Err(Abort::Rule);
            }
            let mut r = Reader::new(incoming);
            let (label, group, lane) = read_name(&mut r)?;
            let psi = r.values(N1)?;
            let psi2 = r.values(N2)?;
            r.end()?;
            let i = self.at_stage(&label, group, lane, Stage::Second)?;
            let a = self.take_attempt(i).ok_or(Abort::Step)?;
            let passes = test(&a.share.d_low, &a.w1, &psi, &psi2, &public.ct0(&a.c_hat));
            if !passes {
                return Err(Abort::Failed);
            }
            let mut claim = psi.clone();
            claim.extend_from_slice(&psi2);
            let chain = next_link(&a.chain, &claim);
            let signers = a.share.signers.clone();
            let me = self.key.me as u32;
            let at = crate::hand_off::place_of(&signers, me);
            let mut g = draw(&self.key.holders[me as usize], &chain, me);
            // The list has its full width at once, so that it leaves no copy behind as it grows.
            let mut values = Vec::with_capacity(M_VALUES + 11 * signers.len());
            values.extend_from_slice(&a.share.values[AT_M..AT_M + M_VALUES]);
            let mut hide = unlocking(&chain, me, &g);
            for c in 0..M_VALUES {
                values[c] = add(values[c], hide[c]);
            }
            hide.zeroize();
            let mut diff = public.public_part(&a.c_hat);
            let v = vector(&a.e, &psi, &psi2);
            for p in 0..diff.len() {
                diff[p] = diff[p].minus(v[p]);
            }
            let opening = g.plus(inner(&self.key.k, &diff));
            g.zeroize();
            let lambda = weight_of(&signers, at);
            for q in 0..signers.len() {
                let mut lock = F11::at(&a.share.values, AT_TAGS + 11 * q);
                lock = lock.plus(self.sigma_term(signers[q] as usize, &a.c_hat).scale(lambda));
                if q == at {
                    lock = lock.plus(opening);
                }
                lock.push_to(&mut values);
            }
            Ok(self.padded(&signers, &chain, values))
        })
    }

    /// <c, [sigma_i]>: this holder's share of sigma_i against the transform of the challenge.
    fn sigma_term(&self, i: usize, c_hat: &Poly) -> F11 {
        against(&self.key.sigma[i], c_hat)
    }
}

/// This signer's shares of psi(c) = xi + 8 c s1 and of psi'(c) + 16 c t = x + 16 c A s1, with its key share weighted by
/// lambda. The coordinator adds -16 c t.
fn responses(public: &Public, key: &HolderKey, share: &Share, lambda: u32, c_hat: &Poly) -> Vec<u32> {
    let mut s_hat = [[0u32; 256]; 5];
    for i in 0..5 {
        s_hat[i] = poly_of(&key.s1, i);
        for j in 0..256 {
            s_hat[i][j] = mul(s_hat[i][j], lambda);
        }
        ntt(&mut s_hat[i]);
    }
    let mut as_hat = [[0u32; 256]; 6];
    public.stock.a.times_ntt(&s_hat, &mut as_hat);
    let mut out = Vec::with_capacity(N1 + N2);
    for i in 0..5 {
        let mut p = product(c_hat, &s_hat[i]);
        intt(&mut p);
        for j in 0..256 {
            out.push(add(share.values[AT_XI + 256 * i + j], mul(8, p[j])));
        }
        p.zeroize();
    }
    for r in 0..6 {
        let mut p = product(c_hat, &as_hat[r]);
        intt(&mut p);
        for j in 0..256 {
            out.push(add(share.values[AT_X + 256 * r + j], mul(16, p[j])));
        }
        p.zeroize();
    }
    s_hat.zeroize();
    as_hat.zeroize();
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hand_off::pack_digits;
    use crate::key::V_LEN;

    fn small_key(public: &Public, me: usize, pair: &[[[u8; 32]; 3]; 3]) -> HolderKey {
        let sigma = alloc::vec![alloc::vec![F11::ZERO; 256]; 3];
        let holders = pair[me].to_vec();
        HolderKey::new(
            public,
            me,
            alloc::vec![0; N1],
            sigma,
            alloc::vec![F11::ZERO; V_LEN],
            holders,
            alloc::vec![[0; 32]; 3],
        )
        .unwrap()
    }

    #[test]
    fn a_repeated_seed_gives_a_new_nonce() {
        let public = Public::new(&[1; 32], &alloc::vec![5; N2], &[2; 64], [3, 2, 3, 1, 1, 1]).unwrap();
        let pair = [[[7u8; 32]; 3]; 3];
        let mut signer = Signer::new(small_key(&public, 0, &pair));
        let (a, b) = (signer.nonce(&[9; 32]).unwrap(), signer.nonce(&[9; 32]).unwrap());
        assert_ne!(a, b);
        // The twin: another signer with the same private seed and the same first seed gives the first nonce again,
        // so the count is what tells the two apart; one resumed from the stored count goes on from it.
        let mut other = Signer::new(small_key(&public, 0, &pair));
        assert_eq!(other.nonce(&[9; 32]), Ok(a));
        let mut resumed = Signer::resume(small_key(&public, 0, &pair), signer.issued());
        let c = resumed.nonce(&[9; 32]).unwrap();
        assert!(c != a && c != b);
    }

    #[test]
    fn a_lock_seed_follows_from_the_private_seed_the_chain_and_the_signer_alone() {
        let (private, chain) = ([3u8; 32], [9u8; 64]);
        let g = draw(&private, &chain, 2);
        assert_eq!(g, draw(&private, &chain, 2));
        assert_ne!(g, draw(&[4u8; 32], &chain, 2));
        assert_ne!(g, draw(&private, &[8u8; 64], 2));
        assert_ne!(g, draw(&private, &chain, 1));
    }

    #[test]
    fn pads_sum_to_zero_over_the_signers() {
        let t = alloc::vec![5u32; N2];
        let public = Public::new(&[1; 32], &t, &[2; 64], [3, 3, 3, 1, 1, 1]).unwrap();
        let mut pair = [[[0u8; 32]; 3]; 3];
        for i in 0..3 {
            for j in 0..3 {
                pair[i][j] = [(3 * i.min(j) + i.max(j)) as u8; 32];
            }
        }
        let signers = [2u32, 0, 1];
        let mut sum = alloc::vec![0u32; 50];
        let mut first = Vec::new();
        for j in 0..3 {
            let s = Signer::new(small_key(&public, j, &pair));
            let pad = s.pad(&signers, &[9; 64], 50);
            for c in 0..50 {
                sum[c] = add(sum[c], pad[c]);
            }
            if j == 0 {
                first = pad;
            }
        }
        assert_eq!(sum, alloc::vec![0u32; 50]);
        assert_ne!(first, alloc::vec![0u32; 50]);
        // A control: with another chain at one signer the sum is not zero.
        let s = Signer::new(small_key(&public, 0, &pair));
        let other = s.pad(&signers, &[8; 64], 50);
        let mut off = 0;
        for c in 0..50 {
            off += (sub(add(sum[c], other[c]), first[c]) != 0) as usize;
        }
        assert!(off > 45);
    }

    #[test]
    fn digits_pack_and_unpack_and_weights_interpolate() {
        let mut e = alloc::vec![0u32; N2];
        for c in 0..N2 {
            e[c] = (c as u32 * 7) % 16;
        }
        assert_eq!(digits_of(&pack_digits(&e)), e);
        // Bits above the five digits are not read.
        let mut high = pack_digits(&e);
        high[0] += 1 << 20;
        assert_eq!(digits_of(&high), e);
        let signers = [4u32, 0, 7];
        let mut sum = 0;
        for q in 0..3 {
            sum = add(sum, weight_of(&signers, q));
        }
        assert_eq!(sum, 1, "the weights at 0 of a constant sum to it");
        // f(x) = x: the weights give f(0) = 0.
        let mut at_zero = 0;
        for q in 0..3 {
            at_zero = add(at_zero, mul(weight_of(&signers, q), signers[q] + 1));
        }
        assert_eq!(at_zero, 0);
    }
}
