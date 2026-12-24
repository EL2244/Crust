//! Keys near one ML-DSA-65 key, and a search for two of them with one address.
//!
//! Key x differs from the base key in the two low bits of each of the last 32 coefficients of t1, by the bits of x.
//! The holder of s1 signs under each of them, since hints absorb the change. These bits lie in the last block that
//! SHAKE256 absorbs for tr, so a trial costs one permutation.
use aggregate_hash::keccak::{f1600, f1600_head};
use mldsa::Set::MlDsa65;
use mldsa::ring::{Matrix, Poly, add_assign, multiply_out, ntt};
use std::collections::HashMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

pub const PK: usize = 1952;
pub const SIG: usize = 3309;
/// Bytes that SHAKE256 absorbs with one permutation, and the bytes of a key before its last block.
const RATE: usize = 136;
const HEAD: usize = PK / RATE * RATE;

/// The address of a key: the first 8 bytes of tr.
pub fn address(pk: &[u8]) -> u64 {
    u64::from_le_bytes(mldsa::hash::tr(pk)[..8].try_into().unwrap())
}
/// The exclusive or of the last 40 bytes of key x and of the base key: two bits of x for each field of ten bits.
#[inline(always)]
fn spread(x: u64) -> [u64; 5] {
    let mut words = [0; 5];
    for j in 0..32 {
        words[10 * j / 64] |= (x >> (2 * j) & 3) << (10 * j % 64)
    }
    words
}

pub struct Near {
    base: [u8; PK],
    matrix: Box<Matrix>,
    /// s1, transformed.
    s1: Vec<Poly>,
    /// The state of SHAKE256 before its last permutation on the base key.
    last: [u64; 25],
}
impl Near {
    pub fn new(seed: &[u8; 32]) -> Self {
        let (mut base, mut sk) = ([0; PK], vec![0; MlDsa65.sk_len()]);
        assert!(mldsa::sign::keygen(MlDsa65, seed, &mut base, &mut sk));
        let parts = mldsa::encode::sk_decode(MlDsa65, &sk);
        let mut s1 = parts.s1[..5].to_vec();
        s1.iter_mut().for_each(ntt);
        let mut padded = base.to_vec();
        padded.resize(HEAD + RATE, 0);
        padded[PK] ^= 0x1f;
        padded[HEAD + RATE - 1] ^= 0x80;
        let mut last = [0; 25];
        for (n, block) in padded.chunks(RATE).enumerate() {
            if n > 0 {
                f1600(&mut last)
            }
            for (lane, word) in last.iter_mut().zip(block.as_chunks::<8>().0) {
                *lane ^= u64::from_le_bytes(*word)
            }
        }
        Self { base, matrix: Box::new(mldsa::sample::expand_a(MlDsa65, &parts.rho)), s1, last }
    }
    pub fn key(&self, x: u64) -> [u8; PK] {
        let mut pk = self.base;
        let change = spread(x).map(u64::to_le_bytes);
        pk[PK - 40..].iter_mut().zip(change.as_flattened()).for_each(|(a, b)| *a ^= b);
        pk
    }
    /// A signature under key x, from s1 alone. The hints come from the public key. The masks come from mu, so each
    /// signature shows s1, and these keys serve tests alone.
    pub fn sign(&self, x: u64, ctx: &[u8], message: &[u8]) -> [u8; SIG] {
        let pk = self.key(x);
        let public = mldsa::verify::PublicKey::expand(MlDsa65, &pk).unwrap();
        let mu = mldsa::hash::mu(&mldsa::hash::tr(&pk), ctx, message).unwrap();
        let mut sig = [0; SIG];
        for attempt in 0..10_000 {
            let (mut z, mut w) = ([[0; 256]; 5], [[0; 256]; 6]);
            mldsa::sample::expand_mask(MlDsa65, &mu, 5 * attempt, &mut z);
            self.matrix.times(&z, &mut w);
            let w1 = w.map(|r| mldsa::round::high_bits(MlDsa65, &r));
            let c_tilde = mldsa::hash::commitment_hash(MlDsa65, &mu, &w1);
            let mut c = mldsa::sample::challenge(MlDsa65, &c_tilde);
            ntt(&mut c);
            z.iter_mut().zip(&self.s1).for_each(|(z, s)| add_assign(z, &multiply_out(&c, s)));
            if public.assemble(&c_tilde, &z, &w1, &mut sig) {
                return sig;
            }
        }
        panic!("no attempt passed")
    }
    /// The address of key x under a mask, by one permutation.
    fn step(&self, x: u64, mask: u64) -> u64 {
        let mut state = self.last;
        state[1..6].iter_mut().zip(spread(x)).for_each(|(lane, change)| *lane ^= change);
        f1600_head::<u64, 1>(state)[0] & mask
    }

    /// The least key whose address equals the target under a mask.
    pub fn hit(&self, target: u64, mask: u64) -> u64 {
        (0..).find(|&x| self.step(x, mask) == target & mask).unwrap()
    }

    /// Two keys whose addresses agree in the low 'bits' bits, and the count of calls, by the method of van Oorschot
    /// and Wiener. Trail i starts at key i and walks from a key to the key that its address numbers, up to a number
    /// that ends in zeros. Two trails with one end hold a pair. The count takes the trails up to the later of these
    /// two and the walk to the pair, so the result does not depend on the threads.
    pub fn search(&self, bits: u32, threads: usize) -> (u64, u64, u64) {
        let (mask, zeros) = (u64::MAX >> (64 - bits), (1u64 << (bits / 2).saturating_sub(14)) - 1);
        let (mut ends, mut calls) = (HashMap::new(), 0);
        for round in 0.. {
            for (start, end, len) in self.trails(round * ROUND, mask, zeros, threads) {
                calls += len;
                let Some(end) = end else { continue };
                if let Some(other) = ends.insert(end, (start, len))
                    && let Some((a, b, more)) = self.meet(other, (start, len), mask)
                {
                    return (a, b, calls + more);
                }
            }
        }
        unreachable!()
    }
    /// Start, end and length of ROUND trails, by their start. A trail of 32 times the mean length is given up.
    fn trails(&self, first: u64, mask: u64, zeros: u64, threads: usize) -> Vec<(u64, Option<u64>, u64)> {
        let (next, done) = (AtomicU64::new(first), Mutex::new(Vec::new()));
        let trail = |start: u64| {
            let (mut at, mut len) = (self.step(start, mask), 1);
            while at & zeros != 0 && len <= 32 * (zeros + 1) {
                (at, len) = (self.step(at, mask), len + 1)
            }
            (start, (at & zeros == 0).then_some(at), len)
        };
        let walk = || {
            while let Some(start) = Some(next.fetch_add(1, Relaxed)).filter(|&s| s < first + ROUND) {
                let found = trail(start);
                done.lock().unwrap().push(found)
            }
        };
        std::thread::scope(|s| (0..threads).for_each(|_| drop(s.spawn(walk))));
        let mut done = done.into_inner().unwrap();
        done.sort();
        done
    }
    /// The two keys at which two trails with one end meet. None if one trail lies on the other.
    fn meet(&self, x: (u64, u64), y: (u64, u64), mask: u64) -> Option<(u64, u64, u64)> {
        let ((mut a, long), (mut b, short)) = if x.1 >= y.1 { (x, y) } else { (y, x) };
        (short..long).for_each(|_| a = self.step(a, mask));
        let mut calls = long - short;
        while a != b {
            let next = (self.step(a, mask), self.step(b, mask));
            calls += 2;
            if next.0 == next.1 {
                return Some((a, b, calls));
            }
            (a, b) = next
        }
        None
    }
}
const ROUND: u64 = 1024;

/// The keys of data/callers-address.txt.
pub fn stored() -> (Near, [u64; 2]) {
    let line = include_str!("../../data/callers-address.txt").lines().nth(1).unwrap();
    let (a, b) = line.split_once(' ').unwrap();
    (Near::new(&[7; 32]), [a, b].map(|x| u64::from_str_radix(x, 16).unwrap()))
}
