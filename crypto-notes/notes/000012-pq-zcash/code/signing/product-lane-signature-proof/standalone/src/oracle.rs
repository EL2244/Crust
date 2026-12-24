//! The hash H, its tweaks, and the transcript.
use crate::field::F;
use crate::ring::{self, E, Q};
pub use prover::hash::Dg;
use prover::hash::{bcast, compress16, h, tw16, V};
use std::arch::x86_64::*;
use std::cell::Cell;
use std::collections::HashMap;
use tiny_keccak::Xof;

#[derive(Clone, Copy)]
pub enum Kind { Transcript = 0, Leaf = 1, Node = 2, Roots = 3 }
/// 1 | kind (2 bits) | shape number (5) | index (22) | nonce (28) | counter (6). No circuit uses a tweak with the top bit set.
pub const fn tweak(kind: Kind, shape: u64, index: u64) -> u64 { 1 << 63 | (kind as u64) << 61 | shape << 56 | index << 34 }
pub const NONCE_CAP: u64 = 1 << 28;

/// H, with the entries that a simulator has overwritten, and a count of calls.
#[derive(Default)]
pub struct Oracle { pub programmed: HashMap<(u64, Dg, [u64; 8]), Dg>, pub calls: Cell<usize> }
impl Oracle {
    pub fn h(&self, t: u64, k: &Dg, m: &[u64; 8]) -> Dg {
        self.calls.set(self.calls.get() + 1);
        if self.programmed.is_empty() { h(t, k, m) } else { self.programmed.get(&(t, *k, *m)).copied().unwrap_or_else(|| h(t, k, m)) }
    }
}

/// Why a run gives no proof, or why a proof is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Reject { Encoding, CheckBits, InnerProduct, Root, Pin, Fold, NotGood, Witness }

/// A source of random words: the system's generator, or a PRF's output.
pub struct Coins(Box<dyn FnMut(&mut [u8])>);
impl Coins {
    pub fn system() -> Coins { let mut f = std::fs::File::open("/dev/urandom").unwrap(); Coins(Box::new(move |b| std::io::Read::read_exact(&mut f, b).unwrap())) }
    pub fn xof(mut x: impl Xof + 'static) -> Coins { Coins(Box::new(move |b| x.squeeze(b))) }
    pub fn words(&mut self, n: usize) -> Vec<u64> { let mut b = vec![0; 8 * n]; (self.0)(&mut b); words(&b) }
    /// A uniform element of E, by rejection from 23-bit strings.
    pub fn e(&mut self) -> E { E(std::array::from_fn(|_| loop { let mut b = [0; 4]; (self.0)(&mut b[..3]); let x = u32::from_le_bytes(b) & 0x7fffff; if x < Q { break x; } })) }
}
pub fn words(b: &[u8]) -> Vec<u64> { b.chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect() }
pub fn bytes(w: &[u64]) -> Vec<u8> { w.iter().flat_map(|x| x.to_le_bytes()).collect() }

#[derive(Clone, Copy)]
pub enum Nonce { SecondLeast, LeastPlusOne }
/// Where the messages come from. The simulator's are uniform.
pub enum Source<'a> { Prover, Proof(&'a [u8]), Simulator(Coins) }

pub struct Channel<'a> {
    pub source: Source<'a>,
    pub oracle: &'a Oracle,
    /// The proof so far.
    pub proof: Vec<u8>,
    /// In a test that reads a proof with a prover beside it: the number of messages on which the two differ.
    pub mismatches: usize,
    /// For tests: the call of the transcript at which another nonce rule is used.
    pub nonce_fault: Option<(u64, Nonce)>,
    pub nonces: (usize, usize),
    shape: u64, key: Dg, index: u64, pending: Vec<u64>,
}
/// The outputs of a round's last call. Word 3 holds the check bits if the round has any, and the challenge is cut from the other words.
pub struct Challenge<'a> { oracle: &'a Oracle, t: u64, key: Dg, m: [u64; 8], out: Vec<u64>, counter: u64 }
impl Challenge<'_> {
    pub fn word(&mut self) -> u64 {
        if self.out.is_empty() { self.counter += 1; assert!(self.counter < 64); self.out = self.oracle.h(self.t | self.counter, &self.key, &self.m).to_vec(); }
        self.out.remove(0)
    }
    pub fn f(&mut self) -> F { F([self.word(), self.word()]) }
    pub fn fs(&mut self, n: usize) -> Vec<F> { (0..n).map(|_| self.f()).collect() }
    pub fn e64(&mut self) -> E { E(std::array::from_fn(|_| (self.word() % Q as u64) as u32)) }
    /// n strings of b bits each, from consecutive bits of whole words.
    pub fn strings(&mut self, n: usize, b: usize) -> Vec<u64> {
        let w: Vec<u64> = (0..(n * b).div_ceil(64)).map(|_| self.word()).chain([0]).collect();
        (0..n).map(|i| ((w[i * b / 64] as u128 | (w[i * b / 64 + 1] as u128) << 64) >> (i * b % 64)) as u64 & ((1 << b) - 1)).collect()
    }
    pub fn e42(&mut self) -> E { let s = self.strings(6, 42); E(std::array::from_fn(|i| (s[i] % Q as u64) as u32)) }
}

impl<'a> Channel<'a> {
    pub fn new(source: Source<'a>, oracle: &'a Oracle, shape: u64, sid: &Dg) -> Self {
        Channel { source, oracle, proof: vec![], mismatches: 0, nonce_fault: None, nonces: (0, 0), shape, key: *sid, index: 0, pending: vec![] }
    }
    /// Words that both parties know.
    pub fn absorb(&mut self, w: &[u64]) { self.pending.extend(w); }
    fn take(&mut self, n: usize) -> Result<&'a [u8], Reject> {
        let Source::Proof(p) = &mut self.source else { unreachable!() };
        let (a, b) = p.split_at_checked(n).ok_or(Reject::Encoding)?; *p = b; Ok(a)
    }
    /// Words of the proof that the transcript does not absorb. The sender offers them, or else the source supplies them.
    pub fn opened(&mut self, n: usize, offer: Option<Vec<u64>>) -> Result<Vec<u64>, Reject> {
        let w = match (&mut self.source, offer) {
            (Source::Proof(_), offer) => { let w = words(self.take(8 * n)?); self.mismatches += offer.is_some_and(|o| o != w) as usize; w }
            (Source::Simulator(c), None) => c.words(n),
            (_, offer) => offer.unwrap(),
        };
        assert_eq!(w.len(), n);
        self.proof.extend(bytes(&w));
        Ok(w)
    }
    pub fn send(&mut self, n: usize, offer: Option<Vec<u64>>) -> Result<Vec<u64>, Reject> { let w = self.opened(n, offer)?; self.absorb(&w); Ok(w) }
    pub fn send_f(&mut self, n: usize, offer: Option<Vec<F>>) -> Result<Vec<F>, Reject> {
        Ok(self.send(2 * n, offer.map(|v| v.iter().flat_map(|x| x.0).collect()))?.chunks(2).map(|c| F([c[0], c[1]])).collect())
    }
    pub fn send_e(&mut self, offer: Option<[E; 2]>) -> Result<[E; 2], Reject> {
        let offer = if let Source::Simulator(c) = &mut self.source { Some([c.e(), c.e()]) } else { offer };
        ring::unpack(&self.send(5, offer.map(|e| ring::pack(&e).to_vec()))?).ok_or(Reject::Encoding)
    }
    /// Ends a round: absorbs its messages at eight words to a call, and puts the nonce in the last call's tweak.
    pub fn challenge(&mut self, grind: u32) -> Result<Challenge<'a>, Reject> {
        let mut p = std::mem::take(&mut self.pending);
        p.resize(p.len().max(1).next_multiple_of(8), 0);
        let (mut t, mut m) = (0, [0; 8]);
        for (i, block) in p.chunks(8).enumerate() {
            if i > 0 { self.key = self.oracle.h(t, &self.key, &m); }
            (t, m) = (tweak(Kind::Transcript, self.shape, self.index), block.try_into().unwrap());
            self.index += 1;
        }
        if grind > 0 { t |= self.nonce(t, &m, grind)? << 6; }
        let key = self.key;
        self.key = self.oracle.h(t, &key, &m);
        if matches!(self.source, Source::Proof(_)) && self.key[3] & ((1 << grind) - 1) != 0 { return Err(Reject::CheckBits); }
        Ok(Challenge { oracle: self.oracle, t, key, m, out: self.key[..if grind > 0 { 3 } else { 4 }].to_vec(), counter: 0 })
    }
    /// A nonce is sent at seven bits to a byte, in the fewest bytes.
    fn nonce(&mut self, t: u64, m: &[u64; 8], grind: u32) -> Result<u64, Reject> {
        let n = if let Source::Proof(_) = self.source {
            let (mut n, mut s) = (0, 0);
            loop { let b = self.take(1)?[0] as u64; n |= (b & 127) << s; if b < 128 { if b == 0 && s > 0 { return Err(Reject::Encoding); } break n; } s += 7; if s == 28 { return Err(Reject::Encoding); } }
        } else {
            let n = least_nonce(t, &self.key, m, grind, 0).ok_or(Reject::NotGood)?;
            match self.nonce_fault {
                Some((i, Nonce::SecondLeast)) if i == self.index => least_nonce(t, &self.key, m, grind, n + 1).ok_or(Reject::NotGood)?,
                Some((i, Nonce::LeastPlusOne)) if i == self.index => n + 1,
                _ => n,
            }
        };
        let (mut x, start) = (n, self.proof.len());
        while x >= 128 { self.proof.push(x as u8 | 128); x >>= 7; }
        self.proof.push(x as u8);
        self.nonces = (self.nonces.0 + 1, self.nonces.1 + self.proof.len() - start);
        Ok(n)
    }
    pub fn finish(&self) -> Result<(), Reject> { match self.source { Source::Proof(p) if !p.is_empty() => Err(Reject::Encoding), _ => Ok(()) } }
}
fn least_nonce(t: u64, k: &Dg, m: &[u64; 8], grind: u32, from: u64) -> Option<u64> { unsafe {
    let (k, m) = (bcast(k), std::mem::transmute::<_, [i32; 16]>(*m).map(|x| _mm512_set1_epi32(x)));
    let step: V = _mm512_slli_epi32(tw16(0).0, 6);
    (from / 16 * 16..NONCE_CAP).step_by(16).find_map(|n| {
        let t = t | n << 6;
        let o = compress16(&k, &m, _mm512_add_epi32(_mm512_set1_epi32(t as i32), step), _mm512_set1_epi32((t >> 32) as i32));
        let z = _mm512_testn_epi32_mask(o[6], _mm512_set1_epi32((1 << grind) - 1)) & (!0u16 << (from.max(n) - n));
        (z != 0).then(|| n + z.trailing_zeros() as u64)
    })
} }
