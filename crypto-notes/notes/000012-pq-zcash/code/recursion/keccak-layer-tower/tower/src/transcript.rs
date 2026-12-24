//! The challenge hash rho in use: the transcript of a layer (Section E), the coding of its nonces, and the nonce chain (Section H).
//! The first byte of every input names its domain. Leaves and nodes of the last layer have 1 to 4.
use crate::{
    bits::{BitReader, BitWriter},
    sha::{sha256, Digest, Midstate},
    stream::Stream,
};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

const CHAIN: u8 = 16;
const EXP: u8 = 17;
const INIT: u8 = 18;
const KEY: u8 = 19;
const LINK: u8 = 20;
const MASK: u8 = 21;
const AIM: u8 = 22;
pub const SAMPLE: u8 = 23;
const LAST: u8 = 24;

/// nonces tried by the prover and by the verifier, and bits spent on nonces and on the last layer's paths, for the reports
pub static GROUND: AtomicU64 = AtomicU64::new(0);
pub static NONCE_BITS: AtomicU64 = AtomicU64::new(0);
pub static PATH_BITS: AtomicU64 = AtomicU64::new(0);
pub static SEARCHED: AtomicU64 = AtomicU64::new(0);

pub fn key(id: &Digest, x: &[u8]) -> Digest {
    sha256(&[&[KEY][..], id, x].concat())
}
fn blocks(parts: &[&[u8]]) -> Midstate {
    let mut b = parts.concat();
    b.resize(b.len().next_multiple_of(64), 0);
    Midstate::new(&b)
}
/// a round ground by g bits passes if the 64 tested bits of its answer are below this
pub fn bound(g: f64) -> u64 {
    (64.0 - g).exp2().floor() as u64
}

/// A round is ground by g bits. The verifier searches for the low 'search' bits of its nonce, and the rest is sent in a Rice code.
#[derive(Clone, Copy, Debug)]
pub struct Grind {
    pub g: f64,
    pub search: u32,
    pub rice: Option<u32>,
}
impl Grind {
    fn rice(&self) -> u32 {
        self.rice.unwrap_or((self.g.floor() as u32).saturating_sub(self.search))
    }
    fn none(&self) -> bool {
        self.g <= 0.0
    }
}

pub struct Transcript {
    pub layer: u8,
    pub domain: u8,
    pub round: u8,
    pub cv: Digest,
}
impl Transcript {
    pub fn new(layer: u8, id: &Digest, statement: &[u8], equations: &[u8]) -> Transcript {
        let n = (statement.len() as u64).to_le_bytes();
        Transcript { layer, domain: CHAIN, round: 0, cv: sha256(&[&[INIT, layer][..], id, &n, statement, equations].concat()) }
    }
    /// for the last round of a seeded layer
    pub fn last(layer: u8) -> Transcript {
        Transcript { layer, domain: LAST, round: 254, cv: [0; 32] }
    }
    /// In the last round of a seeded layer, the challenge comes from later blocks of the answer that is tested.
    fn stream(&self, mu: &[u8], nu: u64, cv: &Digest) -> Stream {
        match self.domain {
            LAST => Stream::new(&[&[LAST, self.layer, 0][..], mu, &nu.to_le_bytes()].concat()),
            _ => Stream::new(&[&[EXP, self.layer, self.round][..], cv].concat()),
        }
    }
    fn step(
        &mut self,
        mu: &[u8],
        g: Grind,
        from: u64,
        to: u64,
        prover: bool,
        accept: impl Fn(Stream) -> bool + Sync,
    ) -> Option<(u64, Stream)> {
        self.round += 1;
        let mid = blocks(&[&[self.domain, self.layer, self.round], &self.cv, mu]);
        let (nu, cv) = if g.none() {
            let cv = mid.at(0);
            (0, accept(self.stream(mu, 0, &cv)).then_some(cv)?)
        } else {
            mid.search(0, bound(g.g), from, to, prover, |nu, cv| accept(self.stream(mu, nu, cv)))?
        };
        (if prover { &GROUND } else { &SEARCHED }).fetch_add(nu - from + 1, Relaxed);
        self.cv = cv;
        Some((nu, self.stream(mu, nu, &cv)))
    }
    /// the first nonce that passes and whose challenge is accepted; its upper bits go to the wire
    pub fn prove(&mut self, mu: &[u8], g: Grind, wire: &mut BitWriter, accept: impl Fn(Stream) -> bool + Sync) -> (u64, Stream) {
        let (nu, c) = self.step(mu, g, 0, 1 << 44, true, accept).expect("the search for a nonce failed");
        let at = wire.len;
        if !g.none() {
            wire.put_rice(nu >> g.search, g.rice());
        }
        NONCE_BITS.fetch_add((wire.len - at) as u64, Relaxed);
        (nu, c)
    }
    pub fn verify(&mut self, mu: &[u8], g: Grind, wire: &mut BitReader, accept: impl Fn(Stream) -> bool + Sync) -> Option<(u64, Stream)> {
        let hi = if g.none() { 0 } else { wire.get_rice(g.rice(), 200)? };
        self.step(mu, g, hi << g.search, (hi + 1) << g.search, false, accept)
    }
}

/// The nonce chain. The sets that z and nu range over have 9 * 2^j values, and a state is a number below 9 * 2^bits.
pub struct Chain {
    layer: u8,
    bits: u32,
    t: Digest,
    i: u8,
    state: u128,
    counters: Vec<u8>,
}
fn exponent(g: f64) -> u32 {
    (g - 9f64.log2() - 1e-9).ceil().max(0.0) as u32
}
impl Chain {
    pub fn bits_ground(g: f64) -> f64 {
        9f64.log2() + exponent(g) as f64
    }
    /// a state has b = log2 9 + bits >= 2g + 42 bits, for g = bits_ground of the largest entry
    pub fn state_bits(gs: &[f64]) -> u32 {
        2 * gs.iter().map(|g| exponent(*g)).max().unwrap() + 46
    }
    pub fn new(tr: &Transcript, gs: &[f64]) -> Chain {
        assert!(gs.len() <= 200);
        Chain { layer: tr.layer, bits: Self::state_bits(gs), t: tr.cv, i: 0, state: 0, counters: vec![] }
    }
    fn link(&self, i: u8, t: &Digest, m: &[u8], c: u8) -> Digest {
        sha256(&[&[LINK, self.layer, i, c][..], t, m].concat())
    }
    fn mask(&self, i: u8, t: &Digest, z: u128, j: u32) -> u128 {
        let d = sha256(&[&[MASK, self.layer, i][..], t, &z.to_le_bytes()].concat());
        u128::from_le_bytes(d[..16].try_into().unwrap()) & (1 << (self.bits - j)) - 1
    }
    fn aim(&self, i: u8, t: &Digest, y: u128) -> Midstate {
        blocks(&[&[AIM, self.layer, i], t, &y.to_le_bytes()])
    }
    /// the later blocks of the answer
    fn stream(&self, i: u8, t: &Digest, y: u128, nu: u64) -> Stream {
        Stream::new(&[&[AIM, self.layer, i][..], t, &y.to_le_bytes(), &nu.to_le_bytes(), &[1]].concat())
    }
    pub fn prove(&mut self, m: &[u8], g: f64) -> Stream {
        self.i += 1;
        let (j, i) = (exponent(g), self.i);
        let size = 9u64 << j;
        let (width, y, z) = (u64::MAX / size, self.state / size as u128, self.state % size as u128);
        for c in 0..64 {
            let t = self.link(i, &self.t, m, c);
            let y = y ^ self.mask(i, &t, z, j);
            let r = self.aim(i, &t, y).search(z as u64 * width, width, 0, size, true, |_, _| true);
            GROUND.fetch_add(r.map_or(size, |r| r.0 + 1), Relaxed);
            if let Some((nu, _)) = r {
                self.counters.push(c);
                (self.t, self.state) = (t, y * size as u128 + nu as u128);
                return self.stream(i, &t, y, nu);
            }
        }
        panic!("the chain's counter overflowed")
    }
    /// writes the counters and the state, and returns to the ordinary transcript
    pub fn close(self, tr: &mut Transcript, wire: &mut BitWriter) -> Vec<u8> {
        let at = wire.len;
        for c in &self.counters {
            wire.put_rice(*c as u64, 0);
        }
        wire.put(self.state, self.bits + 4);
        NONCE_BITS.fetch_add((wire.len - at) as u64, Relaxed);
        (tr.cv, tr.round) = (self.t, tr.round + self.i);
        self.state.to_le_bytes().to_vec()
    }
    /// all the challenges, and the state that the next round absorbs
    pub fn verify(self, tr: &mut Transcript, msgs: &[Vec<u8>], gs: &[f64], wire: &mut BitReader) -> Option<(Vec<Stream>, Vec<u8>)> {
        let mut ts = vec![self.t];
        for (i, m) in msgs.iter().enumerate() {
            let c = wire.get_rice(0, 63)? as u8;
            ts.push(self.link(i as u8 + 1, &ts[i], m, c));
        }
        let last = wire.get(self.bits + 4)?;
        if last >= 9 << self.bits {
            return None;
        }
        let (mut state, mut out) = (last, vec![]);
        for i in (1..=msgs.len()).rev() {
            let j = exponent(gs[i - 1]);
            let size = 9u64 << j;
            let (y, nu, t) = (state / size as u128, (state % size as u128) as u64, &ts[i]);
            let d = self.aim(i as u8, t, y).at(nu);
            let z = crate::sha::test(&d) / (u64::MAX / size);
            if z >= size {
                return None;
            }
            out.push(self.stream(i as u8, t, y, nu));
            state = (y ^ self.mask(i as u8, t, z as u128, j)) * size as u128 + z as u128;
        }
        out.reverse();
        (tr.cv, tr.round) = (ts[msgs.len()], tr.round + msgs.len() as u8);
        (state == 0).then(|| (out, last.to_le_bytes().to_vec()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    /// a prover who skips the work is refused
    #[test]
    fn grinding_is_checked() {
        let (new, g) = (|| Transcript::new(0, &[1; 32], &[2], &[]), |g| Grind { g, search: 0, rice: Some(20) });
        for (ground, ok) in [(16.5, true), (1e-6, false)] {
            let mut w = BitWriter::default();
            new().prove(&[3], g(ground), &mut w, |_| true);
            assert_eq!(new().verify(&[3], g(16.5), &mut BitReader::new(&w.bytes), |_| true).is_some(), ok);
        }
        let (gs, msgs) = ([9.0, 4.0, 12.0], [vec![1], vec![2], vec![3]]);
        for start in [0, 1, 1 << 40] {
            let (mut c, mut w) = (Chain::new(&new(), &gs), BitWriter::default());
            c.state = start;
            let sent: Vec<u64> = msgs.iter().zip(gs).map(|(m, g)| c.prove(m, g).u64()).collect();
            c.close(&mut new(), &mut w);
            let got = Chain::new(&new(), &gs).verify(&mut new(), &msgs, &gs, &mut BitReader::new(&w.bytes));
            assert_eq!(got.map(|x| x.0.into_iter().map(|mut s| s.u64()).collect()), (start == 0).then_some(sent));
        }
    }
}
