//! The seal's hash G = SHA-256(tag || data), and the checker's side of the transcript (F.1, rules f1 to f4 of F.2).
use crate::field::K;
use sha2::{Digest, Sha256};

pub const TAG: usize = 704;
pub type Hash = [u8; 32];
#[derive(Clone, Copy, PartialEq)]
pub enum Kind {
    Column = 0,
    Node = 1,
    Absorb = 2,
    Squeeze = 3,
    Text = 4,
}

/// The fields of a tag other than kind, level and salt.
#[derive(Clone, PartialEq, Debug, Default)]
pub struct Head {
    pub reg: Hash,
    /// of the programs with their constants, the matrices and the region
    pub programs: Hash,
    pub numbers: Vec<u32>,
    pub net: u8,
    pub branch: u32,
}

const NAME: &[u8; 28] = b"pq shielded test layer seal\0";
/// Four zero bytes, name, reg, programs, 128 numbers, kind, level, network, branch and salt.
pub fn tag(h: &Head, kind: Kind, level: usize, salt: &Hash) -> [u8; TAG] {
    let mut t = [0; TAG];
    t[4..32].copy_from_slice(NAME);
    t[608..612].copy_from_slice(&[kind as u8, level as u8, h.net, 0]);
    if kind == Kind::Squeeze || kind == Kind::Text {
        t[609] = 0;
        return t;
    }
    t[32..64].copy_from_slice(&h.reg);
    t[64..96].copy_from_slice(&h.programs);
    assert!(h.numbers.len() <= 128);
    for (o, x) in t[96..608].chunks_mut(4).zip(&h.numbers) {
        o.copy_from_slice(&x.to_le_bytes());
    }
    t[612..616].copy_from_slice(&h.branch.to_le_bytes());
    t[640..672].copy_from_slice(salt);
    t
}
/// A digest of a description (programs, matrices, formats), under a tag of its own.
pub fn text(net: u8, what: &str, data: &[u8]) -> Hash {
    let t = tag(&Head { net, ..Default::default() }, Kind::Text, 0, &[0; 32]);
    Sha256::new()
        .chain_update(t)
        .chain_update([what.len() as u8])
        .chain_update(what)
        .chain_update(data)
        .finalize()
        .into()
}

/// The states after the tags of one seal.
pub struct Oracle {
    pub tags: Vec<[u8; TAG]>,
    state: Vec<Sha256>,
}
impl Oracle {
    pub fn new(h: &Head, salt: &Hash) -> Oracle {
        let kinds = [Kind::Column, Kind::Node, Kind::Absorb, Kind::Squeeze];
        let tags: Vec<_> = (0..32).map(|i| tag(h, kinds[i / 8], i % 8, salt)).collect();
        Oracle { state: tags.iter().map(|t| Sha256::new().chain_update(t)).collect(), tags }
    }
    fn start(&self, k: Kind, level: usize) -> Sha256 {
        self.state[8 * k as usize + level].clone()
    }
    fn labeled(&self, k: Kind, data: &[&[u8]], level: usize, height: usize, index: u64) -> Hash {
        let mut h = self.start(k, level);
        for d in data {
            h.update(d);
        }
        h.chain_update(index.to_le_bytes())
            .chain_update((level as u32).to_le_bytes())
            .chain_update((height as u32).to_le_bytes())
            .finalize()
            .into()
    }
    pub fn column(&self, level: usize, index: u64, data: &[u8]) -> Hash {
        self.labeled(Kind::Column, &[data], level, 0, index)
    }
    pub fn node(&self, level: usize, height: usize, index: u64, l: &Hash, r: &Hash) -> Hash {
        self.labeled(Kind::Node, &[l, r], level, height, index)
    }
    fn squeeze(&self, st: &Hash, nonce: u32, round: u32, j: u32) -> Hash {
        self.start(Kind::Squeeze, 0)
            .chain_update(st)
            .chain_update((nonce as u64).to_le_bytes())
            .chain_update(round.to_le_bytes())
            .chain_update(j.to_le_bytes())
            .finalize()
            .into()
    }
}

/// Messages and challenges, the same for both parties.
pub trait Channel {
    /// Absorb public bytes that are not sent.
    fn public(&mut self, b: &[u8]);
    /// The sealer sends b; the checker overwrites it with what it reads.
    fn message(&mut self, b: &mut [u8]);
    /// n challenges after a round of the given degree in bits, ground by that many bits and the margin; None for no grinding.
    fn draw(&mut self, bits: Option<u32>, n: usize) -> Vec<K>;
    fn coin(&mut self, bits: u32) -> K {
        self.draw(Some(bits), 1)[0]
    }
    fn send(&mut self, v: &mut [K]) {
        self.message(unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u8, 16 * v.len()) })
    }
    fn words(&mut self, v: &mut [u64]) {
        self.message(unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u8, 8 * v.len()) })
    }
}

/// The checker's transcript. ok turns false on a short proof or a failed grinding test.
#[derive(Clone)]
pub struct Reader<'a> {
    pub g: &'a Oracle,
    p: &'a [u8],
    at: usize,
    pending: Vec<u8>,
    st: Hash,
    round: u32,
    margin: u32,
    pub tail: bool,
    pub ok: bool,
}
impl<'a> Reader<'a> {
    pub fn new(g: &'a Oracle, p: &'a [u8], margin: u32) -> Reader<'a> {
        Reader { g, p, at: 0, pending: vec![], st: [0; 32], round: 0, margin, tail: false, ok: true }
    }
    /// Bytes that a digest already binds.
    pub fn raw(&mut self, n: usize) -> &'a [u8] {
        static ZERO: [u8; 4096] = [0; 4096];
        if self.at + n > self.p.len() {
            self.ok = false;
            return &ZERO[..n.min(4096)];
        }
        self.at += n;
        &self.p[self.at - n..self.at]
    }
    pub fn read(&mut self, n: usize) -> Vec<K> {
        let mut v = vec![K::ZERO; n];
        self.send(&mut v);
        v
    }
    pub fn done(&self) -> bool {
        self.at == self.p.len()
    }
    /// A round ground by exactly g bits.
    pub fn draw_exact(&mut self, g: u32, n: usize) -> Vec<K> {
        self.round += 1;
        let mut h = self
            .g
            .start(Kind::Absorb, 0)
            .chain_update((self.pending.len() as u32).to_le_bytes())
            .chain_update(self.round.to_le_bytes());
        if self.round > 1 {
            h.update(self.st);
        }
        let st: Hash = h.chain_update(&self.pending).finalize().into();
        self.pending.clear();
        let passes = |b: &Hash| u32::from_le_bytes(b[..4].try_into().unwrap()) & ((1u64 << g) - 1) as u32 == 0;
        let mut nonce = 0;
        if g > 0 && self.tail {
            while nonce < 1 << (g + 7) && !passes(&self.g.squeeze(&st, nonce, self.round, 0)) {
                nonce += 1;
            }
        } else if g > 0 {
            let w = if g <= 10 {
                2
            } else if g <= 18 {
                3
            } else {
                4
            };
            nonce = self.raw(w).iter().rev().fold(0, |s, b| s << 8 | *b as u32);
        }
        let first = self.g.squeeze(&st, nonce, self.round, 0);
        self.ok &= base::need("seal.grind", passes(&first));
        self.st = self.g.squeeze(&st, nonce, self.round, 1);
        let k = |b: &[u8]| K(u128::from_le_bytes(b.try_into().unwrap()));
        let mut o = vec![k(&first[16..])];
        for j in 2..2 + (n as u32) / 2 {
            let b = self.g.squeeze(&st, nonce, self.round, j);
            o.extend([k(&b[..16]), k(&b[16..])]);
        }
        o.truncate(n);
        o
    }
}
impl Channel for Reader<'_> {
    fn public(&mut self, b: &[u8]) {
        self.pending.extend_from_slice(b);
    }
    fn message(&mut self, b: &mut [u8]) {
        if self.at + b.len() > self.p.len() {
            self.ok = false;
            b.fill(0);
            return;
        }
        b.copy_from_slice(&self.p[self.at..self.at + b.len()]);
        self.at += b.len();
        self.pending.extend_from_slice(b);
    }
    fn draw(&mut self, bits: Option<u32>, n: usize) -> Vec<K> {
        self.draw_exact(bits.map_or(0, |b| b + self.margin), n)
    }
}

/// n quadratic sum rounds read from the proof; returns the last claim.
pub fn rounds(t: &mut Reader, n: usize, mut v: K, r: &mut Vec<K>) -> K {
    for _ in 0..n {
        let m = t.read(2);
        let x = t.coin(1);
        r.push(x);
        v = crate::field::quadratic(v, &m, x);
    }
    v
}
