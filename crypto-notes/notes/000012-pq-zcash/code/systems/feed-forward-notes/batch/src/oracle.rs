//! The oracles of Section A, from BLAKE3, and binary trees of digests.
//!
//! Every input names its type, and there are three shapes of call.
//!
//! *Block calls* return output block number (type << 32) + index of keyed BLAKE3 on a 64-byte
//! message, which is one compression.
//!
//! | type   | oracle | key              | index    | message                              |
//! |--------|--------|------------------|----------|--------------------------------------|
//! | Node   | P      | iv               | node     | x                                    |
//! | Com    | H      | iv               | (j, y)   | x                                    |
//! | Stream | G_0    | iv               | (j, y)   | x, lab                               |
//! | Leaf   | H      | sd               | position | salt, f(x), f'(x), f_0(x)            |
//! | Row    | H      | first 32 bytes   | 0        | the other 64 bytes of the row        |
//! | Tree   | H      | name, level      | 0        | left, right                          |
//!
//! *Challenges* are the extended output of keyed BLAKE3 from block 0 on. The key is the digest
//! that the challenge follows, and the message is the type, the tweak of that digest's class and
//! the counter. (For X(h) the tweak is 0, since the ledger's variant fixes the class of h.) The
//! first word holds the zero bits and the rest is the challenge, so that one call gives both.
//! The challenge of a mint puts the invoice and the value in the key and the rest of the message.
//!
//! *Long calls* are unkeyed BLAKE3 of the type, a tweak and the fields, whose lengths the type
//! and the parameters fix: Hc, Copy, Nullifier, Input, Sd, Ed, Link, Message, Column and State
//! return digests, while Mask (G_m), Tag (G_1) and Seeded (G_s) are expanders.

use crate::compress::*;
use crate::field::*;
use crate::wire::*;
use rayon::prelude::*;
use std::arch::x86_64::*;
use std::ops::Range;

pub type Digest = [u64; 4];
pub const NO_DIGEST: Digest = [0; 4];

#[derive(Clone, Copy, PartialEq, Debug)]
#[repr(u32)]
pub enum Type {
    Node = 1,
    Com,
    Stream,
    Leaf,
    Row,
    Tree,
    Hc,
    Copy,
    Nullifier,
    Input,
    Sd,
    Ed,
    Link,
    Message,
    Column,
    State,
    Mask,
    Tag,
    Seeded,
    Coins,
    X,
    Chi,
    Mint,
    Multipliers,
    Rho,
    Lambda,
    Zeta,
    Positions,
    Delta,
    OutOfDomain,
    Sigma,
    Rows,
    Queries,
}

pub fn join(a: &Digest, b: &Digest) -> [u64; 8] {
    [a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]]
}

pub fn first_half(o: &[u64; 8]) -> Digest {
    [o[0], o[1], o[2], o[3]]
}

/// One block call, cut to a digest.
pub fn block(key: &Digest, ty: Type, index: u32, message: &[u64; 8]) -> Digest {
    compress(key, message, (ty as u64) << 32 | index as u64, LF)
}

/// n block calls under one key, 16 at a time. Call i has input(i) and goes to output(i, .).
#[inline(always)]
pub fn blocks(
    key: &Digest,
    ty: Type,
    n: usize,
    input: impl Fn(usize) -> (u32, [u64; 8]),
    mut output: impl FnMut(usize, [u64; 8]),
) {
    unsafe {
        let key = bcast(key);
        for b in (0..n).step_by(16) {
            let live = (n - b).min(16);
            let (mut m, mut index) = ([[0u64; 8]; 16], [0u32; 16]);
            for i in 0..live {
                (index[i], m[i]) = input(b + i);
            }
            let mut m: [V; 16] = std::mem::transmute(m);
            transpose16(&mut m);
            let mut o = compress16(&key, &m, std::mem::transmute(index), _mm512_set1_epi32(ty as i32));
            transpose16(&mut o);
            let o: [[u64; 8]; 16] = std::mem::transmute(o);
            for i in 0..live {
                output(b + i, o[i]);
            }
        }
    }
}

/// The digests of table rows.
pub fn row_digests(rows: &[[L; 6]]) -> Vec<Digest> {
    let mut out = Vec::with_capacity(rows.len());
    for chunk in rows.chunks(16) {
        let (mut k, mut m) = ([[ZERO; 4]; 16], [[ZERO; 4]; 16]);
        for (i, r) in chunk.iter().enumerate() {
            k[i][..2].copy_from_slice(&r[..2]);
            m[i].copy_from_slice(&r[2..]);
        }
        unsafe {
            let (mut k, mut m): ([V; 16], [V; 16]) = (std::mem::transmute(k), std::mem::transmute(m));
            transpose16(&mut k);
            transpose16(&mut m);
            let key = std::array::from_fn(|i| k[i]);
            let mut o = compress16(&key, &m, _mm512_setzero_si512(), _mm512_set1_epi32(Type::Row as i32));
            transpose16(&mut o);
            let o: [[u64; 8]; 16] = std::mem::transmute(o);
            out.extend(o[..chunk.len()].iter().map(first_half));
        }
    }
    out
}

fn long(ty: Type, tweak: u32, fields: &[&[u8]]) -> blake3::Hasher {
    let mut h = blake3::Hasher::new();
    h.update(bytes(&[ty as u32, tweak]));
    for f in fields {
        h.update(f);
    }
    h
}

/// A long call to H.
pub fn hash(ty: Type, tweak: u32, fields: &[&[u8]]) -> Digest {
    unsafe { std::mem::transmute(*long(ty, tweak, fields).finalize().as_bytes()) }
}

/// A long call to an expander.
pub fn expand(ty: Type, tweak: u32, fields: &[&[u8]]) -> Answer {
    Answer::new(long(ty, tweak, fields))
}

/// A challenge with z zero bits, if it is valid at this counter.
pub fn challenge(ty: Type, class: u32, key: &Digest, counter: u64, z: u32) -> Option<Answer> {
    challenge_with(ty, class, key, counter, [0; 6], z)
}

pub fn challenge_with(ty: Type, class: u32, key: &Digest, counter: u64, rest: [u64; 6], z: u32) -> Option<Answer> {
    let mut h = blake3::Hasher::new_keyed(bytes(key).try_into().unwrap());
    h.update(bytes(&[ty as u32, class])).update(bytes(&[counter])).update(bytes(&rest));
    let mut a = Answer::new(h);
    (a.word() & ((1 << z) - 1) == 0).then_some(a)
}

/// The least counter in the range whose answer has z zero bits and passes valid.
fn scan(ty: Type, class: u32, key: &Digest, z: u32, range: Range<u64>, valid: &impl Fn(Answer) -> bool) -> Option<u64> {
    unsafe {
        let k = bcast(key);
        let zero = _mm512_setzero_si512();
        let mask = _mm512_set1_epi32(((1u64 << z) - 1) as i32);
        let mut m = [zero; 16];
        (m[0], m[1]) = (_mm512_set1_epi32(ty as i32), _mm512_set1_epi32(class as i32));
        for base in range.step_by(16) {
            (m[2], m[3]) = tw16(base);
            let mut hits = _mm512_testn_epi32_mask(compress16(&k, &m, zero, zero)[0], mask);
            while hits != 0 {
                let c = base + hits.trailing_zeros() as u64;
                if valid(challenge(ty, class, key, c, z).unwrap()) {
                    return Some(c);
                }
                hits &= hits - 1;
            }
        }
        None
    }
}

/// The least valid counter.
pub fn grind(ty: Type, class: u32, key: &Digest, z: u32, valid: impl Fn(Answer) -> bool + Sync) -> u64 {
    assert!(z <= 32);
    if z < 20 {
        return scan(ty, class, key, z, 0..1 << 40, &valid).unwrap();
    }
    let step = 1u64 << 16;
    let round = |r: u64| {
        let part = |w: u64| scan(ty, class, key, z, w * step..(w + 1) * step, &valid);
        (r * 64..r * 64 + 64).into_par_iter().find_map_first(part)
    };
    (0..).find_map(round).unwrap()
}

/// The answer of a challenge oracle or an expander, read as a stream. It remembers what has been
/// read, so that a challenge can be hashed into the next state as raw data.
pub struct Answer {
    reader: blake3::OutputReader,
    read: Vec<u64>,
    at: usize,
}

impl Answer {
    fn new(h: blake3::Hasher) -> Answer {
        Answer { reader: h.finalize_xof(), read: vec![], at: 0 }
    }
    fn take(&mut self, n: usize) -> &[u64] {
        while self.read.len() < self.at + n {
            let mut t = [0u8; 256];
            let len = if self.read.is_empty() { 64 } else { 256 };
            self.reader.fill(&mut t[..len]);
            self.read.extend(t[..len].chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())));
        }
        self.at += n;
        &self.read[self.at - n..self.at]
    }
    pub fn raw(&self) -> &[u8] {
        bytes(&self.read[..self.at])
    }
    pub fn word(&mut self) -> u64 {
        self.take(1)[0]
    }
    pub fn words<const M: usize>(&mut self) -> [u64; M] {
        self.take(M).try_into().unwrap()
    }
    pub fn fp(&mut self) -> u64 {
        reduce192(self.take(3))
    }
    pub fn ext(&mut self) -> L {
        L(self.fp(), self.fp())
    }
    pub fn exts(&mut self, n: usize) -> Vec<L> {
        (0..n).map(|_| self.ext()).collect()
    }
    pub fn triple(&mut self) -> [L; 3] {
        std::array::from_fn(|_| self.ext())
    }
    /// An integer below n, from 192 bits.
    pub fn below(&mut self, n: usize) -> usize {
        self.take(3).iter().fold(0u128, |r, w| (r << 64 | *w as u128) % n as u128) as usize
    }
    /// A uniform order of 0, ..., n - 1.
    pub fn order(&mut self, n: usize) -> Vec<u8> {
        let mut v: Vec<u8> = (0..n as u8).collect();
        for i in (1..n).rev() {
            v.swap(i, self.below(i + 1));
        }
        v
    }
}

/// A party's private coins. The programs seed them with test values, so that runs repeat.
pub fn coins(seed: &Digest) -> Answer {
    expand(Type::Coins, 0, &[bytes(seed)])
}

/// The names of trees. A node's class is its tree's name and its level. Where the class of the
/// leaves depends on the parameters, the name holds it.
#[derive(Clone, Copy)]
pub enum Name {
    Note,
    Rows,
    Statements,
    /// over digests with the tweak Params::class
    Links(u32),
    Slots,
    /// over the roots of trees Slots of this depth
    Positions(usize),
    Messages(usize),
    Sigma(usize),
}

impl Name {
    fn key(self, level: usize) -> Digest {
        let (name, tweak) = match self {
            Name::Note => (1, 0),
            Name::Rows => (2, 0),
            Name::Statements => (3, 0),
            Name::Links(class) => (4, class as u64),
            Name::Slots => (5, 0),
            Name::Positions(depth) => (6, depth as u64),
            Name::Messages(o) => (7, o as u64),
            Name::Sigma(o) => (8, o as u64),
        };
        [name, tweak, level as u64, 0]
    }
    pub fn node(self, level: usize, left: &Digest, right: &Digest) -> Digest {
        block(&self.key(level), Type::Tree, 0, &join(left, right))
    }
    /// The nodes at this level over left[i] and right[i].
    pub fn nodes(self, level: usize, left: &[Digest], right: &[Digest]) -> Vec<Digest> {
        let mut out = vec![NO_DIGEST; left.len()];
        let input = |i: usize| (0, join(&left[i], &right[i]));
        blocks(&self.key(level), Type::Tree, left.len(), input, |i, o| out[i] = first_half(&o));
        out
    }
    /// The nodes at this level over neighbors in below.
    fn level(self, level: usize, below: &[Digest]) -> Vec<Digest> {
        let mut out = vec![NO_DIGEST; below.len() / 2];
        let input = |i: usize| (0, join(&below[2 * i], &below[2 * i + 1]));
        blocks(&self.key(level), Type::Tree, below.len() / 2, input, |i, o| out[i] = first_half(&o));
        out
    }
}

/// A binary tree over a power of two of digests.
#[derive(Clone)]
pub struct Tree(Vec<Vec<Digest>>);

impl Tree {
    pub fn new(name: Name, leaves: Vec<Digest>) -> Tree {
        let mut levels = vec![leaves];
        while levels.last().unwrap().len() > 1 {
            let (level, below) = (levels.len(), levels.last().unwrap());
            let up = if below.len() <= 4096 {
                name.level(level, below)
            } else {
                below.par_chunks(4096).flat_map_iter(|c| name.level(level, c)).collect()
            };
            levels.push(up);
        }
        Tree(levels)
    }
    pub fn root(&self) -> Digest {
        self.0.last().unwrap()[0]
    }
    /// The siblings that lead from a sorted set of leaves to the root.
    pub fn open(&self, set: &[usize]) -> Vec<Digest> {
        let (mut set, mut out) = (set.to_vec(), vec![]);
        for level in &self.0[..self.0.len() - 1] {
            let mut i = 0;
            while i < set.len() {
                if i + 1 < set.len() && set[i + 1] == set[i] ^ 1 {
                    i += 1;
                } else {
                    out.push(level[set[i] ^ 1]);
                }
                i += 1;
            }
            set.iter_mut().for_each(|x| *x /= 2);
            set.dedup();
        }
        out
    }
}

/// The root over the leaves of a sorted, nonempty set and the siblings read from r.
pub fn root_from(name: Name, depth: usize, set: &[usize], leaves: &[Digest], r: &mut Reader) -> Res<Digest> {
    let (mut set, mut known) = (set.to_vec(), leaves.to_vec());
    for level in 1..=depth {
        let (mut left, mut right, mut i) = (vec![], vec![], 0);
        while i < set.len() {
            let (x, a) = (set[i], known[i]);
            let b = if i + 1 < set.len() && set[i + 1] == x ^ 1 {
                i += 1;
                known[i]
            } else {
                r.words()?
            };
            left.push(if x & 1 == 0 { a } else { b });
            right.push(if x & 1 == 0 { b } else { a });
            i += 1;
        }
        known = match left.len() {
            1 => vec![name.node(level, &left[0], &right[0])],
            _ => name.nodes(level, &left, &right),
        };
        set.iter_mut().for_each(|x| *x /= 2);
        set.dedup();
    }
    Ok(known[0])
}
