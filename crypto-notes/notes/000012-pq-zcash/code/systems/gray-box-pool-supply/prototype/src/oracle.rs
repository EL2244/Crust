//! The hashes of the prototype, all built on BLAKE3: keyed and tweaked single compressions, 16 at a
//! time; a long hash H with domain separation; an extendable output for expanding challenges; the
//! transcript that derives each challenge from a state, with grinding; and Merkle trees.
pub use crate::compress::Dg;
use crate::{
    compress::V,
    compress::*,
    field::*,
    relation::{off, Defense},
};
use rayon::prelude::*;
use std::{
    arch::x86_64::*,
    sync::atomic::{AtomicI64, Ordering::Relaxed},
};

/// Tags that separate the uses of the single compression: nodes and leaves of the device's trees,
/// leaves of a slot's columns, grinding of session challenges, grinding of the device's proof, the
/// coefficients of the sketch, and Merkle levels (a tree's level lv uses T_MK + lv).
pub const T_NODE: u32 = 1;
pub const T_LEAF: u32 = 2;
pub const T_COL: u32 = 3;
pub const T_GRIND: u32 = 4;
pub const T_DELTA: u32 = 5;
pub const T_PRF: u32 = 6;
pub const T_MK: u32 = 0x100;
/// Makes n compressions, 16 in parallel. Call i is keyed by `key`, compresses the 64-byte block
/// `inp(i)` with tweak `idx(i)` and tag `tag`, and hands its whole 64-byte output to `out(i, ..)`.
#[inline(always)]
pub fn hb(
    key: &Dg,
    tag: u32,
    n: usize,
    idx: impl Fn(usize) -> u32,
    inp: impl Fn(usize) -> [u64; 8],
    mut out: impl FnMut(usize, [u64; 8]),
) {
    unsafe {
        let kk = bcast(key);
        for b in (0..n).step_by(16) {
            let e = (n - b).min(16);
            let mut m = [[0u64; 8]; 16];
            let mut id = [0u32; 16];
            for i in 0..e {
                m[i] = inp(b + i);
                id[i] = idx(b + i)
            }
            let mut v: [V; 16] = std::mem::transmute(m);
            transpose16(&mut v);
            let mut o = compress16(&kk, &v, std::mem::transmute(id), _mm512_set1_epi32(tag as i32));
            transpose16(&mut o);
            let o: [[u64; 8]; 16] = std::mem::transmute(o);
            for i in 0..e {
                out(b + i, o[i])
            }
        }
    }
}

/// One compression of the zero block under `key`, with tweak i and tag `tag`.
pub fn h1(key: &Dg, tag: u32, i: u32) -> [u64; 8] {
    let mut r = [0; 8];
    hb(key, tag, 1, |_| i, |_| [0; 8], |_, o| r = o);
    r
}

/// The least counter n in [a,b), tried 16 at a time, for which the compression of the zero block
/// under `key`, with tweak n and tag `tag`, has g low zero bits; None if there is none.
pub fn scan(key: &Dg, tag: u32, g: u32, a: u64, b: u64) -> Option<u32> {
    unsafe {
        let kk = bcast(key);
        let z = [_mm512_setzero_si512(); 16];
        let mk = _mm512_set1_epi32(((1u64 << g) - 1) as i32);
        for n in (a..b).step_by(16) {
            let o = compress16(&kk, &z, tw16(n).0, _mm512_set1_epi32(tag as i32));
            let h = _mm512_testn_epi32_mask(o[0], mk);
            if h != 0 {
                return Some(n as u32 + h.trailing_zeros());
            }
        }
        None
    }
}

/// Test switch for a prover that grinds too little: if set to j, the j-th challenge from now gets
/// a counter from short().
pub static LAZY: AtomicI64 = AtomicI64::new(0);
/// If LAZY names this challenge, a counter that gives g-1 low zero bits and then a one.
pub fn short(key: &Dg, tag: u32, g: u32) -> Option<u32> {
    if LAZY.load(Relaxed) <= 0 || LAZY.fetch_sub(1, Relaxed) != 1 {
        return None;
    }
    (0..).find(|&n| h1(key, tag, n)[0] & (1 << g) - 1 == 1 << g - 1)
}

/// The long hash H: BLAKE3 over the domain name `dom`, prefixed by its length, and then each part,
/// prefixed by its length in 8 bytes, so the encoding is unique. Returns a 256-bit digest.
pub fn hh(dom: &str, parts: &[&[u8]]) -> Dg {
    let mut h = blake3::Hasher::new();
    h.update(&[dom.len() as u8]);
    h.update(dom.as_bytes());
    for p in parts {
        h.update(&(p.len() as u64).to_le_bytes());
        h.update(p);
    }
    unsafe { std::mem::transmute(*h.finalize().as_bytes()) }
}

/// An extendable output of BLAKE3 under a domain name and a 256-bit seed, read as 64-bit words.
/// Its first byte is 128 plus the name's length, which keeps its inputs apart from those of `hh`.
pub struct Xof {
    /// The BLAKE3 output stream.
    r: blake3::OutputReader,
    /// Buffer of words read from the stream.
    b: [u64; 32],
    /// Position of the next unread word in the buffer.
    i: usize,
    /// Number of words that the buffer holds.
    n: usize,
}

impl Xof {
    /// The stream for domain `dom` and seed `s`.
    pub fn new(dom: &str, s: &Dg) -> Xof {
        let mut h = blake3::Hasher::new();
        h.update(&[128 + dom.len() as u8]);
        h.update(dom.as_bytes());
        h.update(bytes(s));
        Xof { r: h.finalize_xof(), b: [0; 32], i: 0, n: 0 }
    }

    /// The next 64-bit word. The first refill reads 8 words and later ones 32.
    pub fn u(&mut self) -> u64 {
        if self.i == self.n {
            self.n = if self.n == 0 { 8 } else { 32 };
            let mut t = [0u8; 256];
            self.r.fill(&mut t[..8 * self.n]);
            self.b = unsafe { std::mem::transmute(t) };
            self.i = 0
        }
        self.i += 1;
        self.b[self.i - 1]
    }

    /// The next word, as an element of K.
    pub fn k(&mut self) -> u64 {
        self.u()
    }

    /// The next element of L, as two words.
    pub fn l(&mut self) -> L {
        let a = self.k();
        L(a, self.k())
    }

    /// The next n elements of L.
    pub fn ls(&mut self, n: usize) -> Vec<L> {
        (0..n).map(|_| self.l()).collect()
    }

    /// n bytes, as cells: each is the low byte of a fresh word.
    pub fn by(&mut self, n: usize) -> Vec<u16> {
        (0..n).map(|_| self.u() as u8 as u16).collect()
    }

    /// The next 256-bit digest.
    pub fn d(&mut self) -> Dg {
        std::array::from_fn(|_| self.u())
    }
}

/// A parser over the bytes of a posting. Each read returns None if too few bytes remain.
pub struct Reader<'a> {
    /// The bytes, and the position of the next unread byte.
    pub b: &'a [u8],
    pub p: usize,
}

impl<'a> Reader<'a> {
    /// The next n bytes.
    pub fn raw(&mut self, n: usize) -> Option<&'a [u8]> {
        let r = self.b.get(self.p..self.p + n)?;
        self.p += n;
        Some(r)
    }

    /// The next n bytes as a little-endian integer, for n at most 8.
    pub fn u(&mut self, n: usize) -> Option<u64> {
        let mut t = [0u8; 8];
        t[..n].copy_from_slice(self.raw(n)?);
        Some(u64::from_le_bytes(t))
    }

    /// M words of 8 bytes, such as a digest for M = 4.
    pub fn w<const M: usize>(&mut self) -> Option<[u64; M]> {
        let mut o = [0; M];
        for x in o.iter_mut() {
            *x = self.u(8)?
        }
        Some(o)
    }

    /// n arrays of M words.
    pub fn ws<const M: usize>(&mut self, n: usize) -> Option<Vec<[u64; M]>> {
        (0..n).map(|_| self.w()).collect()
    }

    /// n words, as elements of K.
    pub fn ks(&mut self, n: usize) -> Option<Vec<u64>> {
        (0..n).map(|_| self.u(8)).collect()
    }

    /// n elements of L, each as two words.
    pub fn ls(&mut self, n: usize) -> Option<Vec<L>> {
        Some(self.ks(2 * n)?.chunks(2).map(|c| L(c[0], c[1])).collect())
    }
}

/// The aggregator's side of the transcript: a running state, from which each challenge is derived,
/// and the bytes sent so far, which become the posting.
pub struct ProverTranscript {
    /// The current state.
    pub st: Dg,
    /// Everything sent, in order.
    pub buf: Vec<u8>,
    /// Seconds spent grinding.
    pub gt: f64,
}

/// The verifier's side: it reads from the posting what the aggregator sent, and absorbs it into the
/// same state.
pub struct VerifierTranscript<'a> {
    pub st: Dg,
    pub r: Reader<'a>,
}

/// Absorbs bytes b: the state becomes H("tr", state, b).
pub fn abs(st: &mut Dg, b: &[u8]) {
    *st = hh("tr", &[bytes(&st[..]), b])
}

impl ProverTranscript {
    /// Sends v: absorbs it into the state and appends it to the posting.
    pub fn send<T: Copy>(&mut self, v: &[T]) {
        abs(&mut self.st, bytes(v));
        self.buf.extend(bytes(v))
    }

    /// Draws a challenge with g grinding bits. It finds the least 32-bit counter n for which the
    /// compression of the zero block under the state, with tag T_GRIND and tweak n, has g low zero bits,
    /// sends n, and returns the new state, from which the caller expands the challenge.
    pub fn coin(&mut self, g: u32) -> Dg {
        let t = Instant::now();
        let st = self.st;
        // Below 14 bits, scan all counters in one thread. Otherwise scan, round after round, one block of
        // 2^14 counters per thread, and take the least valid counter of the first round that has one.
        let (c, th) = (if g < 14 { 1u64 << 32 } else { 1 << 14 }, rayon::current_num_threads() as u64);
        let n = (0u64..)
            .find_map(|r| {
                if g < 14 {
                    scan(&st, T_GRIND, g, 0, c)
                } else {
                    (0..th)
                        .into_par_iter()
                        .filter_map(|w| scan(&st, T_GRIND, g, (r * th + w) * c, (r * th + w + 1) * c))
                        .min()
                }
            })
            .unwrap();
        let n = short(&st, T_GRIND, g).unwrap_or(n);
        self.gt += t.elapsed().as_secs_f64();
        // The counter becomes part of the state.
        self.send(&[n]);
        self.st
    }
}

impl<'a> VerifierTranscript<'a> {
    /// Reads n elements of L and absorbs them.
    pub fn ls(&mut self, n: usize) -> Option<Vec<L>> {
        let v = self.r.ls(n)?;
        abs(&mut self.st, bytes(&v));
        Some(v)
    }

    /// Reads a digest, such as a root, and absorbs it.
    pub fn d(&mut self) -> Option<Dg> {
        let v = self.r.w::<4>()?;
        abs(&mut self.st, bytes(&v));
        Some(v)
    }

    /// Reads a 4-byte counter, rejects it unless it is valid for g grinding bits, as in the aggregator's
    /// `coin`, absorbs it, and returns the new state. It does not check that the counter is the least.
    pub fn coin(&mut self, g: u32) -> Option<Dg> {
        let n = self.r.u(4)? as u32;
        let o = compress(&self.st, &[0; 8], (T_GRIND as u64) << 32 | n as u64, LF);
        if o[0] & ((1 << g) - 1) != 0 && !off(Defense::Grind) {
            return None;
        }
        abs(&mut self.st, bytes(&[n]));
        Some(self.st)
    }
}

/// The 64-byte block that holds digest a and then digest b.
pub fn cat(a: &Dg, b: &Dg) -> [u64; 8] {
    [a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]]
}

/// The first 256 bits of a compression's output.
pub fn lo(o: &[u64; 8]) -> Dg {
    [o[0], o[1], o[2], o[3]]
}

/// A Merkle tree as its list of levels, the leaves first and the root last.
#[derive(Default)]
pub struct MerkleTree(pub Vec<Vec<Dg>>);
impl MerkleTree {
    /// Builds the tree named id over the leaves l. The node j at level lv is the compression of its two
    /// children, keyed by id, with tweak j and tag T_MK + lv. The number of leaves should be a power of 2.
    pub fn new(id: u32, l: Vec<Dg>) -> MerkleTree {
        let mut v = vec![l];
        while v.last().unwrap().len() > 1 {
            let c = v.last().unwrap();
            let mut u = vec![[0; 4]; c.len() / 2];
            let lv = v.len() as u32;
            u.par_chunks_mut(1024).enumerate().for_each(|(b, o)| {
                let b = b * 1024;
                hb(
                    &[id as u64, 0, 0, 0],
                    T_MK + lv,
                    o.len(),
                    |i| (b + i) as u32,
                    |i| cat(&c[2 * (b + i)], &c[2 * (b + i) + 1]),
                    |i, x| o[i] = lo(&x),
                )
            });
            v.push(u)
        }
        MerkleTree(v)
    }

    pub fn root(&self) -> Dg {
        self.0.last().unwrap()[0]
    }

    /// The sibling digests needed to rebuild the root from the sorted distinct positions q, level by
    /// level, leaving out any sibling that is itself on a path. `mroot` reads them in this order.
    pub fn open(&self, q: &[usize]) -> Vec<Dg> {
        let (mut q, mut o) = (q.to_vec(), vec![]);
        for l in &self.0[..self.0.len() - 1] {
            let mut i = 0;
            while i < q.len() {
                if i + 1 < q.len() && q[i + 1] == q[i] ^ 1 {
                    i += 1
                } else {
                    o.push(l[q[i] ^ 1])
                }
                i += 1
            }
            q.iter_mut().for_each(|x| *x /= 2);
            q.dedup()
        }
        o
    }
}

/// Rebuilds the root of tree id, of depth dep, from sorted distinct leaves (position, digest) and
/// the siblings read from r. Returns None if r runs short.
pub fn mroot(id: u32, dep: usize, mut c: Vec<(usize, Dg)>, r: &mut Reader) -> Option<Dg> {
    for lv in 1..=dep {
        let (mut u, mut i) = (vec![], 0);
        while i < c.len() {
            let (x, a) = c[i];
            let m = if i + 1 < c.len() && c[i + 1].0 == x ^ 1 {
                i += 1;
                cat(&a, &c[i].1)
            } else {
                let s = r.w::<4>()?;
                if x & 1 == 0 {
                    cat(&a, &s)
                } else {
                    cat(&s, &a)
                }
            };
            u.push((
                x / 2,
                compress(&[id as u64, 0, 0, 0], &m, ((T_MK + lv as u32) as u64) << 32 | (x / 2) as u64, LF),
            ));
            i += 1
        }
        c = u
    }
    Some(c[0].1)
}

/// Leaf digests of the columns at positions x, x+1, ... (at most 16), written to o. Column i is the
/// w 64-byte blocks c[i*w..]. The blocks are compressed in a chain that starts from `key`, with the
/// position as tweak and tag (id+1)*2^16 plus the block number, and the leaf is the last value.
/// Slots' columns use their digest d as key.
pub fn md16(key: &Dg, id: u32, x: usize, w: usize, c: &[V], o: &mut [Dg]) {
    mdx(key, id, std::array::from_fn(|i| (x + i) as u32), w, c, o)
}

/// As `md16`, with any 16 positions x. Lanes beyond o.len() repeat the last column and are dropped.
#[inline]
pub fn mdx(key: &Dg, id: u32, x: [u32; 16], w: usize, c: &[V], o: &mut [Dg]) {
    unsafe {
        let mut h = bcast(key);
        let n = o.len();
        for b in 0..w {
            let mut m: [V; 16] = std::array::from_fn(|i| c[i.min(n - 1) * w + b]);
            transpose16(&mut m);
            let r = compress16(
                &h,
                &m,
                std::mem::transmute(x),
                _mm512_set1_epi32(((id + 1) << 16) as i32 + b as i32),
            );
            h.copy_from_slice(&r[..8])
        }
        let h: [[u32; 16]; 8] = std::mem::transmute(h);
        for i in 0..n {
            o[i] = std::mem::transmute::<[u32; 8], Dg>(std::array::from_fn(|j| h[j][i]))
        }
    }
}
