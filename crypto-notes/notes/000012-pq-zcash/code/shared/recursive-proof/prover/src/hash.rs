//! BLAKE3 (one compression, sixteen at once, and the modes on whole messages), BLAKE2b, Keccak, and the keys and transcript of the proof format.
use crate::feed::fed;
use crate::field::F;
use crate::simd::*;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::OnceLock;

/// A digest of four words.
pub type Dg = [u64; 4];
pub const IV: [u32; 8] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19];
/// The IV as words.
pub const IVW: Dg = [0xBB67AE856A09E667, 0xA54FF53A3C6EF372, 0x9B05688C510E527F, 0x5BE0CD191F83D9AB];
const PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
/// The state words of the eight uses of G in a round.
pub const GI: [[usize; 4]; 8] =
    [[0, 4, 8, 12], [1, 5, 9, 13], [2, 6, 10, 14], [3, 7, 11, 15], [0, 5, 10, 15], [1, 6, 11, 12], [2, 7, 8, 13], [3, 4, 9, 14]];
/// The message schedule: SCHED[r][i] is the message half that round r reads at place i.
pub const SCHED: [[usize; 16]; 7] = {
    let mut s = [[0; 16]; 7];
    let mut i = 0;
    while i < 7 * 16 {
        s[i / 16][i % 16] = if i < 16 { i } else { s[i / 16 - 1][PERM[i % 16]] };
        i += 1;
    }
    s
};
pub const START: u64 = 1;
pub const END: u64 = 2;
pub const PARENT: u64 = 4;
pub const ROOT: u64 = 8;
pub const KEYED: u64 = 16;
pub const DERIVE_CONTEXT: u64 = 32;
pub const DERIVE_MATERIAL: u64 = 64;
/// The last two state halves: length in bytes, and flags from bit 32.
pub const fn lf(len: u64, flags: u64) -> u64 {
    len | flags << 32
}
/// A keyed hash of one full block.
pub const LF: u64 = lf(64, START | END | ROOT | KEYED);

/// One compression: chaining value k, message m, counter t, length and flags. Gives all 64 bytes.
#[cfg(not(target_arch = "aarch64"))]
#[inline(always)]
pub fn compress64(k: &Dg, m: &[u64; 8], t: u64, lf: u64) -> [Dg; 2] {
    let m: [u32; 16] = unsafe { std::mem::transmute(*m) };
    let (k0, k1) = (X::load(k), X::load(&k[2..]));
    let (mut a, mut b, mut c, mut d) = (k0, k1, X::load(&IVW), X::new(t, lf));
    macro_rules! g {
        ($r:expr, $o:expr) => {
            let s = &SCHED[$r];
            a = a.add32(X::from_halves([m[s[$o]], m[s[$o + 2]], m[s[$o + 4]], m[s[$o + 6]]])).add32(b);
            d = d.xor(a).ror32::<16>();
            c = c.add32(d);
            b = b.xor(c).ror32::<12>();
            a = a.add32(X::from_halves([m[s[$o + 1]], m[s[$o + 3]], m[s[$o + 5]], m[s[$o + 7]]])).add32(b);
            d = d.xor(a).ror32::<8>();
            c = c.add32(d);
            b = b.xor(c).ror32::<7>();
        };
    }
    macro_rules! round {
        ($($r:expr),*) => { $(
            g!($r, 0);
            (b, c, d) = (b.shuffle32::<0x39>(), c.shuffle32::<0x4e>(), d.shuffle32::<0x93>());
            g!($r, 8);
            (b, c, d) = (b.shuffle32::<0x93>(), c.shuffle32::<0x4e>(), d.shuffle32::<0x39>());
        )* };
    }
    round!(0, 1, 2, 3, 4, 5, 6);
    unsafe { std::mem::transmute([a.xor(c), b.xor(d), c.xor(k0), d.xor(k1)]) }
}
/// The first 32 bytes of a compression.
pub fn compress(k: &Dg, m: &[u64; 8], t: u64, lf: u64) -> Dg {
    compress64(k, m, t, lf)[0]
}
#[cfg(target_arch = "aarch64")]
pub use crate::neon::{chain16, compress16, compress64, digests16};
/// The first eight output halves of compress16, in place of the key.
#[cfg(not(target_arch = "aarch64"))]
#[inline(always)]
pub fn chain16(k: &mut [V; 8], m: &[V; 16], lf: u64) {
    *k = compress16(k, m, V::zero(), V::zero(), lf)[..8].try_into().unwrap();
}
/// Sixteen compressions, one a lane, with one length and flags. Gives all sixteen output halves.
#[cfg(not(target_arch = "aarch64"))]
#[inline(always)]
pub fn compress16(k: &[V; 8], m: &[V; 16], tlo: V, thi: V, lf: u64) -> [V; 16] {
    let s = V::splat32;
    let mut v = [
        k[0],
        k[1],
        k[2],
        k[3],
        k[4],
        k[5],
        k[6],
        k[7],
        s(IV[0]),
        s(IV[1]),
        s(IV[2]),
        s(IV[3]),
        tlo,
        thi,
        s(lf as u32),
        s((lf >> 32) as u32),
    ];
    macro_rules! g {
        ($r:expr, $($g:expr),*) => { $(
            let [a, b, c, d] = GI[$g];
            v[a] = v[a].add32(m[SCHED[$r][2 * $g]]).add32(v[b]);
            v[d] = v[d].xor(v[a]).ror32::<16>();
            v[c] = v[c].add32(v[d]);
            v[b] = v[b].xor(v[c]).ror32::<12>();
            v[a] = v[a].add32(m[SCHED[$r][2 * $g + 1]]).add32(v[b]);
            v[d] = v[d].xor(v[a]).ror32::<8>();
            v[c] = v[c].add32(v[d]);
            v[b] = v[b].xor(v[c]).ror32::<7>();
        )* };
    }
    macro_rules! round {
        ($($r:expr),*) => { $( g!($r, 0, 1, 2, 3, 4, 5, 6, 7); )* };
    }
    round!(0, 1, 2, 3, 4, 5, 6);
    std::array::from_fn(|i| if i < 8 { v[i].xor(v[i + 8]) } else { v[i].xor(k[i - 8]) })
}
/// The words base + lane, as low and high halves; the low half must not wrap.
#[inline(always)]
pub fn count16(base: u64) -> (V, V) {
    (V::splat32(base as u32).add32(V::from_halves(std::array::from_fn(|i| i as u32))), V::splat32((base >> 32) as u32))
}
/// The same digest in all lanes.
#[inline(always)]
pub fn bcast(k: &Dg) -> [V; 8] {
    std::array::from_fn(|i| V::splat32((k[i / 2] >> (32 * (i & 1))) as u32))
}

/// The last call of a message, not yet made. Its repetitions with the counters 0, 1, .. are the output blocks.
#[derive(Clone, Copy, Default)]
pub struct Last {
    pub k: Dg,
    pub m: [u64; 8],
    pub t: u64,
    pub lf: u64,
}
impl Last {
    fn cv(&self) -> Dg {
        compress(&self.k, &self.m, self.t, self.lf)
    }
    /// Output block i.
    pub fn block(&self, i: u64) -> [Dg; 2] {
        compress64(&self.k, &self.m, i, self.lf | ROOT << 32)
    }
    pub fn digest(&self) -> Dg {
        self.block(0)[0]
    }
    /// The first n words of output.
    pub fn xof(&self, n: usize) -> Vec<u64> {
        (0..n.div_ceil(8) as u64).flat_map(|i| self.block(i).concat()).take(n).collect()
    }
}
fn block_at(b: &[u8]) -> [u64; 8] {
    let mut m = [0u8; 64];
    m[..b.len()].copy_from_slice(b);
    unsafe { std::mem::transmute(m) }
}
fn chunk(k: &Dg, flags: u64, b: &[u8], t: u64) -> Last {
    let (n, mut cv) = (b.len().div_ceil(64).max(1), *k);
    for i in 0..n - 1 {
        cv = compress(&cv, &block_at(&b[64 * i..64 * i + 64]), t, lf(64, flags | (i == 0) as u64));
    }
    let rest = &b[64 * (n - 1)..];
    Last { k: cv, m: block_at(rest), t, lf: lf(rest.len() as u64, flags | END | (n == 1) as u64) }
}
/// The chaining values of 16 whole chunks.
fn chunks16(k: &Dg, flags: u64, b: &[u8], t: u64) -> [Dg; 16] {
    let (mut cv, (lo, hi)) = (bcast(k), count16(t));
    for i in 0..16 {
        let mut m: [V; 16] = std::array::from_fn(|l| unsafe { V::load(b[1024 * l + 64 * i..][..64].as_ptr() as _) });
        transpose16(&mut m);
        let o = compress16(&cv, &m, lo, hi, lf(64, flags | (i == 0) as u64 | 2 * (i == 15) as u64));
        cv.copy_from_slice(&o[..8]);
    }
    digests16(&cv)
}
/// The digests in the lanes of eight vectors.
#[cfg(not(target_arch = "aarch64"))]
#[inline(always)]
pub fn digests16(o: &[V]) -> [Dg; 16] {
    let mut t: [V; 16] = std::array::from_fn(|i| o[i & 7]);
    transpose16(&mut t);
    t.map(|x| x.words()[..4].try_into().unwrap())
}
fn parent(k: &Dg, flags: u64, a: Dg, b: Dg) -> Last {
    Last { k: *k, m: [a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]], t: 0, lf: lf(64, flags | PARENT) }
}
fn subtree(k: &Dg, flags: u64, b: &[u8], t: u64) -> Last {
    if b.len() <= 1024 {
        return chunk(k, flags, b, t);
    }
    if b.len() == 16384 {
        let mut c = chunks16(k, flags, b, t).to_vec();
        while c.len() > 2 {
            c = c.chunks(2).map(|p| parent(k, flags, p[0], p[1]).cv()).collect();
        }
        return parent(k, flags, c[0], c[1]);
    }
    let left = 1024 << ((b.len() - 1) / 1024).ilog2();
    parent(k, flags, subtree(k, flags, &b[..left], t).cv(), subtree(k, flags, &b[left..], t + left as u64 / 1024).cv())
}
/// BLAKE3 of bytes, in the mode given by key and flags.
pub fn blake3(k: &Dg, flags: u64, b: &[u8]) -> Last {
    subtree(k, flags, b, 0)
}
pub fn bytes_of(w: &[u64]) -> &[u8] {
    unsafe { std::slice::from_raw_parts(w.as_ptr() as *const u8, 8 * w.len()) }
}
/// Little-endian words; a partial last word is dropped.
pub fn words_from(b: &[u8]) -> Vec<u64> {
    b.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}
/// The plain hash.
pub fn plain(b: &[u8]) -> Dg {
    blake3(&IVW, 0, b).digest()
}
/// The keyed hash of words.
pub fn kh(k: &Dg, w: &[u64]) -> Dg {
    blake3(k, KEYED, bytes_of(w)).digest()
}
/// The key that derive_key makes from its context string.
pub fn context_key(ctx: &str) -> Dg {
    blake3(&IVW, DERIVE_CONTEXT, ctx.as_bytes()).digest()
}
pub fn derive_key(ctx: &str, w: &[u64]) -> Last {
    blake3(&context_key(ctx), DERIVE_MATERIAL, bytes_of(w))
}
/// Length and flags of block i of a keyed hash of n words. Its counter is i / 16, and ROOT is set only if there is one chunk.
pub const fn lfk(i: usize, n: usize) -> u64 {
    let last = (if n == 0 { 0 } else { n - 1 }) / 8;
    let len = if i == last { 8 * (n - 8 * last) } else { 64 };
    lf(len as u64, KEYED | (i % 16 == 0) as u64 | 2 * (i == last || i % 16 == 15) as u64 | 8 * (i == last && last < 16) as u64)
}

pub const CTX_KEYS: &str = "pq shielded test proof keys";
/// The offset cl(i), i < 1024. Trees: 0 leaf, i node of height i, 31 root. Transcripts: the number of the step.
pub fn cls(i: usize) -> &'static Dg {
    static T: OnceLock<Vec<Dg>> = OnceLock::new();
    &T.get_or_init(|| {
        let k = context_key("pq shielded test proof class");
        (0..1024).map(|i| blake3(&k, DERIVE_MATERIAL, bytes_of(&[i])).digest()).collect()
    })[i]
}
/// k + cl(i)
pub fn kx(k: &Dg, i: usize) -> Dg {
    let c = cls(i);
    std::array::from_fn(|j| k[j] ^ c[j])
}
/// One of the constant keys agg, fp, fc and td.
pub fn const_key(name: &str) -> Dg {
    derive_key(&format!("pq shielded test{name}"), &[]).digest()
}
/// The word from which the keys of a proof are derived.
pub const fn proof_word(tag: u64, rank: u64) -> u64 {
    1 << 54 | 1 << 40 | tag << 32 | rank << 12
}
/// The word from which the keys of a fold are derived.
pub const fn fold_word(id: u64, rank: u64) -> u64 {
    6 << 54 | 1 << 40 | id << 32 | rank << 12
}
/// The keys for trees and for the transcript.
pub fn keys(word: u64, key: &Dg) -> [Dg; 2] {
    static C: OnceLock<Dg> = OnceLock::new();
    blake3(C.get_or_init(|| context_key(CTX_KEYS)), DERIVE_MATERIAL, bytes_of(&[word, key[0], key[1], key[2], key[3]])).block(0)
}

/// What a plain call is for; the second word of its prefix.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Use {
    Node = 1,
    Root,
    Step,
    Challenge,
    Fold,
    FoldChallenge,
    Header,
    Pads,
    PadCommit,
    Trapdoor,
}
/// The format constant of plain calls. A change of constraints or layout that the digest of a shape misses takes a new one.
pub const FORMAT: u64 = 1;
/// The block that opens every input of a plain call: a name, the use with the format constant, two indices, and a digest of the shape.
pub fn prefix(u: Use, i: u64, j: u64, dom: &Dg) -> [u64; 8] {
    [u64::from_le_bytes(*b"pq-proof"), u as u64 | FORMAT << 32, i, j, dom[0], dom[1], dom[2], dom[3]]
}
/// The chaining value after a prefix.
pub fn start(u: Use, i: u64, j: u64, dom: &Dg) -> Dg {
    compress(&IVW, &prefix(u, i, j, dom), 0, lf(64, START))
}
/// The plain hash of a prefix and words.
pub fn prefixed(u: Use, i: u64, j: u64, dom: &Dg, w: &[u64]) -> Dg {
    plain(bytes_of(&[&prefix(u, i, j, dom), w].concat()))
}
/// Counter, and length with flags, of block i of n words that follow a prefix. The prefix is block 0 of chunk 0.
pub const fn place(i: usize, n: usize) -> (u64, u64) {
    let (b, last) = (i + 1, n.div_ceil(8));
    let len = if b == last { 8 * (n - 8 * i) } else { 64 };
    let flags = (b % 16 == 0) as u64 | END * (b == last || b % 16 == 15) as u64 | ROOT * (b == last && last < 16) as u64;
    (b as u64 / 16, lf(len as u64, flags))
}

/// How the trees of a proof are hashed: under a key, or by plain calls under prefixes that hold the digest of the shape.
#[derive(Clone, Copy)]
pub enum Trees {
    Keyed(Dg),
    /// under a key, with no index in the leaves
    Bare(Dg),
    Plain(Dg),
}
impl Trees {
    /// The first chaining values of a left and of a right node of height h (0 for a leaf). With plain calls, those of the
    /// top height also name their subtree.
    pub fn node(&self, level: usize, h: usize, top: Option<usize>) -> [Dg; 2] {
        match self {
            Trees::Keyed(k) | Trees::Bare(k) => [kx(k, h); 2],
            Trees::Plain(dom) => {
                [0, 1].map(|s| start(Use::Node, (level << 16 | h << 8 | s) as u64, top.map_or(0, |j| 1 + j as u64), dom))
            }
        }
    }
    /// Length and flags of a node.
    pub fn node_lf(&self) -> u64 {
        if self.keyed() {
            LF
        } else {
            lf(64, END | ROOT)
        }
    }
    pub fn keyed(&self) -> bool {
        !matches!(self, Trees::Plain(_))
    }
    /// Without the index, if b is set.
    pub fn bare(&self, b: bool) -> Trees {
        match self {
            Trees::Keyed(k) if b => Trees::Bare(*k),
            _ => *self,
        }
    }
    /// Words that follow the column in a leaf: a keyed leaf ends in its index.
    pub fn index(&self) -> usize {
        matches!(self, Trees::Keyed(_)) as usize
    }
    /// Length and flags of block b of a leaf with a column of n words.
    pub fn leaf_lf(&self, b: usize, n: usize) -> u64 {
        if self.keyed() {
            lfk(b, n + self.index())
        } else {
            place(b, n).1
        }
    }
    pub fn root(&self, level: usize, w: &[u64]) -> Dg {
        match self {
            Trees::Keyed(k) | Trees::Bare(k) => kh(&kx(k, 31), w),
            Trees::Plain(dom) => prefixed(Use::Root, level as u64, 0, dom, w),
        }
    }
}
/// k[0] in the even lanes and k[1] in the odd ones
pub fn sides(k: &[Dg; 2]) -> [V; 8] {
    std::array::from_fn(|i| V::splat64(k[0][i / 2] >> (32 * (i & 1)) & 0xffff_ffff | k[1][i / 2] >> (32 * (i & 1)) << 32))
}

/// The transcript, on values.
#[derive(Clone)]
pub struct Transcript {
    pub state: Dg,
    pub trees: Trees,
    kt: Dg,
    step: usize,
    last: Last,
    /// with plain calls: the input of the step so far, if the next message extends it
    open: Option<Vec<u64>>,
}
impl Transcript {
    /// Keyed calls. The state starts as the registry key.
    pub fn new(word: u64, key: &Dg) -> Transcript {
        let [km, kt] = keys(word, key);
        Transcript { state: *key, trees: Trees::Keyed(km), kt, step: 0, last: Last::default(), open: None }
    }
    /// Plain calls, for the shape with digest dom.
    pub fn plain(dom: &Dg, key: &Dg) -> Transcript {
        Transcript { state: *key, trees: Trees::Plain(*dom), kt: *dom, step: 0, last: Last::default(), open: None }
    }
    /// Hashes w into the state. A keyed step takes 124 words. A plain step takes messages until its last block holds four
    /// words or more, or its chunk is full.
    pub fn absorb(&mut self, mut w: &[u64]) {
        if self.trees.keyed() {
            for c in w.chunks(124) {
                self.step += 1;
                self.last = blake3(&kx(&self.kt, self.step), KEYED, bytes_of(&[&self.state, c].concat()));
                self.state = fed(false, self.step, 0).map_or_else(|| self.last.digest(), |w| w[..4].try_into().unwrap());
            }
            return;
        }
        while !w.is_empty() {
            let mut m = self.open.take().unwrap_or_else(|| {
                self.step += 1;
                [&prefix(Use::Step, self.step as u64, 0, &self.kt)[..], &self.state].concat()
            });
            let n = w.len().min(128 - m.len());
            m.extend(&w[..n]);
            w = &w[n..];
            self.last = blake3(&IVW, 0, bytes_of(&m));
            self.state = self.last.digest();
            self.open = (1..4).contains(&(m.len() % 8)).then_some(m);
        }
    }
    /// Hashes the statement; with plain calls, a zero word follows it.
    pub fn statement(&mut self, x: &[u64; 8]) {
        self.absorb(&[&x[..], &[0][..!self.trees.keyed() as usize]].concat())
    }
    pub fn challenge(&self) -> F {
        F::at(&self.state)
    }
    /// Further digest i >= 1 of the last step: the first half of output block i, or the plain hash of the state and i, which ends the step.
    pub fn more(&mut self, i: u64) -> Dg {
        if self.trees.keyed() {
            return fed(false, self.step, i).map_or_else(|| self.last.block(i)[0], |w| w[..4].try_into().unwrap());
        }
        self.open = None;
        prefixed(Use::Challenge, self.step as u64, 0, &self.kt, &[&self.state[..], &[i]].concat())
    }
    /// At least n words: the state, then whole output blocks or further digests.
    pub fn squeeze(&mut self, n: usize) -> Vec<u64> {
        let mut w = self.state.to_vec();
        for i in 1.. {
            if w.len() >= n {
                break;
            }
            if self.trees.keyed() {
                w.extend(fed(false, self.step, i).map_or_else(|| self.last.block(i).concat(), |w| w.to_vec()));
            } else {
                w.extend(self.more(i));
            }
        }
        w
    }
    /// The least nonce from start on such that absorbing w and the nonce leaves g low zero bits in the state.
    pub fn grind(&self, w: &[u64], g: usize, start: u64) -> Option<u64> {
        let mut t = self.clone();
        t.absorb(&[w, &[0]].concat());
        if fed(false, t.step, 0).is_some() {
            return (t.state[0] & ((1 << g) - 1) == 0).then_some(start);
        }
        crate::par::search(start, 1 << g, || grind(&t.last, g, start))
    }
}
/// The least value from start on (a multiple of 2^32) of the last message word that gives g low zero bits. It gives up after 2^(g + 8) tries.
pub fn grind(c: &Last, g: usize, start: u64) -> Option<u64> {
    assert!(g <= 24);
    let (k, mask, p) = (bcast(&c.k), V::splat32((1 << g) - 1), (c.lf & 255) as usize / 4 - 2);
    let m: [V; 16] = std::array::from_fn(|i| V::splat32((c.m[i / 2] >> (32 * (i & 1))) as u32));
    // runs of 1,024 values are handed out in order, and those after a hit are skipped
    let (best, end) = (AtomicU64::new(u64::MAX), start + (1 << (g + 8)));
    for first in (start..end).step_by(1 << 18) {
        crate::par::each_with(
            256,
            || m,
            |m, i| {
                let from = first + 1024 * i as u64;
                for n in (from..end.min(from + 1024)).step_by(16).take_while(|n| *n < best.load(Relaxed)) {
                    (m[p], m[p + 1]) = count16(n);
                    let mut o = k;
                    chain16(&mut o, m, c.lf | ROOT << 32);
                    let z = o[0].zero_lanes32(mask);
                    if z != 0 {
                        best.fetch_min(n + z.trailing_zeros() as u64, Relaxed);
                    }
                }
            },
        );
        if best.load(Relaxed) < u64::MAX {
            return Some(best.into_inner());
        }
    }
    None
}
/// Fills o with the output of the keyed hash of the word stream, in an order of our own: the prover's coins.
pub fn prg_fill(seed: &Dg, stream: u64, o: &mut [u64]) {
    let (k, mut m) = (bcast(seed), [V::zero(); 16]);
    (m[0], m[1]) = (V::splat32(stream as u32), V::splat32((stream >> 32) as u32));
    for (i, c) in o.chunks_mut(128).enumerate() {
        let (lo, hi) = count16(16 * i as u64);
        let r = compress16(&k, &m, lo, hi, lf(8, START | END | ROOT | KEYED));
        let r: [u64; 128] = unsafe { std::mem::transmute(r) };
        c.copy_from_slice(&r[..c.len()]);
    }
}
pub fn prg(seed: &Dg, stream: u64, n: usize) -> Vec<u64> {
    let mut o = vec![0; n];
    prg_fill(seed, stream, &mut o);
    o
}
/// A seed from the operating system.
pub fn os_seed() -> Dg {
    let mut b = [0u8; 32];
    std::io::Read::read_exact(&mut std::fs::File::open("/dev/urandom").unwrap(), &mut b).unwrap();
    words_from(&b).try_into().unwrap()
}

const IV2: [u64; 8] = [
    0x6a09e667f3bcc908,
    0xbb67ae8584caa73b,
    0x3c6ef372fe94f82b,
    0xa54ff53a5f1d36f1,
    0x510e527fade682d1,
    0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b,
    0x5be0cd19137e2179,
];
const SIGMA: [u64; 10] = [
    0x0123456789abcdef,
    0xea489fd61c02b753,
    0xb8c052fdae367194,
    0x7931dcbe265a40f8,
    0x905724afe1bc683d,
    0x2c6a0b834d75fe19,
    0xc51fed4a0763928b,
    0xdb7ec13950f4862a,
    0x6fe9b308c2d714a5,
    0xa2847615fb9e3cd0,
];
/// BLAKE2b with 32 bytes of output and no key; p is the first word of the personalization. m is not empty.
pub fn blake2b(p: u64, m: &[u64]) -> Dg {
    blake2b_n(p, m, 32)[..4].try_into().unwrap()
}
/// The same with 64 bytes of output.
pub fn blake2b_512(p: u64, m: &[u64]) -> [u64; 8] {
    blake2b_n(p, m, 64)
}
fn blake2b_n(p: u64, m: &[u64], bytes: u64) -> [u64; 8] {
    let mut h = IV2;
    h[0] ^= 0x01010000 | bytes;
    h[6] ^= p;
    let n = m.len().div_ceil(16);
    for (i, c) in m.chunks(16).enumerate() {
        let mut v: [u64; 16] = std::array::from_fn(|j| if j < 8 { h[j] } else { IV2[j - 8] });
        v[12] ^= 8 * (16 * i + c.len()) as u64;
        if i + 1 == n {
            v[14] = !v[14];
        }
        for r in 0..12 {
            for (j, &[a, b, cc, d]) in GI.iter().enumerate() {
                for (u, r1, r2) in [(0, 32, 24), (1, 16, 63)] {
                    let w = c.get((SIGMA[r % 10] >> (60 - 8 * j - 4 * u) & 15) as usize).copied().unwrap_or(0);
                    v[a] = v[a].wrapping_add(v[b]).wrapping_add(w);
                    v[d] = (v[d] ^ v[a]).rotate_right(r1);
                    v[cc] = v[cc].wrapping_add(v[d]);
                    v[b] = (v[b] ^ v[cc]).rotate_right(r2);
                }
            }
        }
        for j in 0..8 {
            h[j] ^= v[j] ^ v[j + 8];
        }
    }
    h
}

/// A stream under a key of 512 bits. Block i is BLAKE2b-512 of the empty message with that key, the salt (i, length of the stream in bytes) and the personalization "F" and tag.
#[derive(Clone)]
pub struct Stream {
    key: [u64; 8],
    len: u64,
    person: [u64; 2],
}
impl Stream {
    /// A stream of n words.
    pub fn new(key: &[u64; 8], tag: &str, n: usize) -> Stream {
        let mut p = [0u8; 16];
        p[0] = b'F';
        p[1..1 + tag.len()].copy_from_slice(tag.as_bytes());
        Stream { key: *key, len: 8 * n as u64, person: words_from(&p).try_into().unwrap() }
    }
    /// Word w of the blocks i0 .. i0 + 8, one block a lane.
    #[cfg(not(target_arch = "aarch64"))]
    #[inline(always)]
    pub fn blocks8(&self, i0: u64) -> [V; 8] {
        let b = V::splat64;
        let m: [V; 16] = std::array::from_fn(|i| if i < 8 { b(self.key[i]) } else { V::zero() });
        let par = [0x0101_4040, 0, 0, 0, 0, self.len, self.person[0], self.person[1]];
        let mut h: [V; 8] = std::array::from_fn(|i| b(IV2[i] ^ par[i]));
        h[4] = h[4].xor(b(i0).add64(V::from_words([0, 1, 2, 3, 4, 5, 6, 7])));
        let mut v: [V; 16] =
            std::array::from_fn(|i| if i < 8 { h[i] } else { b(IV2[i - 8] ^ [0, 0, 0, 0, 128, 0, !0, 0][i - 8]) });
        macro_rules! g {
            ($r:expr, $($j:expr),*) => { $(
                let [a, b, c, d] = GI[$j];
                v[a] = v[a].add64(v[b]).add64(m[(SIGMA[$r] >> (60 - 8 * $j) & 15) as usize]);
                v[d] = v[d].xor(v[a]).ror64::<32>();
                v[c] = v[c].add64(v[d]);
                v[b] = v[b].xor(v[c]).ror64::<24>();
                v[a] = v[a].add64(v[b]).add64(m[(SIGMA[$r] >> (56 - 8 * $j) & 15) as usize]);
                v[d] = v[d].xor(v[a]).ror64::<16>();
                v[c] = v[c].add64(v[d]);
                v[b] = v[b].xor(v[c]).ror64::<63>();
            )* };
        }
        macro_rules! round {
            ($($r:expr),*) => { $( g!($r, 0, 1, 2, 3, 4, 5, 6, 7); )* };
        }
        round!(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1);
        std::array::from_fn(|i| h[i].xor3(v[i], v[i + 8]))
    }
    /// Word w of the blocks i0 and i0 + 1, one block a lane, and with THIRD the block i2, from the integer unit.
    #[cfg(target_arch = "aarch64")]
    #[inline(never)]
    fn blocks3<const THIRD: bool>(&self, i0: u64, i2: u64) -> ([X; 8], [u64; 8]) {
        let n: [u64; 16] = std::array::from_fn(|i| if i < 8 { self.key[i] } else { 0 });
        let par = [0x0101_4040, 0, 0, 0, 0, self.len, self.person[0], self.person[1]];
        let mut k: [u64; 8] = std::array::from_fn(|i| IV2[i] ^ par[i]);
        let (m, mut h) = (n.map(X::splat), k.map(X::splat));
        (h[4], k[4]) = (h[4].xor(X::new(i0, i0 + 1)), k[4] ^ i2);
        let mut u: [u64; 16] =
            std::array::from_fn(|i| if i < 8 { k[i] } else { IV2[i - 8] ^ [0, 0, 0, 0, 128, 0, !0, 0][i - 8] });
        let mut v: [X; 16] = std::array::from_fn(|i| if i < 8 { h[i] } else { X::splat(u[i]) });
        macro_rules! half {
            ($r:expr, $at:expr, $s:expr, $t:expr, $($g:expr),*) => {
                $( let ([a, b, _, _], j) = (GI[$g], (SIGMA[$r] >> ($at - 8 * $g) & 15) as usize);
                   (v[a], u[a]) = (v[a].add64(v[b]).add64(m[j]), u[a].wrapping_add(u[b]).wrapping_add(n[j])); )*
                $( let [a, _, _, d] = GI[$g];
                   (v[d], u[d]) = (v[d].xor(v[a]).ror64::<$s>(), (u[d] ^ u[a]).rotate_right($s)); )*
                $( let [_, b, c, d] = GI[$g];
                   (v[c], u[c]) = (v[c].add64(v[d]), u[c].wrapping_add(u[d]));
                   (v[b], u[b]) = (v[b].xor(v[c]).ror64::<$t>(), (u[b] ^ u[c]).rotate_right($t)); )*
            };
        }
        macro_rules! round {
            ($($r:expr),*) => { $(
                half!($r, 60, 32, 24, 0, 1, 2, 3);
                half!($r, 56, 16, 63, 0, 1, 2, 3);
                half!($r, 60, 32, 24, 4, 5, 6, 7);
                half!($r, 56, 16, 63, 4, 5, 6, 7);
            )* };
        }
        round!(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1);
        (
            std::array::from_fn(|i| h[i].xor3(v[i], v[i + 8])),
            std::array::from_fn(|i| if THIRD { k[i] ^ u[i] ^ u[i + 8] } else { 0 }),
        )
    }
    #[cfg(target_arch = "aarch64")]
    #[inline(always)]
    pub fn blocks8(&self, i0: u64) -> [V; 8] {
        let (a, b, c) =
            (self.blocks3::<true>(i0, i0 + 6), self.blocks3::<true>(i0 + 2, i0 + 7), self.blocks3::<false>(i0 + 4, 0));
        std::array::from_fn(|w| V([a.0[w], b.0[w], c.0[w], X::new(a.1[w], b.1[w])]))
    }
    pub fn block(&self, i: u64) -> [u64; 8] {
        self.blocks8(i).map(|w| w.words()[0])
    }
    pub fn words(&self) -> Vec<u64> {
        let n = self.len as usize / 8;
        let group = |i: usize| {
            let o = self.blocks8(8 * i as u64).map(V::words);
            (0..64).map(move |j| o[j % 8][j / 8])
        };
        (0..n.div_ceil(64)).flat_map(group).take(n).collect()
    }
}

/// Keccak's round constants.
pub const RC: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808a,
    0x8000000080008000,
    0x000000000000808b,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008a,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000a,
    0x000000008000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];
/// The rotation of lane x + 5 y.
pub const RHO: [u32; 25] = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];
/// The last n rounds of Keccak-f[1600]; lane x + 5 y is a[x + 5 y].
pub fn keccak_p(a: &mut [u64; 25], n: usize) {
    for rc in &RC[24 - n..] {
        let c: [u64; 5] = std::array::from_fn(|x| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]);
        let mut b = [0u64; 25];
        for i in 0..25 {
            let (x, y) = (i % 5, i / 5);
            b[y + 5 * ((2 * x + 3 * y) % 5)] = (a[i] ^ c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1)).rotate_left(RHO[i]);
        }
        for i in 0..25 {
            a[i] = b[i] ^ (!b[i / 5 * 5 + (i + 1) % 5] & b[i / 5 * 5 + (i + 2) % 5]);
        }
        a[0] ^= rc;
    }
}
/// A sponge with rate in bytes, n rounds and domain byte d.
pub fn sponge(rate: usize, n: usize, d: u8, m: &[u8], out: usize) -> Vec<u8> {
    let mut p = m.to_vec();
    p.push(d);
    p.resize(p.len().div_ceil(rate) * rate, 0);
    *p.last_mut().unwrap() ^= 0x80;
    let (mut a, mut o) = ([0u64; 25], vec![]);
    for b in p.chunks(rate) {
        a.iter_mut().zip(words_from(b)).for_each(|(x, y)| *x ^= y);
        keccak_p(&mut a, n);
    }
    loop {
        o.extend(&bytes_of(&a)[..rate]);
        if o.len() >= out {
            o.truncate(out);
            return o;
        }
        keccak_p(&mut a, n);
    }
}
pub fn shake256(m: &[u8], out: usize) -> Vec<u8> {
    sponge(136, 24, 0x1f, m, out)
}
pub fn shake128(m: &[u8], out: usize) -> Vec<u8> {
    sponge(168, 24, 0x1f, m, out)
}
pub fn turboshake128(m: &[u8], d: u8, out: usize) -> Vec<u8> {
    sponge(168, 12, d, m, out)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn hex(b: &[u8]) -> String {
        b.iter().map(|x| format!("{x:02x}")).collect()
    }
    #[test]
    fn vectors() {
        // from the test vectors of BLAKE3: input byte i is i mod 251
        let inp = |n: usize| (0..n).map(|i| (i % 251) as u8).collect::<Vec<u8>>();
        let key: Dg = words_from(b"whats the Elvish word for friend").try_into().unwrap();
        assert_eq!(plain(b"abc"), [0x33514638acb33764, 0xb58d3a27753bb6ff, 0x03db795d4658c548, 0x859dbdd56c9c35fd]);
        assert_eq!(hex(bytes_of(&plain(&inp(102400)))), "bc3e3d41a1146b069abffad3c0d44860cf664390afce4d9661f7902e7943e085");
        assert_eq!(
            hex(bytes_of(&blake3(&key, KEYED, &inp(1025)).digest())),
            "357dc55de0c7e382c900fd6e320acc04146be01db6a8ce7210b7189bd664ea69"
        );
        let ctx = context_key("BLAKE3 2019-12-27 16:29:52 test vectors context");
        assert_eq!(
            hex(bytes_of(&blake3(&ctx, DERIVE_MATERIAL, &inp(0)).digest())),
            "2cc39783c223154fea8dfb7c1b1660f2ac2dcbd1c1de8277b0b0dd39b7e50d7d"
        );
        assert_eq!(hex(&shake256(b"", 16)), "46b9dd2b0ba88d13233b3feb743eeb24");
        assert_eq!(hex(&turboshake128(b"", 0x1f, 16)), "1e415f1c5983aff2169217277d17bb53");
        assert_eq!(hex(bytes_of(&blake2b(0, &[0]))), "81e47a19e6b29b0a65b9591762ce5143ed30d0261e5d24a3201752506b20f15c");
    }
    #[test]
    fn stream() {
        // hashlib.blake2b(key=bytes(range(64)), salt=(9, 800 as words), person=b"Fsalt")
        let key = words_from(&(0..64).collect::<Vec<u8>>()).try_into().unwrap();
        assert_eq!(Stream::new(&key, "salt", 100).words()[72], 0xc0957e49321ff4a6);
    }
    #[test]
    fn grinding() {
        let mut t = Transcript::new(proof_word(1, 2), &[1, 2, 3, 4]);
        let w: Vec<u64> = (0..597).collect();
        let n = t.grind(&w, 12, 1 << 40).unwrap();
        t.absorb(&[&w[..], &[n]].concat());
        assert_eq!(t.state[0] & 4095, 0);
    }
}
