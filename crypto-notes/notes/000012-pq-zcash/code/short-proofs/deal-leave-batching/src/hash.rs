//! Tweaks, trees and the transcript (Section B.5), and the level-0 commitment.
use crate::class::LEVELS;
use crate::large::{bytes, read_f, F};
use crate::small::*;
use prover::hash::{compress16, h, transpose16, tw16};
pub use prover::hash::Dg;
use std::arch::x86_64::*;
use std::cell::Cell;

pub const LEAF: u64 = 1;
pub const NODE: u64 = 2;
pub const ROOT: u64 = 3;
pub const TRANSCRIPT: u64 = 4;
/// Trees 0 to 7 belong to the servers, tree 8 holds the quotients, and trees 9 to 11 are levels 1 to 3.
pub const QUOTIENTS: u64 = 8;
/// kind (4 bits) | class (8) | tree (4) | step (16) | index (32)
pub fn tweak(kind: u64, class: u8, tree: u64, step: usize, index: usize) -> u64 {
    kind << 60 | (class as u64) << 52 | tree << 48 | (step as u64) << 32 | index as u64
}
thread_local! { pub static CALLS: Cell<usize> = const { Cell::new(0) }; }
fn count(n: usize) {
    CALLS.with(|c| c.set(c.get() + n));
}
pub static ZERO: [u8; 64] = [0; 64];

/// Sixteen calls of h at once, with word i of all keys, messages or digests in vector i.
#[inline(always)]
unsafe fn h16(k: &[V; 8], m: &[V; 16], tlo: V, thi: V) -> [V; 8] {
    let o = compress16(k, m, tlo, thi);
    std::array::from_fn(|i| o[i])
}
/// n chains of nb calls. Chain i starts from the 32 bytes at key(i), and call c takes the 64 bytes at block(i, c).
pub fn chains(
    n: usize,
    nb: usize,
    key: impl Fn(usize) -> *const u8,
    block: impl Fn(usize, usize) -> *const u8,
    tw: impl Fn(usize, usize) -> u64,
    mut out: impl FnMut(usize, Dg),
) {
    count(n * nb);
    for i0 in (0..n).step_by(16) {
        unsafe {
            let ix: [usize; 16] = std::array::from_fn(|l| (i0 + l).min(n - 1));
            let mut s = ix.map(|i| _mm512_maskz_loadu_epi64(15, key(i) as _));
            transpose16(&mut s);
            let mut k: [V; 8] = std::array::from_fn(|i| s[i]);
            for c in 0..nb {
                let mut m = ix.map(|i| ld(block(i, c)));
                transpose16(&mut m);
                let t = ix.map(|i| tw(i, c));
                k = h16(
                    &k,
                    &m,
                    std::mem::transmute(t.map(|x| x as u32)),
                    std::mem::transmute(t.map(|x| (x >> 32) as u32)),
                );
            }
            s[..8].copy_from_slice(&k);
            transpose16(&mut s);
            for l in 0..16.min(n - i0) {
                out(i0 + l, std::mem::transmute(_mm512_castsi512_si256(s[l])));
            }
        }
    }
}
pub fn height(d: usize) -> usize {
    let (mut w, mut h) = (1usize << d, 0);
    while w > 1 {
        w = w.div_ceil(3);
        h += 1;
    }
    h
}
pub fn chain_roots(class: u8, tree: u64, r: &[Dg]) -> Dg {
    count(r.len().div_ceil(2));
    r.chunks(2).enumerate().fold([0; 4], |s, (i, c)| {
        prover::hash::h3(tweak(ROOT, class, tree, 0, i), &s, &c[0], c.get(1).unwrap_or(&[0; 4]))
    })
}
/// One ternary tree for each stratum. lv[h] lists the digests at height h, with each stratum padded to a multiple of
/// three.
#[derive(Clone, Default)]
pub struct Tree {
    lv: Vec<(usize, Vec<Dg>)>,
    d: usize,
    pub root: Dg,
}
impl Tree {
    pub fn new(class: u8, tree: u64, d: usize, leaves: &[Dg]) -> Tree {
        let t = leaves.len() >> d;
        let mut w = 1usize << d;
        let pad = |w: usize| if w > 1 { w.div_ceil(3) * 3 } else { 1 };
        let mut cur = vec![[0; 4]; t * pad(w)];
        for (o, c) in leaves.chunks(w).enumerate() {
            cur[o * pad(w)..][..w].copy_from_slice(c);
        }
        let mut lv = vec![];
        while w > 1 {
            let n = w.div_ceil(3);
            let mut nx = vec![[0; 4]; t * pad(n)];
            let (p, hh) = (cur.as_ptr() as *const u8, lv.len() + 1);
            chains(
                t * n,
                1,
                |i| unsafe { p.add(96 * i) },
                |i, _| unsafe { p.add(96 * i + 32) },
                |i, _| tweak(NODE, class, tree, hh, (i / n) << 8 | i % n),
                |i, d| nx[i / n * pad(n) + i % n] = d,
            );
            lv.push((3 * n, std::mem::replace(&mut cur, nx)));
            w = n;
        }
        let root = chain_roots(class, tree, &cur);
        lv.push((1, cur));
        Tree { lv, d, root }
    }
    pub fn path(&self, x: usize, out: &mut Vec<u8>) {
        let (o, mut j) = (x >> self.d, x & ((1 << self.d) - 1));
        for (w, l) in &self.lv[..self.lv.len() - 1] {
            for e in 0..3 {
                if e != j % 3 {
                    out.extend(bytes(&l[o * w + j / 3 * 3 + e]));
                }
            }
            j /= 3;
        }
    }
    pub fn stratum_roots(&self) -> &[Dg] {
        &self.lv.last().unwrap().1
    }
}
/// The root that one opening in each stratum gives. An opening is a leaf of nb blocks, a salt if salted, and a path.
pub fn opened_root(class: u8, tree: u64, d: usize, xs: &[usize], nb: usize, salted: bool, open: &[u8]) -> Dg {
    let (s, hh) = (64 * nb + 32 * salted as usize, height(d));
    let (len, p) = (s + 64 * hh, open.as_ptr());
    assert_eq!(open.len(), len * xs.len());
    let mut cur = vec![[0u64; 4]; xs.len()];
    chains(
        xs.len(),
        nb,
        |i| if salted { unsafe { p.add(i * len + 64 * nb) } } else { ZERO.as_ptr() },
        |i, c| unsafe { p.add(i * len + 64 * c) },
        |i, c| tweak(LEAF, class, tree, c, xs[i]),
        |i, d| cur[i] = d,
    );
    let mut j: Vec<usize> = xs.iter().map(|x| x & ((1 << d) - 1)).collect();
    for l in 0..hh {
        let mut cells = vec![0u8; 96 * xs.len()];
        for (i, c) in cells.chunks_mut(96).enumerate() {
            let (sib, e) = (&open[i * len + s + 64 * l..][..64], 32 * (j[i] % 3));
            c[..e].copy_from_slice(&sib[..e]);
            c[e..e + 32].copy_from_slice(bytes(&cur[i]));
            c[e + 32..].copy_from_slice(&sib[e..]);
            j[i] /= 3;
        }
        let q = cells.as_ptr();
        chains(
            xs.len(),
            1,
            |i| unsafe { q.add(96 * i) },
            |i, _| unsafe { q.add(96 * i + 32) },
            |i, _| tweak(NODE, class, tree, l + 1, i << 8 | j[i]),
            |i, d| cur[i] = d,
        );
    }
    chain_roots(class, tree, &cur)
}

/// A level-0 oracle. Its rows come in groups of 64, and fill(g, p, out) gives the symbols p to p + 15 of group g. They
/// vanish from 256 * used on.
/// A column lists, group by group, the low bytes and then the high bytes of its symbols. With half, the last group has
/// 32 rows.
pub struct Rows<'a> {
    pub class: u8,
    pub tree: u64,
    pub groups: usize,
    pub half: bool,
    pub used: usize,
    pub fill: &'a dyn Fn(usize, usize, &mut [Kv; 16]),
}
pub const N_0: usize = LEVELS[0].0 << 8;
impl Rows<'_> {
    /// keys[x / 16][w] holds word w of the first keys of 16 leaves
    pub fn commit(&self, mut keys: Vec<[V; 8]>) -> Tree {
        unsafe {
            let mut buf = vec![[Z; 2]; 257 * LEVELS[0].0];
            for g in 0..self.groups {
                let half = self.half && g + 1 == self.groups;
                encode_upper(self.used, &|p, o| (self.fill)(g, p, o), &mut |j, a| {
                    for (b, a) in buf.chunks_mut(257).zip(a) {
                        b[j] = *a;
                        for h in 0..2 {
                            _mm_prefetch::<_MM_HINT_T1>((b.as_ptr().add(j + 1) as *const i8).add(64 * h));
                        }
                    }
                });
                for (o, a) in buf.chunks_mut(257).enumerate() {
                    fft::<false>(a.as_mut_ptr(), 8, 8, 256 * o, 0);
                    for (x, a) in (256 * o..).step_by(16).zip(a.chunks_exact(16)) {
                        let s = &mut keys[x / 16];
                        for p in 0..2 - half as usize {
                            let mut m: [V; 16] = std::array::from_fn(|l| {
                                if half { _mm512_shuffle_i64x2(a[l][0], a[l][1], 0x44) } else { a[l][p] }
                            });
                            transpose16(&mut m);
                            let (l, hi) = tw16(tweak(LEAF, self.class, self.tree, 2 * g + p, x));
                            *s = h16(s, &m, l, hi);
                        }
                    }
                }
            }
            crate::prims::erase(&mut buf);
            let leaves: Vec<Dg> = keys
                .iter()
                .flat_map(|s| {
                    let mut t: [V; 16] = std::array::from_fn(|i| if i < 8 { s[i] } else { Z });
                    transpose16(&mut t);
                    t.map(|x| std::mem::transmute::<_, Dg>(_mm512_castsi512_si256(x)))
                })
                .collect();
            Tree::new(self.class, self.tree, 8, &leaves)
        }
    }
    /// The columns at xs, computed again from the rows.
    pub fn columns(&self, xs: &[usize]) -> Vec<Vec<u8>> {
        let (mut out, w) = (vec![vec![]; xs.len()], low_weights(xs));
        for g in 0..self.groups {
            unsafe {
                let mut c = vec![[Z; 2]; xs.len()];
                encode_upper(self.used, &|p, o| (self.fill)(g, p, o), &mut |j, a| {
                    for ((c, w), x) in c.iter_mut().zip(&w[j * xs.len()..]).zip(xs) {
                        *c = kmad8(*c, w, a[x >> 8])
                    }
                });
                for (o, c) in out.iter_mut().zip(c) {
                    if self.half && g + 1 == self.groups {
                        o.extend(bytes(&[_mm512_shuffle_i64x2(c[0], c[1], 0x44)]))
                    } else {
                        o.extend(bytes(&c))
                    }
                }
            }
        }
        out
    }
}

pub struct Transcript {
    state: Dg,
    class: u8,
    round: usize,
}
/// The challenge of a query round.
pub struct Query {
    pub ok: bool,
    pub xs: Vec<usize>,
    pub delta: F,
}
impl Transcript {
    pub fn new(class: u8) -> Self {
        Transcript { state: [0; 4], class, round: 0 }
    }
    fn upto_last(&self, msg: &[u8]) -> (Dg, [u64; 8], u64) {
        let n = msg.len().div_ceil(64);
        let mut s = self.state;
        for (i, c) in msg.chunks(64).enumerate() {
            let mut b = [0u64; 8];
            crate::large::bytes_mut(&mut b)[..c.len()].copy_from_slice(c);
            let t = tweak(TRANSCRIPT, self.class, 0, self.round, i << 8);
            if i + 1 == n {
                return (s, b, t);
            }
            s = h(t, &s, &b);
        }
        unreachable!()
    }
    fn absorb(&mut self, msg: &[u8], n: usize) -> Vec<Dg> {
        let (s, b, t) = self.upto_last(msg);
        let o: Vec<Dg> = (0..n as u64).map(|i| h(t + i, &s, &b)).collect();
        count(msg.len().div_ceil(64) + n - 1);
        self.state = o[0];
        self.round += 1;
        o
    }
    /// Absorbs a message and draws n elements of F.
    pub fn draw(&mut self, msg: &[u8], n: usize) -> Vec<F> {
        self.absorb(msg, n).iter().map(|d| read_f(bytes(d))).collect()
    }
    pub fn query(&mut self, msg: &[u8], level: usize) -> Query {
        let (t, d, g) = LEVELS[level];
        let per = 64 / d;
        let o = self.absorb(msg, 1 + t.div_ceil(4 * per));
        Query {
            ok: o[0][0] & ((1 << g) - 1) == 0,
            delta: F([o[0][1], o[0][2], o[0][3]]),
            xs: (0..t)
                .map(|i| i << d | (o[1 + i / (4 * per)][i / per % 4] >> (d * (i % per))) as usize & ((1 << d) - 1))
                .collect(),
        }
    }
    /// Sets the last eight bytes of msg to the least nonce below 2^(g + 8) that makes the check bits zero.
    pub fn grind(&self, msg: &mut [u8], level: usize) -> Option<()> {
        let g = LEVELS[level].2;
        let (s, b, t) = self.upto_last(msg);
        let n = msg.len();
        let w = (n - 8) % 64 / 4;
        unsafe {
            let k = prover::hash::bcast(&s);
            let mut m = std::mem::transmute::<_, [i32; 16]>(b).map(|x| _mm512_set1_epi32(x));
            for n0 in (0..1u64 << (g + 8)).step_by(16) {
                (m[w], m[w + 1]) = tw16(n0);
                let o = h16(&k, &m, _mm512_set1_epi32(t as i32), _mm512_set1_epi32((t >> 32) as i32));
                let z = _mm512_testn_epi32_mask(o[0], _mm512_set1_epi32((1 << g) - 1));
                if z != 0 {
                    msg[n - 8..].copy_from_slice(&(n0 + z.trailing_zeros() as u64).to_le_bytes());
                    return Some(());
                }
            }
        }
        None
    }
}
