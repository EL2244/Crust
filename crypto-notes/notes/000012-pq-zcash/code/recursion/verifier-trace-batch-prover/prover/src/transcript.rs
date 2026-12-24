//! Tweaks, the transcript, leaves and trees (end of Section B). The transcript counts its own calls, and `root_of` returns the number of calls it makes.
use crate::{shape::*, Dg, F};
use base::hash::*;
use std::arch::x86_64::*;
pub const LEAF: u64 = 0; pub const NODE: u64 = 1; pub const ROOT: u64 = 2; pub const TRANSCRIPT: u64 = 3;
/// tier (6) | kind (2) | level (4) | shape (8) | step or height (12) | index (32)
#[derive(Clone, Copy)]
pub struct Tweaks { pub tier: u64, pub shape: u64 }
impl Tweaks { pub fn at(&self, kind: u64, level: usize, step: usize, index: usize) -> u64 {
    debug_assert!(level < 16 && step < 4096 && index < 1 << 32); self.tier << 58 | kind << 56 | (level as u64) << 52 | self.shape << 44 | (step as u64) << 32 | index as u64 } }
pub struct Transcript { pub tw: Tweaks, st: Dg, key: Dg, msg: [u64; 8], step: usize, pub calls: usize }
impl Transcript {
    pub fn new(tw: Tweaks, digest: Dg) -> Self { Transcript { tw, st: digest, key: [0; 4], msg: [0; 8], step: 0, calls: 0 } }
    fn tweak(&self, squeeze: usize) -> u64 { self.tw.at(TRANSCRIPT, 0, 0, self.step << 8 | squeeze) }
    /// One round's message, padded with zeros.
    pub fn absorb(&mut self, w: &[u64]) { for c in w.chunks(8) { self.step += 1; self.key = self.st; self.msg = [0; 8]; self.msg[..c.len()].copy_from_slice(c); self.st = self.block(0); } }
    /// Output block s of the last call.
    pub fn block(&mut self, s: usize) -> Dg { self.calls += 1; h(self.tweak(s), &self.key, &self.msg) }
    pub fn chal(&self) -> F { F([self.st[0], self.st[1], self.st[2]]) }
    pub fn round(&mut self, m: &[F]) -> F { self.absorb(&m.iter().flat_map(|x| x.0).collect::<Vec<_>>()); self.chal() }
    /// eta, theta and the weight keys, from blocks 0 to 3
    pub fn keys(&mut self) -> (F, F, [u64; 8]) { let (a, b, c) = (self.block(1), self.block(2), self.block(3)); (self.chal(), F([a[0], a[1], a[2]]), std::array::from_fn(|i| if i < 4 { b[i] } else { c[i - 4] })) }
    /// The query round. Block 0 holds the grinding bits in word 0 and gamma in words 1 to 3; each later word holds 64 / d indices.
    pub fn queries(&mut self, sh: &Shape, l: usize) -> (bool, F, Vec<usize>) { let v = sh.lv[l]; let per = 64 / v.d;
        let w: Vec<u64> = (1..=sh.index_blocks(l)).flat_map(|s| self.block(s)).collect();
        (self.st[0] & ((1 << v.g) - 1) == 0, F([self.st[1], self.st[2], self.st[3]]), (0..v.t).map(|j| j << v.d | (w[j / per] >> (v.d * (j % per))) as usize & ((1 << v.d) - 1)).collect()) }
    /// The least nonce below 2^(g + 8) that zeroes g grinding bits when it follows the words w.
    pub fn grind(&self, w: &[u64], g: u32) -> Option<u64> { let mut t = Transcript { ..*self }; let cut = w.len() / 8 * 8; t.absorb(&w[..cut]); t.step += 1;
        let mut m = [0u64; 8]; m[..w.len() - cut].copy_from_slice(&w[cut..]); let (p, tw) = (2 * (w.len() - cut), t.tweak(0));
        unsafe { let mm: [i32; 16] = std::mem::transmute(m); let mut mv = mm.map(|x| _mm512_set1_epi32(x)); let (k, mask) = (bcast(&t.st), _mm512_set1_epi32((1 << g) - 1));
            let (lo, hi) = (_mm512_set1_epi32(tw as i32), _mm512_set1_epi32((tw >> 32) as i32));
            for n in (0..1u64 << (g + 8)).step_by(16) { (mv[p], mv[p + 1]) = tw16(n);
                let z = _mm512_testn_epi32_mask(compress16(&k, &mv, lo, hi)[0], mask); if z != 0 { return Some(n + z.trailing_zeros() as u64); } } }
        None }
}
/// Leaves given as rows of words, sixteen at a time: the chain from the zero key. index[i] goes into the tweaks of leaf i.
pub fn leaves(tw: Tweaks, l: usize, data: &[&[u64]], index: &[usize]) -> Vec<Dg> { let mut o = Vec::with_capacity(data.len());
    for (d, x) in data.chunks(16).zip(index.chunks(16)) { unsafe {
        let ix: [u32; 16] = std::array::from_fn(|i| x[i.min(x.len() - 1)] as u32); let lo = _mm512_loadu_si512(ix.as_ptr() as _); let mut k = [_mm512_setzero_si512(); 8];
        for s in 0..d[0].len() / 8 { let mut m: [V; 16] = std::array::from_fn(|i| _mm512_loadu_si512(d[i.min(d.len() - 1)][8 * s..8 * s + 8].as_ptr() as _)); transpose16(&mut m);
            let r = compress16(&k, &m, lo, _mm512_set1_epi32((tw.at(LEAF, l, s, 0) >> 32) as i32)); k.copy_from_slice(&r[..8]); }
        o.extend_from_slice(&digests(&k)[..d.len()]); } } o }
/// Sixteen digests from their eight word vectors.
#[inline] pub unsafe fn digests(k: &[V; 8]) -> [Dg; 16] { let mut m: [V; 16] = std::array::from_fn(|i| k[i & 7]); transpose16(&mut m);
    m.map(|x| std::mem::transmute(_mm512_castsi512_si256(x))) }
/// n calls with the inputs cells(i) and the tweaks hi << 32 | index(i)
fn calls(n: usize, hi: u64, cells: impl Fn(usize) -> [Dg; 3], index: impl Fn(usize) -> usize) -> Vec<Dg> { let mut o = Vec::with_capacity(n + 15);
    for i0 in (0..n).step_by(16) { unsafe { let c: [[Dg; 3]; 16] = std::array::from_fn(|i| cells((i0 + i).min(n - 1))); let ix: [u32; 16] = std::array::from_fn(|i| index((i0 + i).min(n - 1)) as u32);
        let mut k: [V; 16] = std::array::from_fn(|i| _mm512_castsi256_si512(_mm256_loadu_si256(c[i][0].as_ptr() as _))); let mut m: [V; 16] = std::array::from_fn(|i| _mm512_loadu_si512(c[i][1..].as_ptr() as _));
        transpose16(&mut k); transpose16(&mut m); let r = compress16(k[..8].try_into().unwrap(), &m, _mm512_loadu_si512(ix.as_ptr() as _), _mm512_set1_epi32(hi as i32));
        o.extend_from_slice(&digests(r[..8].try_into().unwrap())); } } o.truncate(n); o }
fn chain(tw: Tweaks, l: usize, roots: &[Dg]) -> Dg { roots.chunks(2).enumerate().fold([0; 4], |s, (j, r)| h3(tw.at(ROOT, l, j, 0), &s, &r[0], r.get(1).unwrap_or(&[0; 4]))) }
/// The trees of one oracle. Node j of height h in stratum s has the index s 2^d + j. The prover fills cells without a child with zeros.
pub struct Trees { d: usize, layers: Vec<Vec<Dg>>, pub root: Dg }
impl Trees {
    pub fn new(tw: Tweaks, l: usize, d: usize, leaves: Vec<Dg>) -> Trees { let (t, mut w) = (leaves.len() >> d, 1usize << d); let mut layers = vec![leaves];
        while w > 1 { let (u, b) = (w.div_ceil(3), layers.last().unwrap());
            let n = calls(t * u, tw.at(NODE, l, layers.len(), 0) >> 32, |i| std::array::from_fn(|c| if 3 * (i % u) + c < w { b[i / u * w + 3 * (i % u) + c] } else { [0; 4] }), |i| (i / u) << d | i % u);
            layers.push(n); w = u; }
        let root = chain(tw, l, layers.last().unwrap()); Trees { d, layers, root } }
    /// The two other cells at each height.
    pub fn path(&self, x: usize, o: &mut Vec<u64>) { let (s, mut j, mut w) = (x >> self.d, x & ((1 << self.d) - 1), 1usize << self.d);
        for b in &self.layers[..self.layers.len() - 1] { for c in j / 3 * 3..j / 3 * 3 + 3 { if c != j { o.extend(if c < w { b[s * w + c] } else { [0; 4] }); } } j /= 3; w = w.div_ceil(3); } }
}
/// The root that openings (leaf, then path) at the indices x lead to, and the calls made.
pub fn root_of(tw: Tweaks, sh: &Shape, l: usize, open: &[&[u64]], x: &[usize]) -> (Dg, usize) { let (d, n) = (sh.lv[l].d, sh.leaf(l));
    let mut cur = leaves(tw, l, &open.iter().map(|o| &o[..n]).collect::<Vec<_>>(), x); let mut j: Vec<usize> = x.iter().map(|x| x & ((1 << d) - 1)).collect();
    for ht in 0..height(d) { let sib = |i: usize, c: usize| -> Dg { open[i][n + 8 * ht + 4 * c..][..4].try_into().unwrap() };
        cur = calls(x.len(), tw.at(NODE, l, ht + 1, 0) >> 32, |i| { let p = j[i] % 3; std::array::from_fn(|c| if c == p { cur[i] } else { sib(i, c - (c > p) as usize) }) }, |i| i << d | j[i] / 3);
        for v in &mut j { *v /= 3; } }
    (chain(tw, l, &cur), x.len() * (n / 8 + height(d)) + x.len().div_ceil(2)) }
