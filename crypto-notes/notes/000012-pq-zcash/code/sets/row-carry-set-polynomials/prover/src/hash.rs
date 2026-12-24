//! h(t, k, m): first 32 bytes of output block t of keyed BLAKE3 on a 64-byte message = one compression.
//! Merkle trees with caps, and the Fiat-Shamir transcript.
use crate::field::*;
use rayon::prelude::*;
use std::arch::x86_64::*;
pub const IV: [u32; 8] =
    [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19];
pub const PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
pub const GI: [[usize; 4]; 8] = [
    [0, 4, 8, 12],
    [1, 5, 9, 13],
    [2, 6, 10, 14],
    [3, 7, 11, 15],
    [0, 5, 10, 15],
    [1, 6, 11, 12],
    [2, 7, 8, 13],
    [3, 4, 9, 14],
];
/// block length 64; flags CHUNK_START | CHUNK_END | ROOT | KEYED_HASH
pub const LF: u64 = 64 | (27 << 32);
pub const T_TR: u64 = 1;
pub const T_LEAF: u64 = 2;
pub const T_NODE: u64 = 3;
pub const T_ROOT: u64 = 4;
pub const T_POS: u64 = 5;
pub const T_CLOSE: u64 = 6;
/// tweak = tag(4) | aux(14) | index(40); tags 9 to 13 serve the links
pub const fn tweak(tag: u64, aux: u64, idx: u64) -> u64 {
    tag << 54 | aux << 40 | idx
}
const fn sched() -> [[usize; 16]; 7] {
    let mut s = [[0; 16]; 7];
    let mut i = 0;
    while i < 16 {
        s[0][i] = i;
        i += 1;
    }
    let mut r = 1;
    while r < 7 {
        let mut i = 0;
        while i < 16 {
            s[r][i] = s[r - 1][PERM[i]];
            i += 1;
        }
        r += 1;
    }
    s
}
pub const SCHED: [[usize; 16]; 7] = sched();

pub fn compress(k: &Dg, m: &[u64; 8], t: u64, lf: u64) -> Dg {
    let k: [u32; 8] = unsafe { std::mem::transmute(*k) };
    let m: [u32; 16] = unsafe { std::mem::transmute(*m) };
    let mut v = [
        k[0],
        k[1],
        k[2],
        k[3],
        k[4],
        k[5],
        k[6],
        k[7],
        IV[0],
        IV[1],
        IV[2],
        IV[3],
        t as u32,
        (t >> 32) as u32,
        lf as u32,
        (lf >> 32) as u32,
    ];
    macro_rules! g {
        ($r:expr, $g:expr) => {
            let [a, b, c, d] = GI[$g];
            v[a] = v[a].wrapping_add(v[b]).wrapping_add(m[SCHED[$r][2 * $g]]);
            v[d] = (v[d] ^ v[a]).rotate_right(16);
            v[c] = v[c].wrapping_add(v[d]);
            v[b] = (v[b] ^ v[c]).rotate_right(12);
            v[a] = v[a].wrapping_add(v[b]).wrapping_add(m[SCHED[$r][2 * $g + 1]]);
            v[d] = (v[d] ^ v[a]).rotate_right(8);
            v[c] = v[c].wrapping_add(v[d]);
            v[b] = (v[b] ^ v[c]).rotate_right(7);
        };
    }
    macro_rules! r {
        ($r:expr) => {
            g!($r, 0);
            g!($r, 1);
            g!($r, 2);
            g!($r, 3);
            g!($r, 4);
            g!($r, 5);
            g!($r, 6);
            g!($r, 7);
        };
    }
    r!(0);
    r!(1);
    r!(2);
    r!(3);
    r!(4);
    r!(5);
    r!(6);
    let o: [u32; 8] = std::array::from_fn(|i| v[i] ^ v[i + 8]);
    unsafe { std::mem::transmute(o) }
}
pub fn h(t: u64, k: &Dg, m: &[u64; 8]) -> Dg {
    tick(0, 1);
    compress(k, m, t, LF)
}
pub fn h3(t: u64, a: &Dg, b: &Dg, c: &Dg) -> Dg {
    h(t, a, &[b[0], b[1], b[2], b[3], c[0], c[1], c[2], c[3]])
}
pub type V = __m512i;
/// 16 compressions; returns all 16 output words (the XOF block).
#[inline(always)]
pub unsafe fn compress16(k: &[V; 8], m: &[V; 16], tlo: V, thi: V) -> [V; 16] {
    let s = |x: u32| _mm512_set1_epi32(x as i32);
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
        s(64),
        s(27),
    ];
    macro_rules! g {
        ($r:expr, $g:expr) => {
            let [a, b, c, d] = GI[$g];
            v[a] = _mm512_add_epi32(_mm512_add_epi32(v[a], m[SCHED[$r][2 * $g]]), v[b]);
            v[d] = _mm512_ror_epi32(_mm512_xor_si512(v[d], v[a]), 16);
            v[c] = _mm512_add_epi32(v[c], v[d]);
            v[b] = _mm512_ror_epi32(_mm512_xor_si512(v[b], v[c]), 12);
            v[a] = _mm512_add_epi32(_mm512_add_epi32(v[a], m[SCHED[$r][2 * $g + 1]]), v[b]);
            v[d] = _mm512_ror_epi32(_mm512_xor_si512(v[d], v[a]), 8);
            v[c] = _mm512_add_epi32(v[c], v[d]);
            v[b] = _mm512_ror_epi32(_mm512_xor_si512(v[b], v[c]), 7);
        };
    }
    macro_rules! r {
        ($r:expr) => {
            g!($r, 0);
            g!($r, 1);
            g!($r, 2);
            g!($r, 3);
            g!($r, 4);
            g!($r, 5);
            g!($r, 6);
            g!($r, 7);
        };
    }
    r!(0);
    r!(1);
    r!(2);
    r!(3);
    r!(4);
    r!(5);
    r!(6);
    std::array::from_fn(|i| if i < 8 { _mm512_xor_si512(v[i], v[i + 8]) } else { _mm512_xor_si512(v[i], k[i - 8]) })
}
/// tweaks base + i for lanes i (no carry out of the low 32 bits is assumed by callers: index < 2^32)
#[inline(always)]
pub unsafe fn tw16(base: u64) -> (V, V) {
    (
        _mm512_add_epi32(
            _mm512_set1_epi32(base as u32 as i32),
            _mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15),
        ),
        _mm512_set1_epi32((base >> 32) as i32),
    )
}
#[inline(always)]
pub unsafe fn transpose16(x: &mut [V; 16]) {
    let mut a = *x;
    for i in 0..8 {
        let (p, q) = (x[2 * i], x[2 * i + 1]);
        a[2 * i] = _mm512_unpacklo_epi32(p, q);
        a[2 * i + 1] = _mm512_unpackhi_epi32(p, q);
    }
    let mut b = a;
    for i in 0..4 {
        let o = 4 * i;
        b[o] = _mm512_unpacklo_epi64(a[o], a[o + 2]);
        b[o + 1] = _mm512_unpackhi_epi64(a[o], a[o + 2]);
        b[o + 2] = _mm512_unpacklo_epi64(a[o + 1], a[o + 3]);
        b[o + 3] = _mm512_unpackhi_epi64(a[o + 1], a[o + 3]);
    }
    for i in 0..4 {
        let l0 = _mm512_shuffle_i32x4(b[i], b[4 + i], 0x88);
        let h0 = _mm512_shuffle_i32x4(b[i], b[4 + i], 0xdd);
        let l1 = _mm512_shuffle_i32x4(b[8 + i], b[12 + i], 0x88);
        let h1 = _mm512_shuffle_i32x4(b[8 + i], b[12 + i], 0xdd);
        x[i] = _mm512_shuffle_i32x4(l0, l1, 0x88);
        x[8 + i] = _mm512_shuffle_i32x4(l0, l1, 0xdd);
        x[4 + i] = _mm512_shuffle_i32x4(h0, h1, 0x88);
        x[12 + i] = _mm512_shuffle_i32x4(h0, h1, 0xdd);
    }
}
#[inline(always)]
pub unsafe fn bcast(k: &Dg) -> [V; 8] {
    let k: [i32; 8] = std::mem::transmute(*k);
    std::array::from_fn(|i| _mm512_set1_epi32(k[i]))
}
/// Smallest-found nonce in m[7] such that h(t,k,m) has g low zero bits.
pub fn grind(t: u64, k: &Dg, m: &[u64; 8], g: u32) -> u64 {
    if g == 0 {
        return 0;
    }
    let mask = ((1u64 << g) - 1) as u32 as i32;
    assert!(g <= 30);
    let nt = rayon::current_num_threads() as u64;
    let ch = 1u64 << 13;
    for round in 0.. {
        let r = (0..nt)
            .into_par_iter()
            .filter_map(|w| unsafe {
                let kk = bcast(k);
                let mm: [i32; 16] = std::mem::transmute(*m);
                let mut mv: [V; 16] = std::array::from_fn(|i| _mm512_set1_epi32(mm[i]));
                let s = (round * nt + w) * ch;
                for n in (s..s + ch).step_by(16) {
                    let (a, b) = tw16(n);
                    mv[14] = a;
                    mv[15] = b;
                    let o =
                        compress16(&kk, &mv, _mm512_set1_epi32(t as u32 as i32), _mm512_set1_epi32((t >> 32) as i32));
                    let z = _mm512_testn_epi32_mask(o[0], _mm512_set1_epi32(mask));
                    if z != 0 {
                        return Some(n + z.trailing_zeros() as u64);
                    }
                }
                None
            })
            .min();
        if let Some(n) = r {
            return n;
        }
    }
    unreachable!()
}

pub const Z: Dg = [0; 4];
/// Chain over 64-byte blocks; the tweak holds tag, hi (width for leaves, level for nodes), block number and index.
pub fn leaf(tag: u64, hi: u64, i: u64, d: &[Dg]) -> Dg {
    let mut s = Z;
    for (c, p) in d.chunks(2).enumerate() {
        s = h3(tweak(tag, hi << 6 | c as u64, i), &s, &p[0], p.get(1).unwrap_or(&Z));
    }
    s
}
/// out[i] = leaf(tag, hi, i, d[i*w..(i+1)*w]), 16 at a time
pub fn leaves(tag: u64, hi: u64, d: &[Dg], w: usize) -> Vec<Dg> {
    let n = d.len() / w;
    let mut out = vec![Z; n];
    if n % 16 != 0 {
        for i in 0..n {
            out[i] = leaf(tag, hi, i as u64, &d[i * w..(i + 1) * w]);
        }
        return out;
    }
    tick(0, (n * ((w + 1) / 2)) as u64);
    let job = |(g, o): (usize, &mut [Dg])| unsafe {
        for p in (0..o.len()).step_by(16) {
            let x = g * 1024 + p;
            let src = d.as_ptr().add(x * w);
            let mut st = [_mm512_setzero_si512(); 16];
            for c in 0..(w + 1) / 2 {
                let mk = if 2 * c + 1 < w { 0xff } else { 0x0f };
                let mut m: [V; 16] =
                    std::array::from_fn(|l| _mm512_maskz_loadu_epi64(mk, src.add(l * w + 2 * c) as *const i64));
                transpose16(&mut m);
                let (a, b) = tw16(tweak(tag, hi << 6 | c as u64, x as u64));
                st = compress16(&std::array::from_fn(|i| st[i]), &m, a, b);
            }
            transpose16(&mut st);
            for l in 0..16 {
                _mm256_storeu_si256(o.as_mut_ptr().add(p + l) as *mut _, _mm512_castsi512_si256(st[l]));
            }
        }
    };
    if n > 1024 {
        out.par_chunks_mut(1024).enumerate().for_each(job)
    } else {
        job((0, &mut out))
    }
    out
}
/// Binary tree over 2^ln leaves of w symbols; the root is a chain over the 2^cap nodes of the cap and binds (ln, cap,
/// w).
#[derive(Clone)]
pub struct Tree {
    pub root: Dg,
    pub lv: Vec<Vec<Dg>>,
}
pub fn cap_root(cap: &[Dg], ln: usize, w: usize) -> Dg {
    let mut s = [ln as u64, cap.len() as u64, w as u64, 0];
    for (c, p) in cap.chunks(2).enumerate() {
        s = h3(tweak(T_ROOT, 0, c as u64), &s, &p[0], p.get(1).unwrap_or(&Z));
    }
    s
}
/// Dyadic strata: t = sum of 2^g; each group of 2^g queries puts one query in each of 2^g equal strata. Entry = (g,
/// stratum).
pub fn strata(t: usize, ln: usize) -> Vec<(usize, u64)> {
    (0..16usize)
        .rev()
        .filter(|g| t >> g & 1 == 1)
        .flat_map(|g| (0..1u64 << g).map(move |i| (g.min(ln), i % (1 << ln))))
        .collect()
}
fn selects(t: usize, ln: usize, c: usize) -> usize {
    strata(t, ln).iter().map(|s| (1usize << c.saturating_sub(s.0)) - 1).sum()
}
/// Cap height that minimises compressions + selects / 50 for t fixed-shape paths.
pub fn best_cap(ln: usize, t: usize) -> usize {
    (0..=ln.min(12)).min_by_key(|&c| 50 * (((1usize << c) + 1) / 2 + t * (ln - c)) + selects(t, ln, c)).unwrap()
}
impl Tree {
    pub fn new<F: Fld>(word: &[F], w: usize, cap: usize) -> Tree {
        assert!(w < 128);
        let ln = (word.len() / w).ilog2() as usize;
        let mut lv = vec![leaves(T_LEAF, w as u64, &F::words(word), w)];
        for l in 0..ln - cap {
            let n = leaves(T_NODE, l as u64, &lv[l], 2);
            lv.push(n);
        }
        Tree { root: cap_root(&lv[ln - cap], ln, w), lv }
    }
    pub fn open<F: Fld>(&self, word: &[F], xs: &[u64], tr: &mut Tr) {
        let w = word.len() / self.lv[0].len();
        tr.pf.extend(self.lv.last().unwrap());
        for &x in xs {
            let x = x as usize;
            tr.pf.extend(word[x * w..(x + 1) * w].iter().map(|e| e.to_w()));
            for l in 0..self.lv.len() - 1 {
                tr.pf.push(self.lv[l][x >> l ^ 1]);
            }
        }
    }
}
pub type Res<T> = Result<T, &'static str>;
pub fn need(b: bool, e: &'static str) -> Res<()> {
    if b { Ok(()) } else { Err(e) }
}
/// Transcript; pf is the proof string (written by the prover, read by the verifier at pos).
#[derive(Clone)]
pub struct Tr {
    pub st: Dg,
    buf: Option<Dg>,
    dirty: bool,
    n: u64,
    pub pf: Vec<Dg>,
    pub pos: usize,
}
impl Tr {
    pub fn new(dom: Dg, pf: Vec<Dg>) -> Tr {
        Tr { st: dom, buf: None, dirty: false, n: 0, pf, pos: 0 }
    }
    fn step(&mut self, fill: u64, a: &Dg, b: &Dg) {
        self.st = h3(tweak(T_TR, fill, self.n), &self.st, a, b);
        self.n += 1;
    }
    pub fn abs(&mut self, x: Dg) {
        self.dirty = true;
        if let Some(a) = self.buf.take() { self.step(2, &a, &x) } else { self.buf = Some(x) }
    }
    pub fn absf<F: Fld>(&mut self, v: &[F]) {
        for x in v {
            self.abs(x.to_w());
        }
    }
    pub fn chal(&mut self) -> Dg {
        if let Some(a) = self.buf.take() {
            self.step(1, &a, &Z)
        } else if !self.dirty {
            self.step(0, &Z, &Z)
        }
        self.dirty = false;
        self.st
    }
    pub fn cf<F: Fld>(&mut self) -> F {
        F::from_w(self.chal())
    }
    pub fn send(&mut self, x: Dg) {
        self.pf.push(x);
        self.abs(x);
    }
    pub fn sendf<F: Fld>(&mut self, v: &[F]) {
        for x in v {
            self.send(x.to_w());
        }
    }
    pub fn hint(&mut self) -> Res<Dg> {
        self.pos += 1;
        self.pf.get(self.pos - 1).copied().ok_or("short proof")
    }
    pub fn hintf<F: Fld>(&mut self) -> Res<F> {
        let w = self.hint()?;
        let f = F::from_w(w);
        need(f.to_w() == w, "encoding")?;
        Ok(f)
    }
    pub fn recv(&mut self) -> Res<Dg> {
        let x = self.hint()?;
        self.abs(x);
        Ok(x)
    }
    pub fn recvf<F: Fld>(&mut self, n: usize) -> Res<Vec<F>> {
        (0..n)
            .map(|_| {
                let x: F = self.hintf()?;
                self.abs(x.to_w());
                Ok(x)
            })
            .collect()
    }
    pub fn done(&self) -> Res<()> {
        need(self.pos == self.pf.len(), "long proof")
    }
    /// Optional proof of work of g bits, then t positions of ln bits for each (t, ln).
    pub fn points(&mut self, g: u32, prover: bool, sh: &[(usize, usize)]) -> Res<Vec<Vec<u64>>> {
        if g > 0 {
            if self.buf.is_none() {
                self.abs(Z);
            }
            if prover {
                let a = self.buf.unwrap();
                let n = grind(tweak(T_TR, 2, self.n), &self.st, &[a[0], a[1], a[2], a[3], 0, 0, 0, 0], g);
                self.send([0, 0, 0, n]);
            } else {
                self.recv()?;
            }
        }
        let s = self.chal();
        need(s[0] & ((1 << g) - 1) == 0, "grind")?;
        let (mut b, mut p, mut i) = (s, g as usize, 0);
        Ok(sh
            .iter()
            .map(|&(t, ln)| {
                (0..t)
                    .map(|_| {
                        (0..ln).fold(0, |x, _| {
                            if p == 256 {
                                b = h3(tweak(T_POS, 0, i), &s, &Z, &Z);
                                i += 1;
                                p = 0;
                            }
                            p += 1;
                            x << 1 | b[(p - 1) / 64] >> ((p - 1) % 64) & 1
                        })
                    })
                    .collect()
            })
            .collect())
    }
    /// As points, stratified: a set of density a holds all t points with probability <= a^t (AM-GM per group).
    pub fn strata(&mut self, g: u32, prover: bool, sh: &[(usize, usize)]) -> Res<Vec<Vec<u64>>> {
        let s: Vec<_> = sh.iter().map(|&(t, ln)| strata(t, ln)).collect();
        let mut x = self
            .points(
                g,
                prover,
                &sh.iter().zip(&s).flat_map(|(a, s)| s.iter().map(|s| (1, a.1 - s.0))).collect::<Vec<_>>(),
            )?
            .into_iter();
        Ok(sh
            .iter()
            .zip(&s)
            .map(|(a, s)| s.iter().map(|s| s.1 << (a.1 - s.0) | x.next().unwrap()[0]).collect())
            .collect())
    }
    pub fn opened<F: Fld>(&mut self, root: &Dg, ln: usize, w: usize, cap: usize, xs: &[u64]) -> Res<Vec<Vec<F>>> {
        let c = (0..1 << cap).map(|_| self.hint()).collect::<Res<Vec<_>>>()?;
        need(cap_root(&c, ln, w) == *root, "cap")?;
        tick(4, selects(xs.len(), ln, cap) as u64);
        tick(5, (xs.len() * (ln - cap)) as u64);
        xs.iter()
            .map(|&x| {
                let v = (0..w).map(|_| self.hintf()).collect::<Res<Vec<F>>>()?;
                let mut s = leaf(T_LEAF, w as u64, x, &F::words(&v));
                for l in 0..ln - cap {
                    let o = self.hint()?;
                    s = leaf(T_NODE, l as u64, x >> (l + 1), &if x >> l & 1 == 0 { [s, o] } else { [o, s] });
                }
                need(s == c[x as usize >> (ln - cap)], "path")?;
                Ok(v)
            })
            .collect()
    }
}
/// Canonical digest of a multiset: BLAKE3 of the sorted list.
pub fn list_hash<F: Fld>(s: &[F]) -> Dg {
    let mut w = F::words(s).to_vec();
    w.sort_unstable();
    unsafe {
        std::mem::transmute(*blake3::hash(std::slice::from_raw_parts(w.as_ptr() as *const u8, 32 * w.len())).as_bytes())
    }
}
