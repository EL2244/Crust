//! Tables, glue matrices and circuit files.
use crate::field::*;
use crate::hash::{bytes_of, words_from};
use crate::pcs::{zeros, Plain};
use crate::shape::Shape;

/// The number of glue matrices. 0 to 2 are a, b, c with a b = c; 3 is a linear row; S_DC, S_DA + i, S_DB + i are the sums of eight products.
pub const NS: usize = 32;
pub const S_DC: usize = 8;
pub const S_DA: usize = 16;
pub const S_DB: usize = 24;
/// The first word of a block that glue may read.
pub const J_IO: usize = 166;

/// A witness: word j of block u is w[u * stride + j - off]. A circuit's witness fills the words from J_IO on, and the prover the rest.
/// A wide table holds only the words from off = J_IO on; a narrow one has off = 0.
#[derive(Clone)]
pub struct Table {
    pub w: Vec<u64>,
    pub stride: usize,
    pub off: usize,
}
impl Table {
    /// Zero but for the constant 1. There is room for a multiple of 64 blocks.
    pub fn new(sh: &Shape) -> Table {
        let off = if sh.wide() { J_IO } else { 0 };
        let stride = (sh.words() - off).next_multiple_of(8);
        let mut t = Table { w: vec![0; sh.cap().next_multiple_of(64) * stride], stride, off };
        t.set(sh.one(), 1);
        t
    }
    /// The word in column 256 u + j.
    #[inline(always)]
    pub fn get(&self, col: u32) -> u64 {
        self.w[(col >> 8) as usize * self.stride + (col & 255) as usize - self.off]
    }
    #[inline(always)]
    pub fn set(&mut self, col: u32, v: u64) {
        self.w[(col >> 8) as usize * self.stride + (col & 255) as usize - self.off] = v;
    }
    /// The words of block u, from word off on.
    pub fn block(&self, u: usize) -> &[u64] {
        &self.w[u * self.stride..][..self.stride]
    }
    pub fn block_mut(&mut self, u: usize) -> &mut [u64] {
        &mut self.w[u * self.stride..][..self.stride]
    }
    /// The eight public words.
    pub fn statement(&self, sh: &Shape) -> [u64; 8] {
        self.block(sh.zb())[168 - self.off..][..8].try_into().unwrap()
    }
}

/// A sparse list: the end of each row, and entries (256 u + j, value).
#[derive(Default, Clone, PartialEq, Debug)]
pub struct Csr {
    pub ptr: Vec<u32>,
    pub ent: Vec<(u32, F)>,
}
impl Csr {
    /// Appends a row, sorted by column, with equal columns added and zeros dropped.
    pub fn push(&mut self, row: &[(u32, F)]) {
        let mut v = row.to_vec();
        v.sort_by_key(|e| e.0);
        for g in v.chunk_by(|a, b| a.0 == b.0) {
            let s = g.iter().fold(F::ZERO, |s, e| s + e.1);
            if !s.is_zero() {
                self.ent.push((g[0].0, s));
            }
        }
        self.ptr.push(self.ent.len() as u32);
    }
    pub fn rows(&self) -> usize {
        self.ptr.len()
    }
    pub fn row(&self, n: usize) -> &[(u32, F)] {
        &self.ent[if n == 0 { 0 } else { self.ptr[n - 1] as usize }..self.ptr[n] as usize]
    }
}

fn narrow(w: u64) -> u32 {
    w.try_into().expect("a row end or column below 2^32")
}

/// A circuit. Row y of copy n of rep[s] is row 2^kb y + n of M_s, with every block from tb on raised by n. The rows of top[s] follow.
/// Without copies kb = tb = 0, and the rows are in top.
#[derive(Clone)]
pub struct Circuit {
    pub id: u64,
    pub sh: Shape,
    pub kb: usize,
    pub tb: usize,
    pub rep: Vec<Csr>,
    pub top: Vec<Csr>,
}
impl Circuit {
    pub fn empty(id: u64, sh: &Shape) -> Circuit {
        Circuit { id, sh: sh.clone(), kb: 0, tb: 0, rep: vec![Csr::default(); NS], top: vec![Csr::default(); NS] }
    }
    /// The first row of top[s] in M_s.
    pub fn base(&self, s: usize) -> usize {
        self.rep[s].rows() << self.kb
    }
    pub fn rows(&self, s: usize) -> usize {
        self.base(s) + self.top[s].rows()
    }
    /// Calls f(row, column, value) on every entry of M_s.
    pub fn entries(&self, s: usize, mut f: impl FnMut(usize, u32, &F)) {
        for y in 0..self.rep[s].rows() {
            for n in 0..1 << self.kb {
                for (c, v) in self.rep[s].row(y) {
                    f(y << self.kb | n, if (c >> 8) as usize >= self.tb { c + 256 * n as u32 } else { *c }, v);
                }
            }
        }
        for y in 0..self.top[s].rows() {
            self.top[s].row(y).iter().for_each(|(c, v)| f(self.base(s) + y, *c, v));
        }
    }
    /// The 64 lists; with the number of entries in the file, without it in the digest.
    pub fn lists(&self, counts: bool, o: &mut Vec<u64>) {
        for m in self.rep.iter().chain(&self.top) {
            o.push(m.rows() as u64);
            if counts {
                o.push(m.ent.len() as u64);
            }
            o.extend(m.ptr.iter().map(|&p| p as u64));
            o.extend(m.ent.iter().flat_map(|(c, v)| [*c as u64, v.0[0], v.0[1], v.0[2]]));
        }
    }
    /// The circuit file, as the Lean checks read it.
    pub fn to_words(&self) -> Vec<u64> {
        let (sh, cap) = (&self.sh, self.sh.cap());
        let mut o: Vec<u64> =
            [self.id as usize, sh.zb(), cap, sh.words() - J_IO, self.kb, self.tb, 1, cap].map(|x| x as u64).to_vec();
        self.lists(true, &mut o);
        o
    }
    pub fn from_words(sh: &Shape, w: &[u64]) -> Circuit {
        let mut c = Circuit::empty(w[0], sh);
        (c.kb, c.tb) = (w[4] as usize, w[5] as usize);
        let mut o = 8;
        for m in c.rep.iter_mut().chain(&mut c.top) {
            let (r, n) = (w[o] as usize, w[o + 1] as usize);
            m.ptr = w[o + 2..][..r].iter().map(|&p| narrow(p)).collect();
            m.ent = w[o + 2 + r..][..4 * n].chunks_exact(4).map(|e| (narrow(e[0]), F::at(&e[1..]))).collect();
            o += 2 + r + 4 * n;
        }
        assert!(o == w.len() && w[..8] == c.to_head() && c.in_range(), "circuit file and shape differ");
        c
    }
    /// The circuit whose lists, without counts of entries, start w after the shape and two words.
    pub fn from_image(id: u64, sh: &Shape, w: &[u64]) -> Circuit {
        let (mut c, head) = (Circuit::empty(id, sh), sh.words_hashed());
        assert!(w.starts_with(&head), "circuit file and shape differ");
        (c.kb, c.tb) = (w[head.len()] as usize, w[head.len() + 1] as usize);
        let mut o = head.len() + 2;
        for m in c.rep.iter_mut().chain(&mut c.top) {
            let r = w[o] as usize;
            m.ptr = w[o + 1..][..r].iter().map(|&p| narrow(p)).collect();
            let n = m.ptr.last().map_or(0, |p| *p as usize);
            m.ent = w[o + 1 + r..][..4 * n].chunks_exact(4).map(|e| (narrow(e[0]), F::at(&e[1..]))).collect();
            o += 1 + r + 4 * n;
        }
        assert!(c.in_range(), "circuit file and shape differ");
        c
    }
    fn to_head(&self) -> Vec<u64> {
        Circuit { rep: vec![], top: vec![], sh: self.sh.clone(), ..*self }.to_words()
    }
    /// Whether the rows cut up their lists and fit the shape, and every entry lies at a word that glue may read.
    /// A row that is stored once names the blocks of copy 0.
    pub fn in_range(&self) -> bool {
        let (sh, k) = (&self.sh, 1 << self.kb);
        let word = |c: u32, copies: usize| {
            let u = (c >> 8) as usize;
            (J_IO..sh.words()).contains(&(c as usize & 255))
                && u >= sh.zb()
                && u < sh.cap()
                && (u < self.tb || u % copies == 0 && u + copies <= sh.cap())
        };
        let list = |m: &Csr, copies| {
            m.ptr.is_sorted() && m.ptr.last().map_or(0, |p| *p as usize) == m.ent.len() && m.ent.iter().all(|e| word(e.0, copies))
        };
        self.rep.iter().all(|m| list(m, k))
            && self.top.iter().all(|m| list(m, 1))
            && (0..NS).all(|s| self.rows(s) <= 1 << sh.ng())
    }
    pub fn save(&self, path: &str) -> std::io::Result<()> {
        std::fs::write(path, bytes_of(&self.to_words()))
    }
    pub fn load(sh: &Shape, path: &str) -> std::io::Result<Circuit> {
        Ok(Circuit::from_words(sh, &words_from(&std::fs::read(path)?)))
    }
    /// w_s = M_s W, by plain evaluation.
    pub fn apply(&self, s: usize, t: &Table) -> Vec<F> {
        let mut o = vec![F::ZERO; self.rows(s)];
        self.entries(s, |r, c, v| o[r] += v.mulk(t.get(c)));
        o
    }
    /// The glue rows that the table fails, as (first matrix of the row's kind, row).
    pub fn failures(&self, t: &Table) -> Vec<(usize, usize)> {
        let w: Vec<Vec<F>> = (0..NS).map(|s| self.apply(s, t)).collect();
        let at = |s: usize, r: usize| w[s].get(r).copied().unwrap_or(F::ZERO);
        let n = (0..NS).map(|s| self.rows(s)).max().unwrap();
        let mut bad = vec![];
        for r in 0..n {
            let d = (0..8).fold(at(S_DC, r), |s, i| s + at(S_DA + i, r) * at(S_DB + i, r));
            bad.extend(
                [(0, at(0, r) * at(1, r) + at(2, r)), (3, at(3, r)), (S_DC, d)]
                    .iter()
                    .filter(|x| !x.1.is_zero())
                    .map(|x| (x.0, r)),
            );
        }
        bad
    }
}

/// One sparse list in the form that the prover runs. A place is (block) * cw + word - J_IO.
#[derive(Default)]
pub struct PackedList {
    /// the ends of each row in unit and in other
    pub ends: Vec<[u32; 2]>,
    /// place << 3 | local << 2 | kind: the value y^kind, or for kind 3 the values 1, y, y^2 at three places in a row
    pub unit: Vec<u32>,
    /// place << 1 | local, and any value
    pub other: Vec<u32>,
    pub value: Vec<F>,
}
/// The matrices of a circuit, for products with a table on the right and with a row vector on the left.
pub struct Packed {
    /// words of a block from J_IO on
    pub cw: usize,
    pub kb: usize,
    pub rep: Vec<PackedList>,
    pub top: Vec<PackedList>,
}
impl PackedList {
    fn new(m: &Csr, cw: usize, tb: usize) -> PackedList {
        let mut p = PackedList::default();
        for r in 0..m.rows() {
            let (e, mut i) = (m.row(r), 0);
            while i < e.len() {
                let (c, v) = e[i];
                let (place, local) = ((c >> 8) * cw as u32 + (c & 255) - J_IO as u32, ((c >> 8) as usize >= tb) as u32);
                if e[i..].starts_with(&[(c, F::ONE), (c + 1, F::Y), (c + 2, F::Y2)]) {
                    p.unit.push(place << 3 | local << 2 | 3);
                    i += 2;
                } else if let Some(k) = [F::ONE, F::Y, F::Y2].iter().position(|u| *u == v) {
                    p.unit.push(place << 3 | local << 2 | k as u32);
                } else {
                    p.other.push(place << 1 | local);
                    p.value.push(v);
                }
                i += 1;
            }
            p.ends.push([p.unit.len() as u32, p.other.len() as u32]);
        }
        p
    }
    /// Calls f(row, value) for the rows applied to io, with local places moved by shift.
    #[inline(always)]
    pub fn apply(&self, io: &[u64], shift: usize, mut f: impl FnMut(usize, F)) {
        let (mut a, mut b) = (0, 0);
        for (r, &[u, v]) in self.ends.iter().enumerate() {
            let mut s = [0u64; 4];
            for &x in &self.unit[a..u as usize] {
                let (p, k) = ((x >> 3) as usize + (x >> 2 & 1) as usize * shift, (x & 3) as usize);
                if k == 3 {
                    let w = &io[p..p + 3];
                    s = [s[0] ^ w[0], s[1] ^ w[1], s[2] ^ w[2], 0];
                } else {
                    s[k] ^= io[p];
                }
            }
            let mut s = F([s[0], s[1], s[2]]);
            if b < v as usize {
                let mut w = Wide::zero();
                for (x, c) in self.other[b..v as usize].iter().zip(&self.value[b..]) {
                    w.acc(c.widek(io[(x >> 1) as usize + (x & 1) as usize * shift]));
                }
                s += w.red();
            }
            (a, b) = (u as usize, v as usize);
            f(r, s);
        }
    }
    /// Adds coef e[row] times each entry to o[local][place].
    #[inline(always)]
    pub fn left(&self, coef: F, e: &[F], o: &mut [&mut [F]; 2]) {
        let (mut a, mut b, c8) = (0, 0, F8::all(&coef));
        for (ends, e) in self.ends.chunks(8).zip(e.chunks(8)) {
            for (&[u, v], t) in ends.iter().zip(c8.mul(F8::load_n(e)).un()) {
                let y = t.muly();
                let t = [t, y, y.muly()];
                for &x in &self.unit[a..u as usize] {
                    let (o, p, k) = (&mut o[(x >> 2 & 1) as usize], (x >> 3) as usize, (x & 3) as usize);
                    if k == 3 {
                        let o = &mut o[p..p + 3];
                        (o[0], o[1], o[2]) = (o[0] + t[0], o[1] + t[1], o[2] + t[2]);
                    } else {
                        o[p] += t[k];
                    }
                }
                for (x, c) in self.other[b..v as usize].iter().zip(&self.value[b..]) {
                    o[(x & 1) as usize][(x >> 1) as usize] += *c * t[0];
                }
                (a, b) = (u as usize, v as usize);
            }
        }
    }
}
impl Packed {
    pub fn new(c: &Circuit) -> Packed {
        let cw = c.sh.words() - J_IO;
        let rep = c.rep.iter().map(|m| PackedList::new(m, cw, if c.kb == 0 { usize::MAX } else { c.tb })).collect();
        Packed { cw, kb: c.kb, rep, top: c.top.iter().map(|m| PackedList::new(m, cw, usize::MAX)).collect() }
    }
    pub fn write(&self, o: &mut Vec<u64>) {
        put(o, &[self.cw, self.kb]);
        for l in self.rep.iter().chain(&self.top) {
            put(o, &l.ends);
            put(o, &l.unit);
            put(o, &l.other);
            put(o, &l.value);
        }
    }
    pub fn read(w: &mut &[u64]) -> Packed {
        let h: Vec<usize> = get(w);
        let mut lists = || (0..NS).map(|_| PackedList { ends: get(w), unit: get(w), other: get(w), value: get(w) }).collect();
        Packed { cw: h[0], kb: h[1], rep: lists(), top: lists() }
    }
    /// Does an entry lie at one of these places, in a block without copies?
    pub fn reads(&self, places: std::ops::Range<usize>) -> bool {
        let unit = |x: &u32| (0..1 + 2 * (x & 3 == 3) as usize).any(|i| places.contains(&((x >> 3) as usize + i)));
        self.rep
            .iter()
            .chain(&self.top)
            .any(|l| l.unit.iter().any(unit) || l.other.iter().any(|x| places.contains(&((x >> 1) as usize))))
    }
    /// The words that glue reads, place by place.
    pub fn outer(&self, t: &Table, blocks: usize) -> Vec<u64> {
        (0..blocks).flat_map(|u| &t.block(u)[J_IO - t.off..][..self.cw]).copied().collect()
    }
    /// w_s = M_s W, with zeros up to n rows
    pub fn apply(&self, s: usize, io: &[u64], n: usize) -> Vec<F> {
        let mut o = vec![F::ZERO; n];
        for c in 0..1 << self.kb {
            self.rep[s].apply(io, c * self.cw, |r, v| o[r << self.kb | c] = v);
        }
        let base = self.rep[s].ends.len() << self.kb;
        self.top[s].apply(io, 0, |r, v| o[base + r] = v);
        o
    }
    /// eq(rows, .)^T sum_s coef[s] M_s, place by place, for all blocks below a multiple of the number of copies
    pub fn left(&self, coef: &[F], rows: &[F], blocks: usize) -> Vec<F> {
        let (kb, cw) = (self.kb, self.cw);
        let (all, high, low) = (eq_table(rows, F::ONE), eq_table(&rows[kb..], F::ONE), eq_table(&rows[..kb], F::ONE));
        let (mut global, mut local) = (vec![F::ZERO; cw * blocks], vec![F::ZERO; if kb > 0 { cw * blocks } else { 0 }]);
        for s in (0..NS).filter(|&s| !coef[s].is_zero()) {
            self.rep[s].left(coef[s], &high, &mut [&mut global, &mut local]);
            self.top[s].left(coef[s], &all[self.rep[s].ends.len() << kb..], &mut [&mut global, &mut []]);
        }
        if kb > 0 {
            for (g, l) in global.chunks_mut(cw << kb).zip(local.chunks(cw << kb)) {
                for (g, e) in g.chunks_mut(cw).zip(&low) {
                    g.iter_mut().zip(l).for_each(|(x, y)| *x += *y * *e);
                }
            }
        }
        global
    }
}
/// Compiled matrices are stored as lists of words, each with its length in bytes.
pub fn put<T: Plain>(o: &mut Vec<u64>, v: &[T]) {
    let (n, at) = (size_of_val(v), o.len() + 1);
    o.push(n as u64);
    o.resize(at + n.div_ceil(8), 0);
    unsafe { std::ptr::copy_nonoverlapping(v.as_ptr() as *const u8, o[at..].as_mut_ptr() as *mut u8, n) };
}
pub fn get<T: Plain>(w: &mut &[u64]) -> Vec<T> {
    let n = w[0] as usize;
    let (mut v, (a, b)) = (zeros::<T>(n / size_of::<T>()), w[1..].split_at(n.div_ceil(8)));
    unsafe { std::ptr::copy_nonoverlapping(a.as_ptr() as *const u8, v.as_mut_ptr() as *mut u8, size_of_val(&v[..])) };
    *w = b;
    v
}
