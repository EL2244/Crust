//! The circuit builder. One piece of gadget code runs in three modes: natively, as a plain check; as witness
//! generation, writing the words of a table; and as set-up, recording the glue matrices.
//!
//! A table is cut into blocks of 256 words. A block holds one BLAKE3 compression, whose inputs and outputs are
//! words 166 to 187, and free words after them. A narrow block also has a 64-bit adder. A column is
//! 256 * block + word, with blocks counted from the start of the table.
use crate::field::*;
use crate::hash::*;
use crate::matrix::{Circuit, Csr, Table};
pub use crate::matrix::{NS, S_DA, S_DB, S_DC};
use crate::shape::Shape;
use std::collections::{HashMap, HashSet};

/// First word that the glue can read: the counter.
pub const J_T: usize = 166;
/// Length (bits 0-7), flags (32-39) and control bits (56-63).
pub const J_LF: usize = 167;
pub const J_M: usize = 168;
pub const J_CV: usize = 176;
pub const J_CUR: usize = 180;
pub const J_OUT: usize = 184;
/// The adder of a narrow block: inputs, carries, carry out (bit 0) and in (bit 1), AND.
pub const J_X: usize = 188;
pub const J_Y: usize = 189;
pub const J_C: usize = 190;
pub const J_CO: usize = 191;
pub const J_AND: usize = 192;
/// The upper half of the output in a wide block.
pub const J_HI: usize = 190;
pub const CTL: u32 = 56;
/// Matrix numbers: products (0, 1, 2), linear rows (3), and sums of eight products (8, 16 + i, 24 + i).
pub const S_LIN: usize = 3;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Native,
    Witness,
    Setup,
}

/// A linear form: columns with coefficients.
pub type Form = Vec<(u32, F)>;

/// Sorts a form by column, adds up equal columns and drops zeros.
pub fn normalize(v: &mut Form) {
    v.sort_unstable_by_key(|e| e.0);
    let mut k = 0;
    for i in 0..v.len() {
        if k > 0 && v[k - 1].0 == v[i].0 {
            let e = v[i].1;
            v[k - 1].1 += e;
        } else {
            if k > 0 && v[k - 1].1.is_zero() {
                k -= 1;
            }
            v[k] = v[i];
            k += 1;
        }
    }
    if k > 0 && v[k - 1].1.is_zero() {
        k -= 1;
    }
    v.truncate(k);
}

/// The form of a value. It is empty except in set-up mode, and then costs one pointer test.
#[derive(Default)]
pub struct Lc(Option<Box<Form>>);
impl Clone for Lc {
    #[inline(always)]
    fn clone(&self) -> Lc {
        self.map(|a| a)
    }
}
impl Lc {
    fn terms(&self) -> &[(u32, F)] {
        self.0.as_ref().map_or(&[], |v| &v[..])
    }
    #[cold]
    #[inline(never)]
    fn map_slow(&self, f: impl Fn(F) -> F) -> Lc {
        Lc(Some(Box::new(self.terms().iter().map(|&(i, a)| (i, f(a))).collect())))
    }
    #[inline(always)]
    fn map(&self, f: impl Fn(F) -> F) -> Lc {
        if self.0.is_none() {
            Lc(None)
        } else {
            self.map_slow(f)
        }
    }
    #[cold]
    #[inline(never)]
    fn extend_slow(&mut self, o: &Lc, f: impl Fn(F) -> F) {
        let v = self.0.get_or_insert_with(Default::default);
        v.extend(o.terms().iter().map(|&(i, a)| (i, f(a))));
        if v.len() > 16 && v.len().is_power_of_two() {
            normalize(v);
        }
    }
    #[inline(always)]
    fn extend(&mut self, o: &Lc, f: impl Fn(F) -> F) {
        if o.0.is_some() {
            self.extend_slow(o, f)
        }
    }
    fn form(&self) -> Form {
        let mut v = self.terms().to_vec();
        normalize(&mut v);
        v
    }
}

/// An element of F, as a linear form in the table's words.
#[derive(Clone, Default)]
pub struct Fv {
    pub v: F,
    lc: Lc,
}
/// A word, as a linear form with coefficients in K.
#[derive(Clone, Default)]
pub struct Kv(Fv);
/// A digest.
pub type Dv = [Kv; 4];

impl Fv {
    #[inline(always)]
    pub fn add(&self, o: &Fv) -> Fv {
        let mut r = self.clone();
        r.acc(o);
        r
    }
    #[inline(always)]
    pub fn acc(&mut self, o: &Fv) {
        self.v += o.v;
        self.lc.extend(&o.lc, |a| a);
    }
    pub fn scale(&self, c: F) -> Fv {
        Fv { v: self.v * c, lc: self.lc.map(|a| a * c) }
    }
    #[inline(always)]
    pub fn scalek(&self, c: u64) -> Fv {
        Fv { v: self.v.mulk(c), lc: self.lc.map(|a| a.mulk(c)) }
    }
    /// w0 + y w1 + y^2 w2
    #[inline(always)]
    pub fn pack(w: &[Kv]) -> Fv {
        let mut r = w[0].0.clone();
        r.v = F([w[0].v(), w[1].v(), w[2].v()]);
        r.lc.extend(&w[1].0.lc, |a| F([0, a.0[0], 0]));
        r.lc.extend(&w[2].0.lc, |a| F([0, 0, a.0[0]]));
        r
    }
    /// The three words.
    pub fn unpack(&self) -> [Kv; 3] {
        std::array::from_fn(|j| {
            let part = |v: &Box<Form>| Box::new(v.iter().filter(|x| x.1 .0[j] != 0).map(|x| (x.0, F::k(x.1 .0[j]))).collect());
            Kv(Fv { v: F::k(self.v.0[j]), lc: Lc(self.lc.0.as_ref().map(part)) })
        })
    }
    pub fn form(&self) -> Form {
        self.lc.form()
    }
}
impl Kv {
    #[inline(always)]
    pub fn v(&self) -> u64 {
        self.0.v.0[0]
    }
    #[inline(always)]
    pub fn f(&self) -> &Fv {
        &self.0
    }
    #[inline(always)]
    pub fn xor(&self, o: &Kv) -> Kv {
        Kv(self.0.add(&o.0))
    }
    pub fn acc(&mut self, o: &Kv) {
        self.0.acc(&o.0);
    }
    pub fn scale(&self, c: u64) -> Kv {
        Kv(self.0.scalek(c))
    }
    /// self += c * bit, for a value known to be 0 or 1
    #[inline(always)]
    pub fn acc_bit(&mut self, b: &Kv, c: u64) {
        self.0.v.0[0] ^= c & 0u64.wrapping_sub(b.v() & 1);
        self.0.lc.extend(&b.0.lc, |a| a.mulk(c));
    }
    pub fn form(&self) -> Form {
        self.0.form()
    }
    /// The column, if the form is one column (set-up mode).
    pub fn column(&self) -> Option<u32> {
        match self.form()[..] {
            [(c, F::ONE)] => Some(c),
            _ => None,
        }
    }
    #[inline(always)]
    fn plain(v: u64) -> Kv {
        Kv(Fv { v: F::k(v), lc: Lc(None) })
    }
}
pub fn dv(w: &[Kv]) -> Dv {
    std::array::from_fn(|i| w[i].clone())
}
pub fn dval(d: &[Kv]) -> Dg {
    std::array::from_fn(|i| d[i].v())
}

/// An input word of a call: a fresh witness word, a copy of a known value, or zero.
#[derive(Clone, Copy)]
pub enum In<'a> {
    New(u64),
    Wire(&'a Kv),
    Zero,
}

/// A constraint: the sum of the products equals the form.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Row {
    pub ps: Vec<(Form, Form)>,
    pub c: Form,
}
impl Row {
    fn over_k(&self) -> bool {
        self.ps.iter().flat_map(|p| [&p.0, &p.1]).chain([&self.c]).flatten().all(|e| e.1 .0[1..] == [0, 0])
    }
}

#[derive(Default, Clone, Debug)]
pub struct Count {
    pub hash: usize,
    pub mul: usize,
    pub dot: usize,
    pub lin: usize,
    pub aux: usize,
    pub alu: usize,
}

/// What set-up took, in the order of taking: the advice from which Lean's checks find their way in the matrices.
#[derive(Default, Clone)]
pub struct Trace {
    pub on: bool,
    /// columns of free words
    pub words: Vec<u32>,
    /// blocks of calls
    pub calls: Vec<u32>,
    /// blocks of adders
    pub adders: Vec<u32>,
    /// blocks whose call shows the upper half of its output
    pub upper: Vec<u32>,
    /// every column that the gadgets wrote, with the feature feed
    pub places: Vec<u32>,
    /// columns that take a value from outside: hints, and words that a call reads fresh
    pub given: Vec<u32>,
}

/// The allocator and the constraints of one region: slots lo..hi, where slot s is block s * step + off.
#[derive(Default)]
struct Region {
    step: usize,
    off: usize,
    hi: usize,
    /// next slot for a call
    next: usize,
    /// next free word (slot, word)
    aux: (usize, usize),
    /// adder inputs used as free words, from the top down
    spare: (usize, usize),
    /// next slot for an adder
    alu: usize,
    /// words that calls left unused, as 256 * slot + word
    free: Vec<u32>,
    /// constraints over F, and constraints over K that are packed three to a row at the end
    frows: Vec<Row>,
    krows: Vec<Row>,
    /// the constraints packed so far
    lanes: Lanes,
    /// for copies after the first: a running hash of the constraints, in place of the lists
    digest: u64,
}
impl Region {
    fn new(lo: usize, hi: usize, step: usize, off: usize, aux: usize) -> Region {
        Region { step, off, hi, next: lo, aux: (lo, aux), spare: (hi, 2), alu: lo, ..Default::default() }
    }
}

/// Where a compiler of further constraints takes columns and puts rows: the main region, or the region that is
/// stored once for all copies. Columns of the latter are those of copy 0.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Part {
    Main,
    Copies,
}

/// A call computed ahead of time, sixteen at once. It is used only if the inputs match.
#[derive(Clone, Copy, Default)]
pub struct Ahead {
    pub x: [u64; 12],
    pub t: u64,
    pub lf: u64,
    pub out: Dg,
}

pub struct Cx {
    pub mode: Mode,
    pub ok: bool,
    /// constraints that failed since the last call of stage, and the stages at which some failed
    failed: usize,
    pub faults: Vec<(&'static str, usize)>,
    pub n: Count,
    pub trace: Trace,
    pub ahead: Vec<Ahead>,
    pub ahead_at: usize,
    wide: bool,
    /// words of a block, first block outside the mask zone, end of the table, log of the rows of a matrix
    words: usize,
    zb: usize,
    end: usize,
    ng: usize,
    w: Vec<u64>,
    stride: usize,
    /// the first word of a block that the table holds
    off: usize,
    s: Region,
    copies: Vec<Region>,
    /// the copy whose region is in s
    inside: Option<usize>,
    first_copied: usize,
    public_set: u8,
    shape: Option<Shape>,
}

impl Cx {
    pub fn native() -> Cx {
        Cx {
            mode: Mode::Native,
            ok: true,
            failed: 0,
            faults: vec![],
            n: Count::default(),
            trace: Trace::default(),
            ahead: vec![],
            ahead_at: 0,
            wide: false,
            words: 0,
            zb: 0,
            end: 0,
            ng: 0,
            w: vec![],
            stride: 0,
            off: 0,
            s: Region::default(),
            copies: vec![],
            inside: None,
            first_copied: 0,
            public_set: 1,
            shape: None,
        }
    }
    pub fn new(mode: Mode, sh: &Shape) -> Cx {
        Cx::with_buffer(mode, sh, vec![])
    }
    /// buf is a buffer to reuse for the words.
    pub fn with_buffer(mode: Mode, sh: &Shape, mut buf: Vec<u64>) -> Cx {
        let mut c = Cx::native();
        (c.mode, c.wide, c.words, c.zb, c.end, c.ng) = (mode, sh.wide(), sh.words(), sh.zb(), sh.cap(), sh.nb + 2);
        c.shape = Some(sh.clone());
        c.s = Region::new(c.zb, c.end, 1, 0, c.first_aux());
        c.s.next += 1; // the first block holds the public words
        if mode != Mode::Native {
            c.off = if c.wide { J_T } else { 0 };
            c.stride = (c.words - c.off).next_multiple_of(8);
            buf.clear();
            buf.resize(c.stride * c.end.next_multiple_of(64), 0);
            c.w = buf;
            c.set(c.one(), 1);
        }
        c
    }
    /// Notes a condition that must hold.
    #[inline(always)]
    pub fn need(&mut self, b: bool) {
        self.ok &= b;
        self.failed += !b as usize;
    }
    /// Names the checks made since the last call, if any of them failed.
    pub fn stage(&mut self, name: &'static str) {
        if self.failed > 0 {
            self.faults.push((name, std::mem::take(&mut self.failed)));
        }
    }
    pub fn wide(&self) -> bool {
        self.wide
    }
    fn first_aux(&self) -> usize {
        if self.wide {
            J_HI + 4
        } else {
            J_AND + 1
        }
    }
    /// The column of the constant 1.
    pub fn one(&self) -> u32 {
        (256 * self.zb + J_M) as u32
    }
    /// Writes a word by its column.
    #[inline(always)]
    pub fn set(&mut self, col: u32, v: u64) {
        self.w[(col as usize >> 8) * self.stride + (col as usize & 255) - self.off] = v;
    }
    #[inline(always)]
    pub fn get(&self, col: u32) -> u64 {
        self.w[(col as usize >> 8) * self.stride + (col as usize & 255) - self.off]
    }
    /// The word at a column, as a value.
    pub fn at(&self, col: u32) -> Kv {
        let v = if self.mode == Mode::Native { 0 } else { self.get(col) };
        Kv(Fv { v: F::k(v), lc: self.single(col, F::ONE) })
    }
    #[inline(always)]
    fn single(&self, col: u32, c: F) -> Lc {
        if self.mode == Mode::Setup {
            Lc(Some(Box::new(vec![(col, c)])))
        } else {
            Lc(None)
        }
    }

    /// Keeps the blocks below first for ordinary use, and deals the rest to k copies (a power of two), which must
    /// run the same gadget code. Their constraints are stored once.
    pub fn parallel(&mut self, first: usize, k: usize) {
        if self.mode == Mode::Native {
            return;
        }
        assert!(k.is_power_of_two() && self.copies.is_empty() && self.end % k == 0);
        let first = first.next_multiple_of(k);
        assert!(self.s.next <= first && self.s.aux.0 < first && self.s.spare.1 == 2);
        (self.first_copied, self.s.hi, self.s.spare.0) = (first, first, first);
        self.copies = (0..k).map(|i| Region::new(first / k, self.end / k, k, i, self.first_aux())).collect();
    }
    /// Call first. Writes the words of each copy of the shape's bit region, and returns those that glue may read (the others
    /// are zero forms). Ordinary blocks follow the region.
    pub fn bit_region(&mut self, r: &crate::region::Region, copies: &[Vec<u64>]) -> Vec<Vec<Kv>> {
        let kc = lg(copies.len());
        if self.mode == Mode::Native {
            self.need(copies.iter().all(|w| r.holds(w)));
        } else {
            let g = self.shape.as_ref().unwrap().ring.expect("a shape with a region");
            assert!(
                g == r.ring(kc, g.table) && copies.len() == 1 << kc && self.zb == 0 && self.n.hash + self.n.aux + self.n.alu == 0
            );
            self.s = Region::new(g.end << kc, self.end, 1, 0, self.first_aux());
            self.s.free =
                (0..1 << kc).flat_map(|n| r.unused.iter().map(move |p| crate::region::Region::column(*p, kc, n))).collect();
        }
        let mut o = vec![];
        for (n, w) in copies.iter().enumerate() {
            let mut put = |i: usize| {
                let col = crate::region::Region::column(r.pos[i], kc, n);
                let k = self.var(col as usize >> 8, col as usize & 255, w[i]);
                if r.io[i] {
                    k
                } else {
                    Kv::default()
                }
            };
            let v: Vec<Kv> = (0..w.len()).map(&mut put).collect();
            self.eqk(&v[0], &self.ck(!0));
            o.push(v);
        }
        o
    }
    /// From here on, calls and adders take the blocks from this one on.
    pub fn resume(&mut self, block: usize) {
        (self.s.next, self.s.alu) = (block, block);
    }
    /// Replaces the free words by these columns, which are taken from the end.
    pub fn free_words(&mut self, columns: Vec<u32>) {
        (self.s.free, self.s.aux.0, self.s.spare.0) = (columns, self.s.hi, self.s.hi);
    }
    /// Runs f in the region of copy i.
    pub fn copy<T>(&mut self, i: usize, f: impl FnOnce(&mut Cx) -> T) -> T {
        if self.copies.is_empty() {
            return f(self);
        }
        assert!(self.inside.is_none());
        std::mem::swap(&mut self.s, &mut self.copies[i]);
        self.inside = Some(i);
        let r = f(self);
        self.inside = None;
        std::mem::swap(&mut self.s, &mut self.copies[i]);
        r
    }
    /// The number of copies (1 if none) and the first copied block (0 if none).
    pub fn copies(&self) -> (usize, usize) {
        (self.copies.len().max(1), self.first_copied)
    }

    #[inline(always)]
    fn block(&self, slot: usize) -> usize {
        slot * self.s.step + self.s.off
    }
    #[inline(always)]
    fn var(&mut self, slot: usize, j: usize, v: u64) -> Kv {
        if self.mode == Mode::Native {
            return Kv::plain(v);
        }
        let b = self.block(slot);
        self.w[b * self.stride + j - self.off] = v;
        if cfg!(feature = "feed") && self.mode == Mode::Setup {
            self.trace.places.push((256 * b + j) as u32);
        }
        Kv(Fv { v: F::k(v), lc: self.single((256 * b + j) as u32, F::ONE) })
    }
    #[inline(always)]
    pub fn cf(&self, c: F) -> Fv {
        Fv { v: c, lc: if c.is_zero() { Lc(None) } else { self.single(self.one(), c) } }
    }
    #[inline(always)]
    pub fn ck(&self, c: u64) -> Kv {
        Kv(self.cf(F::k(c)))
    }
    pub fn cd(&self, d: &Dg) -> Dv {
        std::array::from_fn(|i| self.ck(d[i]))
    }
    /// 1 + a
    pub fn not(&self, a: &Fv) -> Fv {
        a.add(&self.cf(F::ONE))
    }
    /// Public word i, for i in 1..8.
    pub fn public(&mut self, i: usize, v: &Kv) {
        assert!(i < 8 && self.public_set >> i & 1 == 0 && self.inside.is_none());
        self.public_set |= 1 << i;
        let p = self.var(self.zb, J_M + i, v.v());
        self.eqk(&p, v);
    }

    /// Takes a free word: (slot, word).
    #[inline(always)]
    fn take_word(&mut self) -> (usize, usize) {
        let (words, first) = (self.words, self.first_aux());
        let s = &mut self.s;
        if let Some(i) = s.free.pop() {
            return (i as usize >> 8, i as usize & 255);
        }
        if s.aux.1 >= words {
            s.aux = (s.aux.0 + 1, first);
        }
        if s.aux.0 < s.hi {
            s.aux.1 += 1;
            return (s.aux.0, s.aux.1 - 1);
        }
        if s.spare.1 == 2 {
            assert!(s.spare.0 > s.alu, "out of free words");
            s.spare = (s.spare.0 - 1, 0);
        }
        s.spare.1 += 1;
        assert!(!self.wide, "out of free words");
        (s.spare.0, J_X + s.spare.1 - 1)
    }
    /// A fresh unconstrained word.
    #[inline(always)]
    pub fn word(&mut self, v: u64) -> Kv {
        self.n.aux += 1;
        if self.mode == Mode::Native {
            return Kv::plain(v);
        }
        let (slot, j) = self.take_word();
        if self.trace.on {
            let c = 256 * self.block(slot) + j;
            self.trace.words.push(c as u32);
        }
        self.var(slot, j, v)
    }
    /// A fresh word that no constraint computes.
    pub fn hint(&mut self, v: u64) -> Kv {
        let w = self.word(v);
        if self.trace.on {
            self.trace.given.extend(w.column());
        }
        w
    }
    /// A fresh element: three words.
    #[inline(always)]
    pub fn elem(&mut self, v: F) -> Fv {
        if self.mode == Mode::Native {
            return Fv { v, lc: Lc(None) };
        }
        let s = &mut self.s;
        if self.mode == Mode::Witness && s.free.is_empty() && s.aux.1 + 3 <= self.words && s.aux.0 < s.hi {
            let i = (s.aux.0 * s.step + s.off) * self.stride + s.aux.1 - self.off;
            s.aux.1 += 3;
            self.w[i..i + 3].copy_from_slice(&v.0);
            return Fv { v, lc: Lc(None) };
        }
        let w = [self.word(v.0[0]), self.word(v.0[1]), self.word(v.0[2])];
        Fv::pack(&w)
    }
    pub fn digest(&mut self, d: &Dg) -> Dv {
        std::array::from_fn(|i| self.word(d[i]))
    }

    #[cold]
    #[inline(never)]
    fn record(&mut self, over_k: bool, ps: &[(&Fv, &Fv)], c: &Fv) {
        // a value that its form does not give would be checked natively and left out of the rows
        let wired = |x: &Fv| x.lc.terms().iter().fold(x.v, |s, e| s + e.1.mulk(self.get(e.0))).is_zero();
        assert!(wired(c) && ps.iter().all(|p| wired(p.0) && wired(p.1)), "a value without its form");
        let ps = ps.iter().map(|p| (p.0.form(), p.1.form())).collect();
        self.push(over_k, Row { ps, c: c.form() });
    }
    fn push(&mut self, over_k: bool, mut r: Row) {
        r.ps.retain(|p| !p.0.is_empty() && !p.1.is_empty());
        if r.ps.is_empty() && r.c.is_empty() {
            return;
        }
        if let Some(i) = self.inside {
            // every copy must give the same constraints, up to the shift of its blocks
            let (first, mut h) = (256 * self.first_copied as u32, self.s.digest);
            for f in r.ps.iter().flat_map(|p| [&p.0, &p.1]).chain([&r.c]) {
                for e in f {
                    let col = if e.0 >= first { e.0 - 256 * i as u32 } else { e.0 };
                    assert!(col < first || (col as usize >> 8) % self.s.step == 0, "a copy reads another copy");
                    for x in [col as u64, e.1 .0[0], e.1 .0[1], e.1 .0[2]] {
                        h = (h ^ x).wrapping_mul(0x9e3779b97f4a7c15).rotate_left(29);
                    }
                }
                h = h.wrapping_add(1);
            }
            self.s.digest = h;
            if i > 0 {
                return;
            }
        }
        assert!(!over_k || r.over_k());
        if over_k { &mut self.s.krows } else { &mut self.s.frows }.push(r);
    }
    #[inline(always)]
    fn rec(&mut self, over_k: bool, ps: &[(&Fv, &Fv)], c: &Fv) {
        if self.mode == Mode::Setup {
            self.record(over_k, ps, c);
        }
    }
    /// a b = c
    pub fn enforce(&mut self, a: &Fv, b: &Fv, c: &Fv) {
        self.need(a.v * b.v == c.v);
        self.rec(false, &[(a, b)], c);
    }
    /// a b = c, over K
    pub fn enforcek(&mut self, a: &Kv, b: &Kv, c: &Kv) {
        self.need(kmul(a.v(), b.v()) == c.v());
        self.rec(true, &[(&a.0, &b.0)], &c.0);
    }
    /// The sum of at most eight products equals c.
    pub fn dot_is(&mut self, g: &[(&Fv, &Fv)], c: &Fv) {
        assert!(g.len() <= 8);
        self.need(g.iter().fold(F::ZERO, |s, x| s + x.0.v * x.1.v) == c.v);
        self.rec(false, g, c);
    }
    /// c plus a sum of products, with one constraint and one fresh element for every eight products.
    pub fn dot<'a>(&mut self, p: impl IntoIterator<Item = (&'a Fv, &'a Fv)>, c: &Fv) -> Fv {
        let mut p = p.into_iter().fuse();
        if self.mode == Mode::Native {
            let mut s = Wide::zero();
            p.for_each(|(a, b)| s.acc(a.v.wide(&b.v)));
            return Fv { v: s.red() + c.v, lc: Lc(None) };
        }
        let mut c = c.clone();
        while let Some(first) = p.next() {
            let (mut g, mut n) = ([first; 8], 1);
            while n < 8 {
                let Some(x) = p.next() else { break };
                g[n] = x;
                n += 1;
            }
            let mut s = Wide::zero();
            for (a, b) in &g[..n] {
                s.acc(a.v.wide(&b.v));
            }
            let o = self.elem(s.red() + c.v);
            if self.mode == Mode::Setup {
                self.record(false, &g[..n], &o.add(&c));
            }
            c = o;
        }
        c
    }
    #[inline(always)]
    pub fn mul(&mut self, a: &Fv, b: &Fv) -> Fv {
        let o = self.elem(a.v * b.v);
        self.rec(false, &[(a, b)], &o);
        o
    }
    /// a b + c
    #[inline(always)]
    pub fn mul_add(&mut self, a: &Fv, b: &Fv, c: &Fv) -> Fv {
        let o = self.elem(a.v * b.v + c.v);
        if self.mode == Mode::Setup {
            self.record(false, &[(a, b)], &o.add(c));
        }
        o
    }
    #[inline(always)]
    pub fn mulk(&mut self, a: &Kv, b: &Kv) -> Kv {
        let o = self.word(kmul(a.v(), b.v()));
        self.rec(true, &[(&a.0, &b.0)], &o.0);
        o
    }
    /// a / b. If b = 0, it cannot be met unless a = 0, and then the quotient is free.
    pub fn div(&mut self, a: &Fv, b: &Fv) -> Fv {
        self.div_by(a, b, a.v * b.v.inv())
    }
    /// a / b, with the quotient supplied
    pub fn div_by(&mut self, a: &Fv, b: &Fv, q: F) -> Fv {
        let q = self.elem(q);
        self.enforce(&q, b, a);
        q
    }
    pub fn zero(&mut self, a: &Fv) {
        self.need(a.v.is_zero());
        if self.mode == Mode::Setup {
            for k in a.unpack() {
                self.record(true, &[], &k.0);
            }
        }
    }
    pub fn eq(&mut self, a: &Fv, b: &Fv) {
        self.zero(&a.add(b));
    }
    #[inline(always)]
    pub fn eqk(&mut self, a: &Kv, b: &Kv) {
        self.need(a.v() == b.v());
        if self.mode == Mode::Setup {
            self.record(true, &[], &a.xor(b).0);
        }
    }
    pub fn eqd(&mut self, a: &[Kv], b: &[Kv]) {
        for i in 0..4 {
            self.eqk(&a[i], &b[i]);
        }
    }
    #[inline(always)]
    pub fn bit(&mut self, v: bool) -> Kv {
        let b = self.word(v as u64);
        self.rec(true, &[(&b.0, &b.0)], &b.0);
        b
    }
    /// Bits lo..hi of a word whose other bits must be zero.
    pub fn bits(&mut self, w: &Kv, lo: u32, hi: u32) -> Vec<Kv> {
        let mut s = Kv::default();
        let mut out = Vec::with_capacity((hi - lo) as usize);
        for i in lo..hi {
            let b = self.bit(w.v() >> i & 1 == 1);
            s.acc_bit(&b, 1 << i);
            out.push(b);
        }
        self.eqk(&s, w);
        out
    }
    /// y if b is set, else x, where b must be a bit
    pub fn selk(&mut self, b: &Kv, x: &Kv, y: &Kv) -> Kv {
        self.mulk(b, &x.xor(y)).xor(x)
    }

    #[inline(always)]
    fn input(&mut self, slot: usize, j: usize, i: In) -> Kv {
        match i {
            In::New(v) => {
                if self.trace.on {
                    let c = 256 * self.block(slot) + j;
                    self.trace.given.push(c as u32);
                }
                self.var(slot, j, v)
            }
            In::Wire(k) => {
                let p = self.var(slot, j, k.v());
                self.eqk(&p, k);
                p
            }
            In::Zero => {
                let p = self.var(slot, j, 0);
                self.eqk(&p, &Kv::default());
                p
            }
        }
    }
    #[inline(always)]
    fn take_call(&mut self) -> usize {
        self.n.hash += 1;
        if self.mode == Mode::Native {
            return 0;
        }
        let slot = self.s.next;
        self.s.next += 1;
        assert!(slot < self.s.hi, "out of blocks");
        if self.trace.on {
            let b = self.block(slot);
            self.trace.calls.push(b as u32);
        }
        slot
    }
    #[inline(always)]
    fn free_cur(&mut self, slot: usize) {
        if self.mode != Mode::Native {
            self.s.free.extend((0..4).map(|w| (256 * slot + J_CUR + w) as u32));
        }
    }
    /// One compression, with counter t, length and flags lf, and twelve inputs (chaining value, then message).
    /// With sel = (cur, e), each set bit h < 6 of e makes input words 2h and 2h + 1 equal to their half of cur.
    /// The caller's constraints keep lf to a length and flags, and e below 64. Returns the inputs and the lower half of the output.
    pub fn compress(&mut self, t: &Kv, lf: &Kv, inp: &[In; 12], sel: Option<(&Dv, Kv)>) -> ([Kv; 12], Dv) {
        let slot = self.take_call();
        let x: [u64; 12] = inp.map(|i| match i {
            In::New(v) => v,
            In::Wire(k) => k.v(),
            In::Zero => 0,
        });
        self.need(lf.v() & !0xff_0000_00ff == 0);
        if let Some((cur, e)) = &sel {
            self.need(e.v() < 64 && (0..12).all(|i| e.v() >> (i / 2) & 1 == 0 || x[i] == cur[i % 4].v()));
        }
        let out = match self.ahead.get(self.ahead_at) {
            Some(p) if p.x == x && p.t == t.v() && p.lf == lf.v() => {
                self.ahead_at += 1;
                p.out
            }
            _ => compress(x[..4].try_into().unwrap(), x[4..].try_into().unwrap(), t.v(), lf.v()),
        };
        if self.mode != Mode::Setup {
            if self.mode == Mode::Witness {
                let i = self.block(slot) * self.stride + J_T - self.off;
                let z = &mut self.w[i..i + 22];
                z[0] = t.v();
                z[1] = lf.v() ^ 1 << CTL;
                z[2..10].copy_from_slice(&x[4..]);
                z[10..14].copy_from_slice(&x[..4]);
                z[18..].copy_from_slice(&out);
                if let Some((cur, e)) = &sel {
                    z[1] ^= e.v() << (CTL + 1);
                    z[14..18].copy_from_slice(&dval(&cur[..]));
                } else {
                    self.free_cur(slot);
                }
            }
            return (x.map(Kv::plain), out.map(Kv::plain));
        }
        let iv = std::array::from_fn(|i| self.input(slot, if i < 4 { J_CV + i } else { J_M + i - 4 }, inp[i]));
        self.input(slot, J_T, In::Wire(t));
        let mut ctl = lf.xor(&self.ck(1 << CTL));
        if let Some((cur, e)) = sel {
            ctl.acc(&e.scale(2 << CTL));
            for w in 0..4 {
                self.input(slot, J_CUR + w, In::Wire(&cur[w]));
            }
        } else {
            self.free_cur(slot);
        }
        self.input(slot, J_LF, In::Wire(&ctl));
        (iv, std::array::from_fn(|w| self.var(slot, J_OUT + w, out[w])))
    }
    /// One compression with both halves of its output. Returns the inputs too.
    pub fn compress64(&mut self, t: &Kv, lf: u64, inp: &[In; 12]) -> ([Kv; 12], [Kv; 8]) {
        let slot = self.take_call();
        let iv: [Kv; 12] = std::array::from_fn(|i| self.input(slot, if i < 4 { J_CV + i } else { J_M + i - 4 }, inp[i]));
        self.input(slot, J_T, In::Wire(t));
        let ctl = self.ck(lf | if self.wide { 1 } else { 0x81 } << CTL);
        self.input(slot, J_LF, In::Wire(&ctl));
        let upper = if self.wide { J_HI } else { J_CUR };
        if self.wide {
            self.free_cur(slot);
        }
        if self.mode == Mode::Setup {
            let b = self.block(slot);
            self.trace.upper.push(b as u32);
        }
        let o = compress64(&dval(&iv), &std::array::from_fn(|i| iv[4 + i].v()), t.v(), lf);
        let out = std::array::from_fn(|i| self.var(slot, if i < 4 { J_OUT + i } else { upper + i - 4 }, o[i / 4][i % 4]));
        (iv, out)
    }
    /// A node of a binary tree: the message is (cur, sibling), or (sibling, cur) if b is set, where b must be a bit.
    pub fn node(&mut self, t: &Kv, lf: u64, key: &Dv, cur: &Dv, b: &Kv, sibling: &Dg) -> Dv {
        let (lf, mut e) = (self.ck(lf), self.ck(12));
        e.acc_bit(b, 60);
        let side = 1 + (b.v() & 1) as usize;
        let inp = std::array::from_fn(|i| match i / 4 {
            0 => In::Wire(&key[i]),
            h if h == side => In::New(cur[i % 4].v()),
            _ => In::New(sibling[i % 4]),
        });
        self.compress(t, &lf, &inp, Some((cur, e))).1
    }
    /// (x + y + cin mod 2^64, carry out, x AND y), where cin must be a bit.
    pub fn alu(&mut self, x: &Kv, y: &Kv, cin: &Kv) -> (Kv, Kv, Kv) {
        let slot = self.take_adder();
        let xx = self.input(slot, J_X, In::Wire(x));
        let yy = self.input(slot, J_Y, In::Wire(y));
        let cb = cin.v() & 1;
        let s = x.v() as u128 + y.v() as u128 + cb as u128;
        let c = self.var(slot, J_C, s as u64 ^ x.v() ^ y.v());
        let co = self.var(slot, J_CO, (s >> 64) as u64 | cb << 1).xor(&cin.scale(2));
        self.enforcek(&co, &co, &co);
        let and = self.var(slot, J_AND, x.v() & y.v());
        (xx.xor(&yy).xor(&c), co, and)
    }
    /// x AND y
    pub fn and(&mut self, x: &Kv, y: &Kv) -> Kv {
        let slot = self.take_adder();
        self.input(slot, J_X, In::Wire(x));
        self.input(slot, J_Y, In::Wire(y));
        let s = x.v() as u128 + y.v() as u128;
        self.var(slot, J_C, s as u64 ^ x.v() ^ y.v());
        self.var(slot, J_CO, (s >> 64) as u64);
        self.var(slot, J_AND, x.v() & y.v())
    }
    fn take_adder(&mut self) -> usize {
        assert!(!self.wide, "wide blocks have no adder");
        self.n.alu += 1;
        if self.mode == Mode::Native {
            return 0;
        }
        let slot = self.s.alu;
        self.s.alu += 1;
        assert!(slot < self.s.spare.0, "out of adders");
        if self.trace.on {
            let b = self.block(slot);
            self.trace.adders.push(b as u32);
        }
        slot
    }
    /// The bit [x < y], for little-endian integers of several words. In a wide circuit, which has no adder, both
    /// are single words below 2^16.
    pub fn less(&mut self, x: &[Kv], y: &[Kv]) -> Kv {
        if self.wide {
            assert!(x.len() == 1);
            let (a, b) = (self.bits(&x[0], 0, 16), self.bits(&y[0], 0, 16));
            let mut l = Kv::default();
            for i in 0..16 {
                l = self.selk(&a[i].xor(&b[i]), &l, &b[i]);
            }
            return l;
        }
        let (mut c, ones) = (self.ck(1), self.ck(!0));
        for i in 0..x.len() {
            c = self.alu(&x[i], &y[i].xor(&ones), &c).1;
        }
        c.xor(&self.ck(1))
    }

    // Access for a compiler that lays out further constraints itself (set-up mode).

    fn in_part<T>(&mut self, p: Part, f: impl Fn(&mut Cx) -> T) -> T {
        if p == Part::Main || self.copies.is_empty() {
            return f(self);
        }
        for i in 1..self.copies.len() {
            self.copy(i, &f);
        }
        self.copy(0, f)
    }
    /// Takes a block for a call. Its words 166 to 187 are the caller's.
    pub fn alloc_block(&mut self, p: Part) -> u32 {
        self.in_part(p, |c| {
            let s = c.take_call();
            c.block(s) as u32
        })
    }
    /// Hands back the cur words of a block that alloc_block gave.
    pub fn release_cur(&mut self, p: Part, block: u32) {
        self.in_part(p, |c| {
            let s = block as usize / c.s.step;
            c.free_cur(s)
        })
    }
    /// Takes a block that makes no call. With word 167 at zero, its counter, inputs and cur are free words.
    pub fn release_block(&mut self, p: Part) {
        self.in_part(p, |c| {
            let s = c.take_call();
            c.s.free.extend([J_T].into_iter().chain(J_M..J_OUT).map(|w| (256 * s + w) as u32));
            0
        });
    }
    /// Takes a free word, and returns its column.
    pub fn alloc_word(&mut self, p: Part) -> u32 {
        self.in_part(p, |c| {
            let (s, j) = c.take_word();
            (256 * c.block(s) + j) as u32
        })
    }
    /// Takes an adder, and returns its block.
    pub fn alloc_adder(&mut self, p: Part) -> u32 {
        self.in_part(p, |c| {
            let s = c.take_adder();
            c.block(s) as u32
        })
    }
    /// Adds a constraint with at most eight products. One over K (all coefficients in K) is packed with others;
    /// one over F takes a row of its own.
    pub fn push_row(&mut self, p: Part, over_k: bool, mut r: Row) {
        for f in r.ps.iter_mut().flat_map(|p| [&mut p.0, &mut p.1]).chain([&mut r.c]) {
            normalize(f);
        }
        assert!(r.ps.len() <= 8 && (!over_k || r.over_k()));
        let s = if p == Part::Main || self.copies.is_empty() { &mut self.s } else { &mut self.copies[0] };
        r.ps.retain(|p| !p.0.is_empty() && !p.1.is_empty());
        if !r.ps.is_empty() || !r.c.is_empty() {
            if over_k { &mut s.krows } else { &mut s.frows }.push(r);
        }
    }
    /// What is left in a part: blocks for calls, free words (adder inputs not counted), adders.
    pub fn left(&self, p: Part) -> [usize; 3] {
        let s = if p == Part::Main || self.copies.is_empty() { &self.s } else { &self.copies[0] };
        let per = self.words - self.first_aux();
        let aux = s.free.len() + (s.hi - s.aux.0.min(s.hi)) * per - if s.aux.0 < s.hi { s.aux.1 - self.first_aux() } else { 0 };
        [s.hi - s.next, aux, if self.wide { 0 } else { s.spare.0 - s.alu }]
    }

    /// Gives the constraints so far their rows. Circuits that begin alike then have these rows in common, and the
    /// decider evaluates them once.
    pub fn flush(&mut self) {
        let first = self.k_first();
        for s in self.copies.iter_mut().take(1).chain([&mut self.s]) {
            s.lanes.pack(std::mem::take(&mut s.frows), std::mem::take(&mut s.krows), first);
        }
    }
    /// The words and, in set-up mode, the matrices. Public words that were not set are zero.
    pub fn finish(mut self, id: u64) -> (Table, Option<Circuit>) {
        for i in 1..8 {
            if self.public_set >> i & 1 == 0 {
                self.public(i, &Kv::default());
            }
        }
        let circuit = (self.mode == Mode::Setup).then(|| {
            assert!(self.copies.iter().all(|c| c.digest == self.copies[0].digest), "the copies differ");
            let k = self.copies.len().max(1);
            self.flush();
            let mut main = std::mem::take(&mut self.s.lanes);
            let mut rep = self.copies.first_mut().map(|c| std::mem::take(&mut c.lanes)).unwrap_or_default();
            // a circuit whose region has no sum lane has no sums of products: all these rows go to the product lane
            let flat = self.shape.as_ref().unwrap().ring.is_some_and(|g| !g.lane());
            assert!(!flat || main.dot.len() == main.singles.len() && self.copies.is_empty(), "a sum of products");
            Lanes::balance(&mut main, &mut rep, k, 1 << self.ng);
            if flat {
                let moved = main.dot.split_off(main.singles.len());
                main.mul.extend(main.singles.drain(..).flatten().chain(moved));
                main.dot.clear();
            }
            self.n.mul = main.mul.len() + k * rep.mul.len();
            self.n.dot = main.dot.len() + k * rep.dot.len();
            self.n.lin = main.lin.len() + k * rep.lin.len();
            let fits = self.n.mul.max(self.n.dot).max(self.n.lin) <= 1 << self.ng;
            assert!(fits, "out of rows: {:?}", self.n);
            let (sh, kb) = (self.shape.clone().unwrap(), k.trailing_zeros() as usize);
            let c = Circuit { id, sh, kb, tb: self.first_copied, rep: rep.matrices(), top: main.matrices() };
            assert!(c.in_range(), "a row reads a word that glue may not read");
            c
        });
        (Table { w: self.w, stride: self.stride, off: self.off }, circuit)
    }
    /// Circuits on plain calls keep the first factor of every packed product in K, as the Lean check of the prime design reads them.
    fn k_first(&self) -> bool {
        self.shape.as_ref().is_some_and(|s| s.plain)
    }
    /// Linear, product and sum rows packed so far, in one copy and outside the copies.
    pub fn packed(&self) -> [[usize; 3]; 2] {
        [self.copies.first(), Some(&self.s)].map(|s| s.map_or([0; 3], |s| [s.lanes.lin.len(), s.lanes.mul.len(), s.lanes.dot.len()]))
    }
    /// Rows that the constraints so far take in each lane (products, linear, sums), copies counted.
    pub fn rows(&self) -> [usize; 3] {
        let f = |s: &Region| {
            let mut l = s.lanes.clone();
            l.pack(s.frows.clone(), s.krows.clone(), self.k_first());
            l
        };
        let (mut a, mut b) = (f(&self.s), self.copies.first().map(f).unwrap_or_default());
        let k = self.copies.len().max(1);
        Lanes::balance(&mut a, &mut b, k, 1 << self.ng);
        [a.mul.len() + k * b.mul.len(), a.lin.len() + k * b.lin.len(), a.dot.len() + k * b.dot.len()]
    }
}

/// The constraints of a region, dealt to the three lanes.
#[derive(Default, Clone)]
struct Lanes {
    /// the constraints met so far, to drop repeats
    seen: HashSet<Row>,
    mul: Vec<Row>,
    lin: Vec<Form>,
    dot: Vec<Row>,
    /// for the last rows of dot that hold single products over K, those products
    singles: Vec<Vec<Row>>,
}
/// y^j times a form over K
fn lift(f: &Form, j: usize) -> impl Iterator<Item = (u32, F)> + '_ {
    f.iter().map(move |e| {
        let mut c = [0; 3];
        c[j] = e.1 .0[0];
        (e.0, F(c))
    })
}
fn join(fs: &[&Form]) -> Form {
    let mut v = fs.iter().enumerate().flat_map(|(j, f)| lift(f, j)).collect();
    normalize(&mut v);
    v
}
impl Lanes {
    /// Three constraints over K, weighted by 1, y and y^2, make one over F. Products that share a factor need
    /// only one product over F.
    fn pack(&mut self, frows: Vec<Row>, krows: Vec<Row>, k_first: bool) {
        let o = self;
        for r in frows {
            if o.seen.insert(r.clone()) {
                match r.ps.len() {
                    0 => o.lin.push(r.c),
                    1 => o.mul.push(r),
                    _ => {
                        o.dot.push(r);
                        o.singles.clear();
                    }
                }
            }
        }
        let (mut lin, mut single, mut many) = (vec![], vec![], vec![]);
        for r in krows {
            if o.seen.insert(r.clone()) {
                match r.ps.len() {
                    0 => lin.push(r.c),
                    1 => single.push(r),
                    _ => many.push(r),
                }
            }
        }
        o.lin.extend(lin.chunks(3).map(|g| join(&g.iter().collect::<Vec<_>>())));
        for side in 0..2 - k_first as usize {
            let mut groups: HashMap<&Form, Vec<usize>> = HashMap::new();
            let mut taken = vec![false; single.len()];
            for (i, r) in single.iter().enumerate() {
                let g = groups.entry(if side == 0 { &r.ps[0].0 } else { &r.ps[0].1 }).or_default();
                g.push(i);
                if g.len() == 3 {
                    let q: Vec<&Row> = g.drain(..).inspect(|&i| taken[i] = true).map(|i| &single[i]).collect();
                    let part = |f: fn(&Row) -> &Form| join(&q.iter().map(|r| f(r)).collect::<Vec<_>>());
                    let p = if side == 0 {
                        (r.ps[0].0.clone(), part(|r| &r.ps[0].1))
                    } else {
                        (part(|r| &r.ps[0].0), r.ps[0].1.clone())
                    };
                    o.mul.push(Row { ps: vec![p], c: part(|r| &r.c) });
                }
            }
            let mut i = 0;
            single.retain(|_| {
                i += 1;
                !taken[i - 1]
            });
        }
        // the rest go three to a sum of eight products: long ones first, filled up with single products
        many.sort_by_key(|r| r.ps.len());
        loop {
            let Some(first) = many.pop().or_else(|| single.pop()) else { break };
            let mut g = vec![first];
            while g.len() < 3 {
                let room = 8 - g.iter().map(|r| r.ps.len()).sum::<usize>();
                let fit = many.partition_point(|r| r.ps.len() <= room);
                if fit > 0 {
                    g.push(many.remove(fit - 1));
                } else if room > 0 && !single.is_empty() {
                    g.push(single.pop().unwrap());
                } else {
                    break;
                }
            }
            let ps = g
                .iter()
                .enumerate()
                .flat_map(|(j, r)| {
                    let one = move |p: &(Form, Form)| {
                        if k_first { (p.0.clone(), lift(&p.1, j).collect()) } else { (lift(&p.0, j).collect(), p.1.clone()) }
                    };
                    r.ps.iter().map(one)
                })
                .collect();
            o.dot.push(Row { ps, c: join(&g.iter().map(|r| &r.c).collect::<Vec<_>>()) });
            if g.iter().all(|r| r.ps.len() == 1) {
                o.singles.push(g);
            } else {
                o.singles.clear();
            }
        }
    }
    /// Moves rows between lanes until each has at most cap rows, if that can be done.
    fn balance(main: &mut Lanes, rep: &mut Lanes, k: usize, cap: usize) {
        while main.dot.len() + k * rep.dot.len() > cap {
            let l = if main.singles.is_empty() { &mut *rep } else { &mut *main };
            let Some(g) = l.singles.pop() else { break };
            l.dot.pop();
            l.mul.extend(g);
        }
        while main.mul.len() + k * rep.mul.len() > cap && main.dot.len() + k * rep.dot.len() + k <= cap {
            let l = if main.mul.is_empty() { &mut *rep } else { &mut *main };
            let r = l.mul.pop().unwrap();
            l.dot.push(r);
        }
        while main.lin.len() + k * rep.lin.len() > cap {
            let (mul, dot) = (main.mul.len() + k * rep.mul.len(), main.dot.len() + k * rep.dot.len());
            if mul.min(dot) + k > cap {
                break;
            }
            let l = if main.lin.is_empty() { &mut *rep } else { &mut *main };
            let r = Row { ps: vec![], c: l.lin.pop().unwrap() };
            if mul <= dot { &mut l.mul } else { &mut l.dot }.push(r);
        }
    }
    fn matrices(&self) -> Vec<Csr> {
        let mut m = vec![Csr::default(); NS];
        let none = (vec![], vec![]);
        for r in &self.mul {
            let p = r.ps.first().unwrap_or(&none);
            m[0].push(&p.0);
            m[1].push(&p.1);
            m[2].push(&r.c);
        }
        for r in &self.lin {
            m[S_LIN].push(r);
        }
        for r in &self.dot {
            m[S_DC].push(&r.c);
            for i in 0..8 {
                let p = r.ps.get(i).unwrap_or(&none);
                m[S_DA + i].push(&p.0);
                m[S_DB + i].push(&p.1);
            }
        }
        m
    }
}
