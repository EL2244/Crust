//! Circuits, their descriptions and digests, and the table that the prover starts from (Section B).
//!
//! Block (i, d, e) has the number i + 4 d + 1024 e, with e = e_lo + 2^kappa e_hi + 2^tau e_in. Wired word (sigma', half) of a block
//! is word 2 sigma' + half, and an entry names it as 64 block + word.
//! Constraints come in aligned groups of eight. The first `nrep << kb` groups are 2^kb copies of `nrep` stored groups: copy c of stored
//! group q is group (q << kb) + c, and reads block b + c where a stored entry names a block b >= tb. The groups after these are stored as they are.
use crate::{f8::F8, shape::*, Dg, F};
use base::hash::h;
use std::ops::Range;
pub const W_MSG: usize = 0; pub const W_CV: usize = 8; pub const W_CTR: usize = 12; pub const W_LF: usize = 13; pub const W_CUR: usize = 16; pub const W_OUT: usize = 20;
/// One stored entry. `row` is 8 q + i' within its part.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Entry { pub row: u32, pub word: u32, pub coef: F }
/// The entries of the tables a, b, c, L, each sorted by (row, word), and the groups that are dot groups.
#[derive(Clone, Default, PartialEq, Debug)]
pub struct Part { pub groups: usize, pub dots: Range<usize>, pub ent: [Vec<Entry>; 4] }
#[derive(Clone, PartialEq, Debug)]
pub struct Circuit { pub number: u64, pub shape: Shape, pub kb: usize, pub tb: usize, pub rep: Part, pub top: Part, pub public: [u32; 8] }
/// Wired words (WORDS per block, for all blocks of the shape), the values of a and b by group, and the statement.
/// The prover writes the output words itself.
#[derive(Clone)]
pub struct Table { pub w: Vec<u64>, pub a: Vec<F8>, pub b: Vec<F8>, pub x: [u64; 8] }

impl Circuit {
    pub fn groups(&self) -> usize { (self.rep.groups << self.kb) + self.top.groups }
    pub fn is_dot(&self, g: usize) -> bool { let n = self.rep.groups << self.kb; if g < n { self.rep.dots.contains(&(g >> self.kb)) } else { self.top.dots.contains(&(g - n)) } }
    pub fn entries(&self) -> usize { self.rep.ent.iter().chain(&self.top.ent).map(|e| e.len()).sum() }
    /// Every entry with the copies written out: f(table, constraint, word, coefficient).
    pub fn expand(&self, mut f: impl FnMut(usize, usize, usize, F)) { for t in 0..4 {
        for e in &self.rep.ent[t] { let (r, v) = (e.row as usize, e.word as usize); for c in 0..1 << self.kb { f(t, ((r >> 3 << self.kb) + c) << 3 | r & 7, if v >> 6 >= self.tb { v + 64 * c } else { v }, e.coef); } }
        for e in &self.top.ent[t] { f(t, (self.rep.groups << self.kb << 3) + e.row as usize, e.word as usize, e.coef); } } }
    /// Is this a circuit in the sense of Section B?
    pub fn well_formed(&self) -> bool { let (s, k) = (&self.shape, 1usize << self.kb.min(7));
        let word = |v: u32| (v as usize & 63) < WORDS && (v as usize >> 6) < s.blocks();
        let part = |p: &Part, rep: bool| p.dots.start <= p.dots.end && p.dots.end <= p.groups && p.ent.iter().enumerate().all(|(t, es)|
            es.windows(2).all(|w| (w[0].row, w[0].word) < (w[1].row, w[1].word)) && es.iter().all(|e| { let (r, b) = (e.row as usize, e.word as usize >> 6);
                r >> 3 < p.groups && word(e.word) && (!rep || b < self.tb || b % k == 0) && !(t == 2 && r & 7 > 0 && p.dots.contains(&(r >> 3))) }));
        self.kb <= 6 && self.tb % k == 0 && self.tb <= s.blocks() && self.rep.groups <= 1 << s.nw && self.top.groups <= 1 << s.nw && self.groups() << 3 <= 1 << s.nw
            && part(&self.rep, true) && part(&self.top, false) && self.public.iter().all(|&v| word(v)) }
    /// The words of this circuit in a description: a header of 24 words, then four words for each entry.
    fn encode(&self, o: &mut Vec<u64>) {
        o.extend([self.number, self.shape.id, self.kb as u64, self.tb as u64]); o.extend(self.public.chunks(2).map(|p| p[0] as u64 | (p[1] as u64) << 32));
        for p in [&self.rep, &self.top] { o.extend([p.groups, p.dots.start, p.dots.end, 0].map(|x| x as u64)); o.extend(p.ent.iter().map(|e| e.len() as u64)); }
        for e in self.rep.ent.iter().chain(&self.top.ent).flatten() { o.push((e.row as u64) << 32 | e.word as u64); o.extend(e.coef.0); } }
}
/// A description is the number of circuits, then the circuits.
pub fn describe(cs: &[&Circuit]) -> Vec<u64> { let mut o = vec![cs.len() as u64]; for c in cs { c.encode(&mut o); } o }
/// The circuits of a description, if it parses and each is well formed. Zeros up to the end of the last 64-byte piece are padding.
pub fn parse(d: &[u64]) -> Option<Vec<Circuit>> { let (mut i, mut o) = (1, vec![]);
    for _ in 0..*d.first()? { let hd = d.get(i..i + 24)?; i += 24; if hd[2..4].iter().chain(&hd[8..]).any(|&x| x >= 1 << 32) || hd[11] | hd[19] != 0 { return None; }
        let mut part = |p: &[u64]| -> Option<Part> { let mut r = Part { groups: p[0] as usize, dots: p[1] as usize..p[2] as usize, ent: Default::default() };
            for t in 0..4 { let n = 4 * p[4 + t] as usize; r.ent[t] = d.get(i..i + n)?.chunks(4).map(|e| Entry { row: (e[0] >> 32) as u32, word: e[0] as u32, coef: F([e[1], e[2], e[3]]) }).collect(); i += n; } Some(r) };
        let (rep, top) = (part(&hd[8..16])?, part(&hd[16..24])?);
        let c = Circuit { number: hd[0], shape: listed(hd[1])?, kb: hd[2] as usize, tb: hd[3] as usize, rep, top, public: std::array::from_fn(|j| (hd[4 + j / 2] >> (32 * (j & 1))) as u32) };
        if !c.well_formed() { return None; } o.push(c); }
    (d.len().div_ceil(8) == i.div_ceil(8) && d[i..].iter().all(|&x| x == 0)).then_some(o) }
/// The description chain: the digest and the number of calls.
pub fn digest(d: &[u64]) -> (Dg, usize) { let n = d.len().div_ceil(8); let mut s = [0; 4];
    for (j, p) in d.chunks(8).enumerate() { let mut m = [0; 8]; m[..p.len()].copy_from_slice(p); s = h(63 << 58 | (n - j) as u64, &s, &m); }
    (h(63 << 58, &s, &[n as u64, 0, 0, 0, 0, 0, 0, 0]), n + 1) }
/// A parsed description with its digest, computed once.
pub struct Description { pub circuits: Vec<Circuit>, pub digest: Dg, pub calls: usize }
impl Description {
    pub fn new(d: &[u64]) -> Option<Description> { let (digest, calls) = digest(d); Some(Description { circuits: parse(d)?, digest, calls }) }
    /// The one circuit with this number.
    pub fn find(&self, number: u64) -> Option<&Circuit> { let mut it = self.circuits.iter().filter(|c| c.number == number); let c = it.next()?; it.next().is_none().then_some(c) }
}
/// Conditions (rows), (linear) and (public), and that the table's a and b are the circuit's: a slow check for tests.
pub fn satisfied(c: &Circuit, t: &Table) -> bool { let n = 8 * c.groups(); let mut v = vec![[F::ZERO; 4]; n];
    c.expand(|k, r, w, co| v[r][k] += co.mulk(t.w[(w >> 6) * WORDS + (w & 63)]));
    t.a.len() == c.groups() && t.b.len() == c.groups() && (0..n).all(|r| v[r][0] == t.a[r >> 3].get(r & 7) && v[r][1] == t.b[r >> 3].get(r & 7) && v[r][3].is_zero())
        && v.chunks(8).enumerate().all(|(g, r)| if c.is_dot(g) { r.iter().fold(r[0][2], |s, x| s + x[0] * x[1]).is_zero() } else { r.iter().all(|x| x[0] * x[1] == x[2]) })
        && t.x[0] == 1 && (0..8).all(|j| t.w[(c.public[j] as usize >> 6) * WORDS + (c.public[j] as usize & 63)] == t.x[j]) }
