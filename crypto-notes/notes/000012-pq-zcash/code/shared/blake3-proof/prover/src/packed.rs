//! Glue matrices in four bytes per entry, for evaluating many circuits at one point.
use crate::{block::J_IO, circuit::*, field::*, verify::*};
use std::collections::HashMap;

/// An entry is an index into a table of column weights, below two bits that name its coefficient: 1, y, y^2, or the next one in other.
#[derive(Default, Clone)] struct Rows { end: Vec<u32>, ent: Vec<u32>, other: Vec<F> }
/// For each slot: the repeated rows' local and global entries, and the other rows' entries with the low bits of their blocks.
#[derive(Clone)] pub struct Packed { cw: usize, kb: usize, tb: usize, cap: usize, local: Vec<Rows>, global: Vec<Rows>, top: Vec<Rows>, low: Vec<Vec<u8>> }

impl Rows {
    fn put(&mut self, at: usize, c: F) {
        let k = match c.0 { [1, 0, 0] => 0, [0, 1, 0] => 1, [0, 0, 1] => 2, _ => { self.other.push(c); 3 } };
        assert!(at < 1 << 30);
        self.ent.push(k << 30 | at as u32);
    }
    fn close(&mut self) { self.end.push(self.ent.len() as u32); }
    /// The rows' sums, where weight(i, at) is the weight of entry i.
    #[inline(always)] fn sums(&self, weight: impl Fn(usize, usize) -> F) -> Vec<F> {
        let (mut i, mut o) = (0, self.other.iter());
        self.end.iter().map(|&end| {
            let mut s = [F::ZERO; 3];
            while i < end as usize {
                let (k, w) = ((self.ent[i] >> 30) as usize, weight(i, (self.ent[i] & !(3 << 30)) as usize));
                if k < 3 { s[k] += w } else { let c = o.next().unwrap(); s[0] += if c.0[1] | c.0[2] == 0 { w.mulk(c.0[0]) } else { *c * w } }
                i += 1;
            }
            s[0] + cmul(&F::Y, &s[1]) + cmul(&F::Y2, &s[2])
        }).collect()
    }
}

impl Packed {
    pub fn new(c: &Circuit) -> Packed {
        let cw = c.sh.words() - J_IO;
        let loc = |v: u32| cix(cw, v >> 8 >> c.kb << 8 | v & 255);
        let mut p = Packed { cw, kb: c.kb, tb: c.tb, cap: c.sh.cap(), local: vec![], global: vec![], top: vec![], low: vec![] };
        for (rep, top) in c.rep.iter().zip(&c.top) {
            let (mut l, mut g, mut t, mut low) = (Rows::default(), Rows::default(), Rows::default(), vec![]);
            for n in 0..rep.ptr.len() {
                for e in rep.row(n) { if e.0 as usize >> 8 < c.tb { g.put(cix(cw, e.0), e.1) } else { l.put(loc(e.0), e.1) } }
                l.close(); g.close();
            }
            for n in 0..top.ptr.len() {
                for e in top.row(n) { t.put(loc(e.0), e.1); if c.kb > 0 { low.push((e.0 >> 8 & ((1 << c.kb) - 1)) as u8); } }
                t.close();
            }
            p.local.push(l); p.global.push(g); p.top.push(t); p.low.push(low);
        }
        p
    }
}

/// Column weights eq(word) eq(block) for all the circuits, one table for each row width and number of copies.
pub struct Columns { t: HashMap<(usize, usize), (Vec<F>, Vec<F>)> }
impl Columns {
    pub fn new<'a>(ps: impl Iterator<Item = &'a Packed>, ej: &[F], eb: &[F]) -> Columns {
        let mut need: HashMap<(usize, usize), usize> = HashMap::new();
        for p in ps { for (kb, n) in [(p.kb, p.cap >> p.kb), (0, p.tb)] { let e = need.entry((p.cw, kb)).or_default(); *e = n.max(*e); } }
        Columns { t: need.into_iter().map(|((cw, kb), n)| { let (eh, el) = marg(eb, kb);
            ((cw, kb), (eh[..n].iter().flat_map(|b| ej[J_IO..J_IO + cw].iter().map(move |j| *j * *b)).collect(), el)) }).collect() }
    }
    /// The same value as Mv::glue.
    pub fn glue(&self, p: &Packed) -> Mv {
        let ((ct, el), cg) = (&self.t[&(p.cw, p.kb)], &self.t[&(p.cw, 0)].0);
        let rep = p.local.iter().zip(&p.global).map(|(l, g)| l.sums(|_, a| ct[a]).into_iter().zip(g.sums(|_, a| cg[a])).collect()).collect();
        let top = p.top.iter().zip(&p.low).map(|(t, low)| if p.kb == 0 { t.sums(|_, a| ct[a]) } else { t.sums(|i, a| ct[a] * el[low[i] as usize]) }).collect();
        Mv { el: el.clone(), rep, top, lo: vec![] }
    }
}
