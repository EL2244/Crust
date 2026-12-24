//! The base circuit as a block relation: its products and groups, its witness, and the seeds of the table rounds.
use prover::block::*;
use prover::circuit::*;
use prover::field::*;
use rayon::prelude::*;
use stamp::{recursion::*, *};

/// a linear form in the witness words: (block << 8 | word, coefficient)
pub type Form<'a> = &'a [(u32, F)];
pub const BLOCKS: usize = 1283;
pub const WORDS: usize = 202;
/// rows of 64 bit constraints in a block
pub const ROWS: usize = 187;
/// the word that holds the constant 1
pub const ONE: u32 = J_M as u32;

/// Table rounds: variables fixed per round on rows and on blocks. A seed for k variables has 132 + k bits, of which a
/// nonce makes 22 zero.
fn table_rounds() -> Star {
    Star { kr: vec![6, 6, 5], kb: vec![5, 5, 5], g: 22, lam: 132, ..Default::default() }
}

/// One product: its left factor is row 'row' of matrix 'slot' (slot NS: the last check of the table rounds).
#[derive(Clone, Copy)]
pub struct Product {
    pub slot: usize,
    pub row: usize,
    pub group: usize,
}

pub struct BaseLayer {
    pub ci: Circuit,
    pub sx: Star,
    pub n: Count,
    pub products: Vec<Product>,
    pub groups: usize,
}

/// The witness words (with their stride) and the seed bytes.
#[derive(Clone)]
pub struct Witness {
    pub words: Vec<u64>,
    pub seeds: Vec<u8>,
}

/// Test hooks: flip a committed bit after the trace; keep a false claim consistent (bit 0) and take the tables from a
/// second registry (bit 1); build a witness that fails the circuit.
#[derive(Default, Clone)]
pub struct Hook {
    pub flip: Option<(usize, u32)>,
    pub consistent: usize,
    pub force: bool,
}

/// What the statement fixes: the public values (key, root, seeds) and the registry's values T_b at the seeds' point.
pub struct Public {
    pub values: Vec<F>,
    pub table: Vec<(usize, Vec<F>)>,
}

/// the rows below n whose left and right factors are zero in every block
pub fn slots(n: usize) -> Vec<usize> {
    (180..n).filter(|j| *j != 184 && *j != 186).collect()
}

impl BaseLayer {
    /// an empty child of the wrap node, whose verifier part the circuit runs
    fn dummy(t: &Tower) -> Agg {
        let id = t.r.node[t.ids.td].as_ref().unwrap().0.ch[0];
        Agg { acc: vec![0; 3 * t.r.node[id].as_ref().unwrap().1.len()], id, ..Default::default() }
    }

    pub fn new(t: &Tower) -> BaseLayer {
        let shape = Shape::parse(&format!("13,{WORDS},1,0,0,0,{BLOCKS},8,0,0,0"));
        let (mut c, mut sx) = (Cx::new(Mode::Setup, &shape), table_rounds());
        build_as(&mut c, &t.r, false, t.ids.td, &[&Self::dummy(t)], &Hints::default(), Some(&mut sx));
        base::failed();
        let n = c.n.clone();
        let ci = c.finish().1.unwrap();
        let (muls, dots, lins) = (ci.top[0].ptr.len(), ci.top[S_DC].ptr.len(), ci.top[3].ptr.len());
        let mut products: Vec<_> = (0..muls).map(|r| Product { slot: 0, row: r, group: r }).collect();
        for row in 0..dots {
            for slot in S_DA..S_DA + 8 {
                if !ci.top[slot].row(row).is_empty() {
                    products.push(Product { slot, row, group: muls + row });
                }
            }
        }
        let groups = muls + dots + lins + sx.pubs.len() + 1;
        if !base::on("star.final") {
            (sx.ew, sx.y) = Default::default();
        }
        for i in 0..sx.pubs.len() {
            if !base::on(["star.key", "star.root", "star.root", "star.seed"][i.min(3)]) {
                sx.pubs[i] = Fv::default();
            }
        }
        products.extend((0..sx.ew.len()).map(|row| Product { slot: NS, row, group: groups - 1 }));
        for j in slots(256) {
            for i in 0..64 {
                for k in 0..2 + (j >= ROWS) as usize {
                    assert_eq!(mats().ptr[k][ix(j, i)], mats().ptr[k][ix(j, i) + 1]);
                }
            }
        }
        assert!(ci.kb == 0 && ci.sh.lanes == 1 && ci.sh.cap() == BLOCKS && ci.sh.words() == WORDS);
        // the groups cover every constraint of the circuit, and the matrices read no word that is left out
        let read = |s: usize| s < 4 || s == S_DC || s >= S_DA;
        assert!(ci.reg.is_none() && ci.rep.iter().all(|m| m.ptr.is_empty()) && (0..NS).all(|s| read(s) || ci.top[s].ptr.is_empty()));
        assert!(mats().col.iter().flatten().all(|q| (*q as usize & 255) < WORDS));
        BaseLayer { ci, sx, n, products, groups }
    }

    pub fn stride(&self) -> usize {
        self.ci.sh.stride()
    }

    fn runs(&self) -> Vec<usize> {
        [&self.sx.kr[..], &self.sx.kb].concat()
    }

    pub fn seed_bytes(&self) -> usize {
        self.runs().iter().map(|k| self.sx.lam as usize + k - self.sx.g as usize).sum::<usize>().div_ceil(8)
    }

    /// the two factors of a product of the circuit's own matrices
    pub fn factors(&self, p: &Product) -> (Form<'_>, Form<'_>) {
        let right = if p.slot == 0 { 1 } else { p.slot + 8 };
        (self.ci.top[p.slot].row(p.row), self.ci.top[right].row(p.row))
    }

    /// right-hand sides of the groups, without the public values
    pub fn rhs(&self) -> impl Iterator<Item = Form<'_>> {
        let rows = move |s: usize| (0..self.ci.top[s].ptr.len()).map(move |r| self.ci.top[s].row(r));
        [2, S_DC, 3].into_iter().flat_map(rows).chain(self.sx.pubs.iter().chain([&self.sx.y]).map(|x| x.lc()))
    }

    /// The map gen of Section K: one pass over the registry and no hash call. None if the seeds are badly encoded.
    pub fn public(&self, t: &Tower, root: &[u64; 4], seeds: &[u8]) -> Option<Public> {
        if seeds.len() != self.seed_bytes() {
            return None;
        }
        let mut values: Vec<F> = [&t.r.key[..], root, &[0]].concat().chunks(3).map(|c| F([c[0], c[1], c[2]])).collect();
        let (mut at, mut point) = (0, vec![]);
        for k in self.runs() {
            let mut p = F::ZERO;
            for i in self.sx.g as usize..self.sx.lam as usize + k {
                p.0[i / 64] |= ((seeds[at / 8] >> (at % 8) & 1) as u64) << (i % 64);
                at += 1;
            }
            values.push(p);
            point.extend(seed_point(p, k));
        }
        if at % 8 > 0 && seeds[at / 8] >> (at % 8) > 0 {
            return None;
        }
        for (p, x) in values.iter_mut().zip(&self.sx.pubs) {
            if x.lc().is_empty() {
                *p = F::ZERO; // a check deleted by a test
            }
        }
        let d = t.r.node[t.ids.td].as_ref().unwrap().1;
        Some(Public { values, table: table(&t.r, d.ib, &point[..d.ng], &point[d.ng..]) })
    }

    pub fn witness(&self, t: &Tower, a: &Agg, hook: &Hook) -> Option<Witness> {
        self.witness_mixed(t, t, a, hook)
    }

    /// tests: accumulation with registry t, tables with t2
    pub fn witness_mixed(&self, t: &Tower, t2: &Tower, a: &Agg, hook: &Hook) -> Option<Witness> {
        let (mut c, mut s) = (Cx::new(Mode::Witness, &self.ci.sh), table_rounds());
        s.cheat = hook.consistent;
        s.alt = &t2.r as *const Registry as usize;
        let node = &t.r.node[t.ids.td].as_ref()?.0;
        if !node.ch.contains(&a.id) || a.acc.len() != Self::dummy(t).acc.len() {
            return None;
        }
        build_as(&mut c, &t.r, true, t.ids.td, &[a], &Hints { height: node.lv.1, ..Default::default() }, Some(&mut s));
        if !c.ok && !hook.force {
            return None;
        }
        let (mut seeds, mut at) = (vec![0u8; self.seed_bytes()], 0);
        for (k, p) in self.runs().iter().zip(&s.pubs[3..]) {
            for i in s.g as usize..s.lam as usize + k {
                seeds[at / 8] |= ((p.v.0[i / 64] >> (i % 64) & 1) as u8) << (at % 8);
                at += 1;
            }
        }
        let mut words = c.finish().0.w;
        words.truncate(self.stride() * (BLOCKS + 8));
        words.par_chunks_mut(self.stride()).for_each(|b| trace(b, &mut [0; RW], &mut [0; RW]));
        if let Some((i, b)) = hook.flip {
            words[i] ^= 1 << b;
        }
        Some(Witness { words, seeds })
    }

    /// After a flip in word i of a valid witness, is it still valid? (The block passes the reference check, and no form
    /// reads the word.)
    pub fn free(&self, w: &[u64], i: usize) -> bool {
        let st = self.stride();
        let col = (i / st * 256 + i % st) as u32;
        let mut z = w[i / st * st..][..st].to_vec();
        z.resize(256, 0);
        let mut forms = self.ci.top.iter().flat_map(|m| &m.ent[..]).chain(self.rhs().flatten());
        check(&z) && (col == ONE || !forms.any(|e| e.0 == col))
    }

    /// The circuit's forms as words, for a digest: every product with its group, then every right-hand side.
    pub fn encode(&self) -> Vec<u64> {
        let mut o = vec![BLOCKS as u64, WORDS as u64, self.products.len() as u64, self.groups as u64];
        let mut put = |f: Form| {
            o.push(f.len() as u64);
            o.extend(f.iter().flat_map(|e| [e.0 as u64, e.1 .0[0], e.1 .0[1], e.1 .0[2]]));
        };
        for p in &self.products {
            put(&[(p.group as u32, F::k(p.slot as u64))]);
            if p.slot == NS {
                put(self.sx.ew[p.row].lc());
            } else {
                put(self.factors(p).0);
                put(self.factors(p).1);
            }
        }
        for e in &self.sx.es {
            put(&[(e.0 as u32, F::ONE)]);
            put(e.1.lc());
        }
        self.rhs().for_each(put);
        o
    }
}
