//! The prover of the fold (section 5 of the format): a sumcheck over rows, blocks, words, matrix number and id of the master table.
use crate::block;
use crate::field::*;
use crate::matrix::NS;
use crate::node::{Claim, Dims, Oracle};
use crate::parts::Part;
use crate::prove::{fold1, sum_msg};
use crate::registry::*;
use crate::wide;

/// Answers from a registry. It keeps the work done for a value, for the fold that follows.
pub struct Folder<'a> {
    reg: &'a Registry,
    kept: Vec<(Vec<u64>, Right)>,
    keep: bool,
}
fn name(c: &Claim) -> Vec<u64> {
    match c {
        Claim::Point(d, p) => [&[0, d.nb as u64], words_of(p)].concat(),
        Claim::Bits { wide, rows, z, alpha, ell, s } => {
            [&[1, *wide as u64], words_of(&[rows, &[*z, *alpha][..], ell, s].concat())].concat()
        }
        Claim::Glue { id, coef, rows, cols } => [&[2, *id], words_of(&[&coef[..], rows, cols].concat())].concat(),
    }
}
impl<'a> Folder<'a> {
    pub fn new(reg: &'a Registry) -> Folder<'a> {
        Folder { reg, kept: vec![], keep: true }
    }
    /// For a verifier, which asks for values only.
    pub fn values(reg: &'a Registry) -> Folder<'a> {
        Folder { reg, kept: vec![], keep: false }
    }
    /// Does the work for all these claims at once, each once.
    pub fn prepare(&mut self, claims: &[Claim]) {
        let mut new: Vec<(Vec<u64>, &Claim)> = vec![];
        for c in claims {
            let n = name(c);
            if self.kept.iter().all(|k| k.0 != n) && new.iter().all(|k| k.0 != n) {
                new.push((n, c));
            }
        }
        let r = self.reg.rights(new.iter().map(|c| Weights::new(self.reg, c.1)).collect());
        self.kept.extend(new.into_iter().map(|c| c.0).zip(r));
    }
    fn find(&self, c: &Claim) -> usize {
        let n = name(c);
        self.kept.iter().position(|k| k.0 == n).unwrap()
    }
}
/// Pairs (weights, table) on the variables at hand. A pair of length 1 is zero at the other value of a variable.
type Pairs = Vec<(Vec<F>, Vec<F>)>;
/// n rounds. The pairs from number k on send a message of their own.
fn run(ps: &mut Pairs, k: usize, n: usize, round: &mut dyn FnMut([F; 2], [F; 2]) -> F) -> Vec<F> {
    let sum = |ps: &[(Vec<F>, Vec<F>)]| ps.iter().map(|p| sum_msg(&p.0, &p.1)).fold([F::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]]);
    let mut one = |_| {
        let x = round(sum(&ps[..k]), sum(&ps[k..]));
        ps.iter_mut().for_each(|p| *p = (fold1(&p.0, x), fold1(&p.1, x)));
        x
    };
    (0..n).map(&mut one).collect()
}
fn scaled(v: &[F], s: F) -> Vec<F> {
    v.iter().map(|x| *x * s).collect()
}
impl Oracle for Folder<'_> {
    fn value(&mut self, claim: &Claim) -> F {
        if !self.keep {
            return self.reg.value(claim);
        }
        self.prepare(std::slice::from_ref(claim));
        self.kept[self.find(claim)].1.value()
    }
    fn fold(&mut self, d: Dims, claims: &[Claim], mu: &[F], round: &mut dyn FnMut([F; 2]) -> F) -> F {
        self.fold_two(d, claims, mu, claims.len(), &mut |h, _| round(h))
    }
    fn fold_two(&mut self, d: Dims, claims: &[Claim], mu: &[F], first: usize, round: &mut dyn FnMut([F; 2], [F; 2]) -> F) -> F {
        self.prepare(claims);
        let (reg, one) = (self.reg, F::ONE);
        // equal claims are taken together
        let mut weight = vec![None; self.kept.len()];
        for (i, (c, m)) in claims.iter().zip(mu).enumerate() {
            let w = weight[self.find(c)].get_or_insert((i >= first, F::ZERO));
            assert!(w.0 == (i >= first));
            w.1 += *m;
        }
        let mut all: Vec<_> = self.kept.drain(..).zip(weight).filter_map(|(k, m)| Some((k.1, m?))).collect();
        all.sort_by_key(|x| x.1 .0);
        let k = all.iter().filter(|x| !x.1 .0).count();
        let (cl, mu): (Vec<Right>, Vec<F>) = all.into_iter().map(|x| (x.0, x.1 .1)).unzip();
        // rows
        let mut ps: Pairs = cl.iter().zip(&mu).map(|(c, m)| (scaled(&c.w.rows_low, *m), c.low.clone())).collect();
        let mut rows = run(&mut ps, k, 8, round);
        let e = eq_table(&rows, one);
        let high = |(c, p): (&Right, &(Vec<F>, Vec<F>))| {
            let mut o = vec![F::ZERO; c.w.rows_high.len()];
            c.v.iter().for_each(|s| s.high(&e, &mut o));
            (scaled(&c.w.rows_high, p.0[0]), o)
        };
        ps = cl.iter().zip(&ps).map(high).collect();
        rows.extend(run(&mut ps, k, d.ng - 8, round));
        let cl: Vec<Weights> = cl.into_iter().map(|c| c.w).collect();
        // blocks: the table at the point on the rows
        let within = |p: &(usize, &Part)| p.1.ids.iter().any(|i| i >> d.ib == 0);
        let all: Vec<(usize, Vec<F>)> = reg.parts.iter().enumerate().filter(within).map(|p| (p.0, vec![])).collect();
        let mut er = EqTables::new(rows.clone(), reg.reach_of(&all, Part::row_span));
        let first = eq_prefix(&rows, one, 1 << 14);
        let bits: Vec<Vec<F8>> =
            (0..6).map(|s| F8::pack(&if s < 3 { block::left_one(s, &first) } else { wide::left(s - 3, &first) })).collect();
        let mut lefts: Vec<Vec<Stretch>> = vec![];
        for c in &cl {
            let (mut w, words) = ([W8::zero(); 64], F8::pack(&c.words));
            for (s, a) in c.triples.iter().flat_map(|t| (0..3).map(move |k| (3 * t.0 + k, F8::all(&t.1[k])))) {
                let e: Vec<F8> = words[..26].iter().map(|x| x.mul(a)).collect();
                w.iter_mut().zip(bits[s].chunks(32)).for_each(|(w, u)| u.iter().zip(&e).for_each(|(u, e)| w.fma(*u, *e)));
            }
            lefts.push(if c.triples.is_empty() { vec![] } else { vec![Stretch::plain(w.iter().map(|w| w.sum()).collect())] });
        }
        let groups = lanes(&cl.iter().collect::<Vec<_>>());
        let mut sums: Vec<LaneSums> = groups.iter().map(|_| LaneSums::default()).collect();
        let of = |g: &[usize]| -> Vec<&Weights> { g.iter().map(|&i| &cl[i]).collect() };
        let words: Vec<Vec<F8>> = groups.iter().map(|g| if g.len() > 1 { words8(&of(g)) } else { vec![] }).collect();
        for (pi, p) in reg.parts.iter().enumerate() {
            let mut pairs = None;
            for ((g, s), words) in groups.iter().zip(&mut sums).zip(&words) {
                let Some(k) = cl[g[0]].parts.iter().position(|x| x.0 == pi) else { continue };
                let (er, es) = er.rows(p);
                if let [i] = g[..] {
                    let n = p.left(es, &Spread::all(&p.patterns(&cl[i].parts[k].1, &cl[i].words)));
                    add(&mut lefts[i], Stretch::blocks(p, n, &rows));
                } else {
                    let o = s.room(p, p.blocks.is_none().then_some(0), p.nblocks());
                    p.left8(pairs.get_or_insert_with(|| p.pair_weights(er)), &p.patterns8(&coefs8(&of(g), k), words), o);
                }
            }
        }
        for (g, s) in groups.iter().zip(sums) {
            for (p, _, n) in s.0 {
                g.iter().zip(split(&n, g.len())).for_each(|(&i, n)| add(&mut lefts[i], Stretch::blocks(p, n, &rows)));
            }
        }
        let halves = |c: &Weights| match &c.table {
            Some(t) => ([&t[..], &[F::ZERO; 192]].concat(), vec![one]),
            None => (eq_table(&c.blocks[..8], one), eq_table(&c.blocks[8..], one)),
        };
        let halves: Vec<_> = cl.iter().map(halves).collect();
        for ((p, h), l) in ps.iter_mut().zip(&halves).zip(&lefts) {
            let mut o = vec![F::ZERO; 256];
            l.iter().for_each(|s| s.low(&h.1, &mut o));
            *p = (scaled(&h.0, p.0[0]), o);
        }
        let mut blocks = run(&mut ps, k, 8, round);
        let e = eq_table(&blocks, one);
        for ((p, h), l) in ps.iter_mut().zip(&halves).zip(&lefts) {
            let mut o = vec![F::ZERO; h.1.len()];
            l.iter().for_each(|s| s.high(&e, &mut o));
            *p = (scaled(&h.1, p.0[0]), o);
        }
        blocks.extend(run(&mut ps, k, d.nb - 8, round));
        // words: the table at the points on rows and blocks, for each (s, id)
        let mut table: Vec<Vec<F8>> = vec![vec![]; NS << d.ib];
        for (t, u) in table.iter_mut().zip(&bits) {
            let mut w = [W8::zero(); 32];
            for (u, e) in u.chunks(32).zip(eq_prefix(&blocks, one, 64)) {
                w.iter_mut().zip(&u[..26]).for_each(|(w, u)| w.fma(*u, F8::all(&e)));
            }
            *t = w.iter().map(|w| w.red()).collect();
        }
        let mut eb = EqTables::new(blocks.clone(), reg.reach_of(&all, Part::block_span));
        for p in all.iter().map(|p| &reg.parts[p.0]) {
            let (sh, w) = (p.block_shift(), p.words(er.rows(p).1, eb.blocks(p).1));
            let copies = F8::all(&eq_points(&rows[..sh], &blocks[..sh]));
            for (s, w) in w.chunks(256).enumerate().filter(|w| w.1.iter().any(|x| !x.is_zero())) {
                let w: Vec<F8> = F8::pack(w).iter().map(|x| x.mul(copies)).collect();
                for t in p.ids.iter().filter_map(|i| Some(NS * i + s).filter(|&i| i < NS << d.ib)) {
                    table[t].resize(32, F8::zero());
                    table[t].iter_mut().zip(&w).for_each(|(a, b)| *a = a.add(*b));
                }
            }
        }
        for (p, c) in ps.iter_mut().zip(&cl) {
            let mut w = [W8::zero(); 32];
            for (t, e) in table[c.sel.0..].iter().zip(&c.sel.1) {
                w.iter_mut().zip(t).for_each(|(w, t)| w.fma(*t, F8::all(e)));
            }
            *p = (scaled(&c.words, p.0[0]), w.iter().flat_map(|w| w.red().un()).collect());
        }
        let words = F8::pack(&eq_table(&run(&mut ps, k, 8, round), one));
        // matrix number and id
        let mut v = [0; 2].map(|_| vec![F::ZERO; NS << d.ib]);
        for (i, (c, p)) in cl.iter().zip(&ps).enumerate() {
            v[(i >= k) as usize][c.sel.0..].iter_mut().zip(&c.sel.1).for_each(|(a, e)| *a += *e * p.0[0]);
        }
        let table: Vec<F> = table.iter().map(|t| dot8(t, &words)).collect();
        ps = v.map(|v| (v, table.clone())).to_vec();
        run(&mut ps, 1, 5 + d.ib, round);
        ps[0].1[0]
    }
}
