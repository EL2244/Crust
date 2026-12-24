//! Sample accounts, notes and cells for tests and benchmarks.
use crate::value::*;
use crate::*;
use base::Rng;

pub fn mask(r: &mut Rng) -> Mask {
    [r.dg(), r.dg(), r.dg()].concat().try_into().unwrap()
}

/// Inputs of the given values under the given policies, in one note tree whose other nodes are random.
pub fn inputs(p: &Params, r: &mut Rng, of: &[(Dg, u64)]) -> (Vec<Input>, Dg) {
    let su = p.suite;
    let mut v: Vec<Input> = of.iter().map(|(pol, value)| {
        let n = Note { v: *value, rho: r.dg(), rcm: r.dg(), pk: Z };
        Input::new(su, pol, &r.dg(), &r.dg(), &n, Meta::output(0), vec![])
    }).collect();
    let mut row: Vec<Dg> = v.iter().map(|i| i.leaf(su)).collect();
    for l in 0..p.levels() {
        if row.len() % 2 == 1 {
            row.push(r.dg());
        }
        for (i, x) in v.iter_mut().enumerate() {
            x.path.push(((i >> l & 1) as u8, row[(i >> l) ^ 1]));
        }
        row = row.chunks(2).map(|q| tree_node(&q[0], &q[1])).collect();
    }
    (v, row[0])
}

/// A transaction of one cell for each pair of policies. Each input is worth 1,000, the cells give up
/// out, the first output takes what is left over, and the gates hold out and 3 out.
pub fn cells(p: &Params, r: &mut Rng, pols: &[[Dg; 2]], out: u64) -> Vec<Witness> {
    let of: Vec<(Dg, u64)> = pols.iter().flatten().map(|q| (*q, 1000)).collect();
    let (inp, root) = inputs(p, r, &of);
    let (c, mut v) = (pols.len(), Vec::<Witness>::new());
    for i in 0..c {
        let mut w = Witness::default();
        w.fact = CellFact { first: (i == 0) as u64, last: (i == c - 1) as u64, root, ..Default::default() };
        w.input = [inp[2 * i].clone(), inp[2 * i + 1].clone()];
        let moved = |i: usize| if i == 0 || i == c { 0 } else { 100 };
        let total = 2000 + moved(i) - moved(i + 1) - if i == 0 { out } else { 0 };
        w.output = [total - 500, 500].map(|v| Output { v, rcm: p.suite.ex("cm", &r.dg()), pk: r.dg() });
        (w.e_mask, w.rk_mask, w.next_mask) = ([mask(r), mask(r)], mask(r), mask(r));
        match v.last() {
            None => (w.fact.out, w.e) = (out, [out, 3 * out]),
            Some(b) => (w.e, w.e_mask[0]) = ([b.sum_out(), 0], b.next_mask),
        }
        w.seal_fact(p.suite);
        v.push(w);
    }
    v
}
