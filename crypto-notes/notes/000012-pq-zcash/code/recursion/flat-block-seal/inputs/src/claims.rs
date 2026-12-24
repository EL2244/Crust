//! The two matrix claims as tensor products of group vectors (Lemma 1).
use crate::trace::*;
use prover::{circuit::Circuit, field::*, verify::*};

/// The wires k_b of one group, for each bit string b on its live variables. On the other variables of the table the weight sits at 0.
pub type Group = Vec<Form>;

pub struct Claim {
    pub y: Form,
    pub slot: Group,
    /// Groups of each run of variables, low variables first.
    pub parts: [Vec<Group>; 4],
}

fn sizes(n: usize, g: usize) -> Vec<usize> {
    (0..g).map(|i| (n + i) / g).collect()
}
fn monomials(n: usize, g: usize) -> usize {
    sizes(n, g).iter().map(|s| (1 << s) - s - 1).sum()
}

/// Splits runs of variables into at most the given number of groups, with the fewest committed bits.
fn split(t: &mut Trace, runs: [(&[Form], bool); 4], groups: usize) -> [Vec<Group>; 4] {
    let width: Vec<usize> = runs.iter().map(|r| t.width(&r.0[0])).collect();
    let mut g: Vec<usize> = runs.iter().map(|r| r.0.len()).collect();
    while g.iter().sum::<usize>() > groups {
        let cost = |i: usize| width[i] * (monomials(runs[i].0.len(), g[i] - 1) - monomials(runs[i].0.len(), g[i]));
        let i = (0..4).filter(|i| g[*i] > 1).min_by_key(|i| cost(*i)).unwrap();
        g[i] -= 1;
    }
    std::array::from_fn(|i| {
        let mut vars = runs[i].0;
        sizes(vars.len(), g[i]).iter().map(|s| {
            let (now, rest) = vars.split_at(*s);
            vars = rest;
            let mut m: Vec<Form> = vec![vec![(t.one, F::ONE)]];
            for x in now {
                for b in 0..m.len() {
                    let p = if b == 0 { x.clone() } else { t.fresh(&m[b].clone(), x, vec![]) };
                    m.push(p);
                }
            }
            // eq(rho, b) is the sum of the monomials that contain b
            if runs[i].1 { (0..m.len()).map(|b| normal((0..m.len()).filter(|c| c & b == b).flat_map(|c| m[c].clone()).collect())).collect() } else { m }
        }).collect()
    })
}

/// Adds the rows for monomials to the trace, for depth j.
pub fn build(t: &mut Trace, j: usize) -> [Claim; 2] {
    let c = t.claims.clone();
    let mut sigma = vec![c.z.clone()];
    for i in 0..5 {
        let s = sigma[i].clone();
        sigma.push(t.fresh(&s, &s, s.clone()));
    }
    let groups = (1 << j) - 1;
    let one = vec![(t.one, F::ONE)];
    let block = split(t, [(&c.xw, true), (&sigma, false), (&c.rl[8..], true), (&c.rl[..8], true)], groups);
    let glue = split(t, [(&c.xg, true), (&c.id, true), (&c.rw[8..], true), (&c.rw[..8], true)], groups);
    [Claim { y: c.y[0].clone(), slot: vec![c.alpha[0].clone(), c.alpha[1].clone(), one], parts: block }, Claim { y: c.y[1].clone(), slot: c.coef.clone(), parts: glue }]
}

impl Claim {
    pub fn groups(&self) -> usize {
        1 + self.parts.iter().map(|p| p.len()).sum::<usize>()
    }
    pub fn wires(&self) -> impl Iterator<Item = &Form> {
        self.parts.iter().flatten().flatten().chain(&self.slot).chain([&self.y])
    }
}

/// The matrix that takes the products of the additive polynomials to the Lagrange vector of the 64-point subgroup.
fn to_lagrange() -> Vec<Vec<u64>> {
    let basis = |x: u64| (0..64).map(move |t| (0..6).filter(|i| t >> i & 1 == 1).fold(1, |p, i| kmul(p, omega(x >> i))));
    let mut a: Vec<Vec<u64>> = (0..64).map(|m| basis(m).chain((0..64).map(|i| (i == m) as u64)).collect()).collect();
    for c in 0..64 {
        let p = (c..64).find(|r| a[*r][c] != 0).unwrap();
        a.swap(c, p);
        let i = kinv(a[c][c]);
        let row: Vec<u64> = a[c].iter().map(|x| kmul(*x, i)).collect();
        for r in 0..64 {
            let f = a[r][c];
            for k in 0..128 { a[r][k] = if r == c { row[k] } else { a[r][k] ^ kmul(f, row[k]) }; }
        }
    }
    (0..64).map(|i| (0..64).map(|t| a[t][64 + i]).collect()).collect()
}

/// Do both claims hold against the table that has the block matrices at identifier 0 and those of the registered circuit at its own?
pub fn hold(t: &Trace, val: &[u64], claims: &[Claim; 2], registered: &Circuit) -> [bool; 2] {
    let list = |g: &Group| g.iter().map(|f| t.eval(val, f)).collect::<Vec<F>>();
    let tensor = |p: &[Group]| p.iter().fold(vec![F::ONE], |a, g| list(g).iter().flat_map(|k| a.iter().map(move |x| *x * *k)).collect());
    let [c, d] = claims;
    let x = tensor(&c.parts[1]);
    let lagrange = to_lagrange().iter().map(|r| r.iter().zip(&x).fold(F::ZERO, |s, (a, b)| s + b.mulk(*a))).collect::<Vec<_>>();
    let e = tensor(&c.parts[0]);
    let rows: Vec<F> = lagrange.iter().flat_map(|l| e.iter().map(move |y| *y * *l)).collect();
    let block = Mv::block(&tensor(&c.parts[3]), &tensor(&c.parts[2])).dot(&list(&c.slot), &rows);
    let id = tensor(&d.parts[1])[registered.id as usize];
    let glue = id * Mv::glue(registered, &tensor(&d.parts[3]), &tensor(&d.parts[2])).dot(&list(&d.slot), &tensor(&d.parts[0]));
    [block == t.eval(val, &c.y), glue == t.eval(val, &d.y)]
}
