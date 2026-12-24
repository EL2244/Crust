//! The small part of the check in F. Lane a of a group has the weight of the group times X^a.
use super::Big;
use super::Groups;
use super::Whole;
use crate::fq::DEGREE;
use crate::fq::F;
use crate::fq::Sum;
use crate::fq::Wrapped;
use crate::hash;
use crate::program::Line;
use crate::program::Plan;
use crate::program::Wire;
use crate::store::Data;
use crate::store::Store;
use mldsa::keccak::Stream;
use mldsa::ring;
use zeroize::Zeroize;

/// The lanes of a group, as the coefficients of an element.
#[inline(always)]
fn group(values: &[u32], at: usize) -> F {
    let mut out = F::ZERO;
    if DEGREE * (at + 1) <= values.len() {
        out.0.copy_from_slice(&values[DEGREE * at..DEGREE * (at + 1)]);
    } else {
        out.0[..values.len() - DEGREE * at].copy_from_slice(&values[DEGREE * at..]);
    }
    out
}

#[inline(always)]
fn lanes(store: &Store, w: Wire, at: usize) -> F {
    group(store.point(w).residues(), at)
}

/// Groups whose products a sum of 64 bits holds.
const ROOM: usize = if cfg!(test) { 2 } else { 1 << 13 };

#[inline(never)]
fn add_row(sums: &mut [Sum], rows: &[F; 8], w: &Wrapped) {
    for n in 0..sums.len() {
        sums[n].add_product(&rows[n], w);
    }
}

impl Whole for F {
    #[inline(always)]
    fn plus(&self, b: &F) -> F {
        F::plus(self, b)
    }

    #[inline(always)]
    fn minus(&self, b: &F) -> F {
        F::minus(self, b)
    }

    fn times(&self, b: &F) -> F {
        F::times(self, b)
    }

    fn draw_many(s: &mut Stream, count: usize, out: &mut Vec<F>) {
        let mut values = vec![0u32; DEGREE * count];
        hash::residues(s, &mut values);
        for i in 0..count {
            out.push(group(&values, i));
        }
    }

    fn node(m: usize) -> F {
        F::embed(m as u32)
    }

    fn is_node(&self) -> bool {
        F::is_node(self)
    }

    fn basis(n: usize, at: &F) -> Vec<F> {
        F::basis(n, at)
    }

    fn dot(a: &[F], b: &[F]) -> F {
        F::dot(a, b)
    }

    fn of(data: &Data) -> &[F] {
        data.f()
    }

    fn wrap(v: Vec<F>) -> Data {
        Data::F(v)
    }

    fn mix(v: &mut [F], w: &[F], size: usize, count: usize) {
        let mut weights = [Wrapped::default(); 8];
        for m in 0..w.len() {
            weights[m] = w[m].wrapped();
        }
        for i in 0..count {
            let mut sum = Sum::default();
            for m in 0..w.len() {
                sum.add_product(&v[m * size + i], &weights[m]);
            }
            v[i] = sum.reduce();
        }
    }
}

impl Big for F {
    const PACK: usize = DEGREE;

    fn rows(_: &Plan, store: &Store, line: &Line, weights: &[F], products: bool) -> F {
        let mut rows = vec![F::ZERO; line.count.div_ceil(DEGREE)];
        for g in 0..rows.len() {
            let mut row = F::ZERO;
            if let Some(a) = line.form.linear {
                row = lanes(store, a, g);
            }
            if let Some(a) = line.wire {
                row = row.minus(&lanes(store, a, g));
            }
            if let Some(a) = line.public {
                row = row.minus(&group(store.public(a).residues(), g));
            }
            for t in 0..if products { line.form.products.len() } else { 0 } {
                let (x, y) =
                    (lanes(store, line.form.products[t].0, g), lanes(store, line.form.products[t].1, g));
                for a in 0..DEGREE {
                    row.0[a] = ring::add(row.0[a], ring::mul(x.0[a], y.0[a]));
                }
            }
            rows[g] = row;
        }
        let out = F::dot(&weights[..rows.len()], &rows);
        rows.zeroize();
        out
    }

    fn cross(_: &Plan, store: &Store, g: &Groups<F>) -> Vec<F> {
        let (mut out, mut sums) = (vec![F::ZERO; 64], [Sum::default(); 64]);
        let (mut x, mut y, mut p) = ([0u32; 8 * DEGREE], [0u32; 8 * DEGREE], [0u32; 8 * DEGREE]);
        let mut rows = [F::ZERO; 8];
        for i in 0..g.size {
            let here = (g.entries.len() - i).div_ceil(g.size);
            for m in 0..here {
                let e = g.entries[m * g.size + i];
                y[DEGREE * m..DEGREE * (m + 1)].copy_from_slice(&lanes(store, e.right, e.group).0);
            }
            for m in 0..here {
                let e = g.entries[m * g.size + i];
                let (left, w) = (lanes(store, e.left, e.group), g.weights[e.weight].wrapped());
                for n in 0..8 {
                    x[DEGREE * n..DEGREE * (n + 1)].copy_from_slice(&left.0);
                }
                for a in 0..8 * DEGREE {
                    p[a] = ring::mul(x[a], y[a]);
                }
                for n in 0..8 {
                    rows[n] = group(&p, n);
                }
                add_row(&mut sums[8 * m..8 * m + here], &rows, &w);
            }
            if (i + 1) % ROOM == 0 || i + 1 == g.size {
                for m in 0..64 {
                    out[m] = out[m].plus(&sums[m].reduce());
                    sums[m] = Sum::default();
                }
            }
        }
        x.zeroize();
        y.zeroize();
        p.zeroize();
        rows.zeroize();
        out
    }

    fn second(_: &Plan, _: &Store, _: &Groups<F>, _: &[F], _: &mut [F]) {}

    fn fold(_: &Plan, store: &Store, g: &Groups<F>, at: &[F], _: &[F], x: &mut Vec<F>, y: &mut Vec<F>) {
        let (mut plain, mut w) = ([Wrapped::default(); 8], [Wrapped::default(); 8]);
        let (mut left, mut right) = ([[0u32; 8]; DEGREE], [[0u32; 8]; DEGREE]);
        for m in 0..8 {
            plain[m] = at[m].wrapped();
        }
        for i in 0..g.size {
            (left, right) = ([[0; 8]; DEGREE], [[0; 8]; DEGREE]);
            for m in 0..(g.entries.len() - i).div_ceil(g.size) {
                let e = g.entries[m * g.size + i];
                let (u, v) = (lanes(store, e.left, e.group), lanes(store, e.right, e.group));
                w[m] = at[m].times(&g.weights[e.weight]).wrapped();
                for a in 0..DEGREE {
                    (left[a][m], right[a][m]) = (u.0[a], v.0[a]);
                }
            }
            for a in 0..DEGREE {
                let (mut p, mut q) = (Sum::default(), Sum::default());
                p.add_column(&left[a], a, &w);
                q.add_column(&right[a], 0, &plain);
                x.push(p.reduce());
                y.push(q.reduce());
            }
        }
        left.zeroize();
        right.zeroize();
    }
}
