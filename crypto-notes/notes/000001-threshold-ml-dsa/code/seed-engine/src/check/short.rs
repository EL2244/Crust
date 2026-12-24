//! The small part of the check modulo p. Lane a of a group has the weight of the group times X^a.
use super::Big;
use super::Groups;
use super::Whole;
use crate::fp;
use crate::fp::DEGREE;
use crate::fp::P;
use crate::fp::Padded;
use crate::fp::Sum;
use crate::program::Line;
use crate::program::Plan;
use crate::program::Wire;
use crate::store::Data;
use crate::store::Store;
use mldsa::keccak::Stream;
use zeroize::Zeroize;

/// The lanes of a group, as the coefficients of an element.
#[inline(always)]
fn group(values: &[u32], at: usize) -> P {
    let mut out = P::ZERO;
    if DEGREE * (at + 1) <= values.len() {
        out.0.copy_from_slice(&values[DEGREE * at..DEGREE * (at + 1)]);
    } else {
        out.0[..values.len() - DEGREE * at].copy_from_slice(&values[DEGREE * at..]);
    }
    out
}

#[inline(always)]
fn lanes(store: &Store, w: Wire, at: usize) -> P {
    group(store.point(w).residues(), at)
}

/// The products lane by lane.
#[inline(always)]
fn each(x: &P, y: &P) -> P {
    let mut out = [0; DEGREE];
    for a in 0..DEGREE {
        out[a] = fp::mul(x.0[a], y.0[a]);
    }
    P(out)
}

impl Whole for P {
    #[inline(always)]
    fn plus(&self, b: &P) -> P {
        P::plus(self, b)
    }

    #[inline(always)]
    fn minus(&self, b: &P) -> P {
        P::minus(self, b)
    }

    fn times(&self, b: &P) -> P {
        P::times(self, b)
    }

    fn draw_many(s: &mut Stream, count: usize, out: &mut Vec<P>) {
        let mut values = vec![0u32; DEGREE * count];
        fp::residues(s, &mut values);
        out.extend_from_slice(&fp::elements(&values));
    }

    fn node(m: usize) -> P {
        P::embed(m as u32)
    }

    fn is_node(&self) -> bool {
        P::is_node(self)
    }

    fn basis(n: usize, at: &P) -> Vec<P> {
        P::basis(n, at)
    }

    fn dot(a: &[P], b: &[P]) -> P {
        P::dot(a, b)
    }

    fn of(data: &Data) -> &[P] {
        data.p()
    }

    fn wrap(v: Vec<P>) -> Data {
        Data::P(v)
    }

    fn mix(v: &mut [P], w: &[P], size: usize, count: usize) {
        let mut padded = [Padded::default(); 8];
        for m in 0..w.len() {
            padded[m] = w[m].padded();
        }
        for i in 0..count {
            let mut sum = Sum::default();
            for m in 0..w.len() {
                sum.add_product(&v[m * size + i], &padded[m]);
            }
            v[i] = sum.reduce();
        }
    }
}

impl Big for P {
    const PACK: usize = DEGREE;

    fn rows(_: &Plan, store: &Store, line: &Line, weights: &[P], products: bool) -> P {
        let mut rows = vec![P::ZERO; line.count.div_ceil(DEGREE)];
        for g in 0..rows.len() {
            let mut row = P::ZERO;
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
                let (left, right) = line.form.products[t];
                row = row.plus(&each(&lanes(store, left, g), &lanes(store, right, g)));
            }
            rows[g] = row;
        }
        let out = P::dot(&weights[..rows.len()], &rows);
        rows.zeroize();
        out
    }

    fn joined(_: &Plan, store: &Store, line: &Line, w: &[P], x: &mut Vec<P>, y: &mut Vec<P>) -> P {
        super::dots::shorts(store, line, w, x, y)
    }

    fn cross(_: &Plan, store: &Store, g: &Groups<P>) -> Vec<P> {
        let (mut out, mut sums, mut y) = (vec![P::ZERO; 64], vec![Sum::default(); 64], [P::ZERO; 8]);
        for i in 0..g.size {
            let here = (g.entries.len() - i).div_ceil(g.size);
            for m in 0..here {
                let e = g.entries[m * g.size + i];
                y[m] = lanes(store, e.right, e.group);
            }
            for m in 0..here {
                let e = g.entries[m * g.size + i];
                let (left, weight) = (lanes(store, e.left, e.group), g.weights[e.weight].padded());
                for n in 0..here {
                    sums[8 * m + n].add_product(&each(&left, &y[n]), &weight);
                }
            }
            if (i + 1) % fp::TERMS == 0 || i + 1 == g.size {
                for m in 0..64 {
                    out[m] = out[m].plus(&sums[m].reduce());
                    sums[m] = Sum::default();
                }
            }
        }
        y.zeroize();
        sums.zeroize();
        out
    }

    fn second(_: &Plan, _: &Store, _: &Groups<P>, _: &[P], _: &mut [P]) {}

    fn fold(_: &Plan, store: &Store, g: &Groups<P>, at: &[P], _: &[P], x: &mut Vec<P>, y: &mut Vec<P>) {
        let (mut w, mut left, mut right) = ([P::ZERO; 8], [P::ZERO; 8], [P::ZERO; 8]);
        for i in 0..g.size {
            let here = (g.entries.len() - i).div_ceil(g.size);
            for m in 0..here {
                let e = g.entries[m * g.size + i];
                (left[m], right[m]) = (lanes(store, e.left, e.group), lanes(store, e.right, e.group));
                w[m] = at[m].times(&g.weights[e.weight]);
            }
            for a in 0..DEGREE {
                let (mut p, mut q) = (Sum::default(), Sum::default());
                for m in 0..here {
                    p.add_shifted(left[m].0[a], a, &w[m]);
                    q.add_shifted(right[m].0[a], 0, &at[m]);
                }
                x.push(p.reduce());
                y.push(q.reduce());
            }
        }
        left.zeroize();
        right.zeroize();
    }
}
