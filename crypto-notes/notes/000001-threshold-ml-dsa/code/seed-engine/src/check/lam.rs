//! The ring over 2^n as a check ring of firm programs and accounts. Here all arithmetic runs modulo 2^32, and
//! only lower reads n, to shift the weights of rows that hold modulo a smaller power of 2.
use super::Big;
use super::Groups;
use super::Whole;
use super::ring::firm;
use crate::lam;
use crate::lam::Lam;
use crate::lam::Poly;
use crate::lam::eight;
use crate::lam::eight::Lanes;
use crate::lam::eight::Room;
use crate::program::Line;
use crate::program::Plan;
use crate::program::Ring;
use crate::store::Data;
use crate::store::Store;
use mldsa::keccak::Stream;
use zeroize::Zeroize;

/// The bits of a coefficient of a weight or coin.
const DRAWN: usize = 22;

fn narrow(v: &[Lam]) -> Vec<Poly<u32>> {
    let mut out = Vec::with_capacity(v.len());
    for i in 0..v.len() {
        out.push(lam::read(&v[i].0));
    }
    out
}

/// Appends the elements, and wipes the list.
fn widen(v: &mut Vec<Poly<u32>>, to: &mut Vec<Lam>) {
    for i in 0..v.len() {
        to.push(Lam::of(&v[i], 32));
    }
    v.zeroize();
}

impl Whole for Lam {
    fn plus(&self, b: &Lam) -> Lam {
        Lam::plus(self, b, 32)
    }

    fn minus(&self, b: &Lam) -> Lam {
        Lam::minus(self, b, 32)
    }

    fn times(&self, b: &Lam) -> Lam {
        Lam::times(self, b, 32)
    }

    fn draw_many(s: &mut Stream, count: usize, out: &mut Vec<Lam>) {
        for _ in 0..count {
            out.push(Lam::draw(s, DRAWN));
        }
    }

    fn node(m: usize) -> Lam {
        Lam::of(&firm::node_at(m), 32)
    }

    fn is_node(&self) -> bool {
        lam::low(&self.0).is_node()
    }

    fn basis(n: usize, at: &Lam) -> Vec<Lam> {
        let mut out = Vec::with_capacity(n);
        widen(&mut firm::basis_at(n, &lam::read(&at.0)), &mut out);
        out
    }

    #[inline(never)]
    fn dot(a: &[Lam], b: &[Lam]) -> Lam {
        let (mut x, mut y) = (narrow(a), narrow(&b[..a.len()]));
        let mut sum = if a.len() < 6 { vec![lam::dot(&x, &y)] } else { firm::pairs_of(&x, &y, 1) };
        let out = Lam::of(&sum[0], 32);
        x.zeroize();
        y.zeroize();
        sum.zeroize();
        out
    }

    fn of(data: &Data) -> &[Lam] {
        data.l()
    }

    fn wrap(v: Vec<Lam>) -> Data {
        Data::L(v)
    }

    #[inline(never)]
    fn mix(v: &mut [Lam], w: &[Lam], size: usize, count: usize) {
        let (mut weights, mut room) = (Vec::with_capacity(w.len()), Room::<u32>::new());
        let (mut sum, mut part) = (vec![[Lanes::default(); 512]; 1], vec![lam::zero(); 1]);
        for m in 0..w.len() {
            weights.push(eight::spread(&lam::read(&w[m].0)));
        }
        for run in 0..count.div_ceil(8) {
            let here = if count - 8 * run < 8 { count - 8 * run } else { 8 };
            sum[0].fill(Lanes::default());
            for m in 0..w.len() {
                for l in 0..here {
                    eight::put(&mut part[0], l, &lam::read(&v[m * size + 8 * run + l].0));
                }
                room.add(&mut sum[0], &weights[m], &part[0]);
            }
            part[0] = lam::reduce(&sum[0]);
            for l in 0..here {
                v[8 * run + l] = Lam::of(&eight::take(&part[0], l), 32);
            }
        }
        sum.zeroize();
        part.zeroize();
    }
}

impl Big for Lam {
    const PACK: usize = 256;

    fn rows(plan: &Plan, store: &Store, line: &Line, weights: &[Lam], products: bool) -> Lam {
        let weights = narrow(&weights[..line.count.div_ceil(256)]);
        Lam::of(&firm::rows_of(plan.terms.small(), store, line, &weights, products), 32)
    }

    fn lower(weights: &mut [Lam], small: Ring, whole: Ring) {
        let by = if let (Ring::Z(low), Ring::L(n)) = (small, whole) { n - low } else { 0 };
        for i in 0..256 * weights.len() {
            weights[i / 256].0[i % 256] = (weights[i / 256].0[i % 256] << by) as u32 as u64;
        }
    }

    fn starred(plan: &Plan, store: &Store, line: &Line, w: &[Lam], x: &mut Vec<Lam>, y: &mut Vec<Lam>) {
        if let Some(star) = line.form.star {
            let w = narrow(&w[..line.count.div_ceil(256)]);
            let (mut a, mut b) = firm::star_of(plan.terms.small(), store, star, w);
            widen(&mut a, x);
            widen(&mut b, y);
        }
    }

    fn pairs(x: &[Lam], y: &[Lam], blocks: usize, _: usize, sums: &mut [Lam]) {
        let (mut a, mut b) = (narrow(x), narrow(y));
        let mut all = firm::pairs_of(&a, &b, blocks);
        for i in 0..sums.len() {
            sums[i] = Lam::plus(&sums[i], &Lam::of(&all[i], 32), 32);
        }
        a.zeroize();
        b.zeroize();
        all.zeroize();
    }

    fn cross(plan: &Plan, store: &Store, g: &Groups<Lam>) -> Vec<Lam> {
        let mut out = Vec::with_capacity(64);
        widen(&mut firm::cross_of(plan.terms.small(), store, &g.entries, narrow(&g.weights)), &mut out);
        out
    }

    fn fold(
        plan: &Plan,
        store: &Store,
        g: &Groups<Lam>,
        at: &[Lam],
        _: &[Lam],
        x: &mut Vec<Lam>,
        y: &mut Vec<Lam>,
    ) {
        let e = plan.terms.small();
        let (mut a, mut b) = firm::spread_of(e, store, (&g.entries, narrow(&g.weights)), &narrow(at));
        widen(&mut a, x);
        widen(&mut b, y);
    }

    fn second(_: &Plan, _: &Store, _: &Groups<Lam>, _: &[Lam], _: &mut [Lam]) {}
}
