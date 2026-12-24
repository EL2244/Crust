//! The small part of the check over P. Lane a of a group has the weight of the group times X^a.
use super::Big;
use super::Groups;
use super::Whole;
use crate::prime;
use crate::prime::P;
use crate::prime::Six;
use crate::program::Line;
use crate::program::Plan;
use crate::program::Public;
use crate::program::Wire;
use crate::store::Data;
use crate::store::Store;
use mldsa::keccak::Stream;
use zeroize::Zeroize;

/// The lanes of a group, as the coefficients of an element.
fn group(values: &[u64], at: usize) -> Six {
    let mut out = Six::default();
    let len = if values.len() - 6 * at < 6 { values.len() - 6 * at } else { 6 };
    out.0[..len].copy_from_slice(&values[6 * at..6 * at + len]);
    out
}

fn lanes(store: &Store, w: Wire, at: usize) -> Six {
    group(store.point(w).wide(), at)
}

/// The products lane by lane.
fn products(x: &Six, y: &Six) -> Six {
    let mut out = [0; 6];
    for a in 0..6 {
        out[a] = prime::mul(x.0[a], y.0[a]);
    }
    Six(out)
}

/// X^a.
fn unit(a: usize) -> Six {
    let mut out = Six::default();
    out.0[a] = 1;
    out
}

/// The weight of node i among n nodes at an element.
fn weight(n: usize, i: usize, at: &Six) -> Six {
    let (mut above, mut below) = (unit(0), 1);
    for m in 0..n {
        if m != i {
            above = above.times(&at.minus(&Six::node(m)));
            below = prime::mul(below, prime::sub(i as u64, m as u64));
        }
    }
    above.scale(prime::inverse(below))
}

/// The lanes of a group of a wire, or zero.
fn lanes_of(store: &Store, w: Option<Wire>, at: usize) -> Six {
    if let Some(w) = w { lanes(store, w, at) } else { Six::default() }
}

/// The same for a public vector.
fn shown(store: &Store, p: Option<Public>, at: usize) -> Six {
    if let Some(p) = p { group(store.public(p).wide(), at) } else { Six::default() }
}

/// The rows of group g of a line, with the first count products.
fn row(store: &Store, line: &Line, g: usize, count: usize) -> Six {
    let mut out = lanes_of(store, line.form.linear, g).minus(&lanes_of(store, line.wire, g));
    out = out.minus(&shown(store, line.public, g));
    for t in 0..count {
        let (x, y) = line.form.products[t];
        out = out.plus(&products(&lanes(store, x, g), &lanes(store, y, g)));
    }
    out
}

/// The weighted sum of the rows of these groups.
fn weighed(store: &Store, line: &Line, weights: &[Six], groups: usize, count: usize) -> Six {
    let mut out = Six::default();
    for g in 0..groups {
        out = out.plus(&row(store, line, g, count).times(&weights[g]));
    }
    out
}

/// The lane of a polynomial that lane b of another meets in coefficient i, with its sign.
#[inline(always)]
fn met(x: &[u64], b: usize, i: usize) -> u64 {
    let lane = x[(b + i) % 256];
    if b + i < 256 { lane } else { P.wrapping_sub(lane) }
}

/// The sum of the weights times these lanes.
fn turned(x: &[u64], b: usize, each: &[Six]) -> Six {
    let (mut sums, mut out) = ([0u128; 6], [0; 6]);
    for i in 0..each.len() {
        let lane = met(x, b, i) as u128;
        for a in 0..6 {
            sums[a] = sums[a].wrapping_add(lane.wrapping_mul(each[i].0[a] as u128));
        }
    }
    for a in 0..6 {
        out[a] = prime::reduce(sums[a]);
    }
    Six(out)
}

/// Adds the products of an entry with the right factors y to the sums of its block.
fn add_entry(sums: &mut [Six], x: &Six, y: &[Six], w: &Six) {
    for n in 0..y.len() {
        sums[n] = sums[n].plus(&products(x, &y[n]).times(w));
    }
}

/// Adds the lanes of u, each times w.
fn add_lanes(sums: &mut [Six; 6], u: &Six, w: &Six) {
    for a in 0..6 {
        sums[a] = sums[a].plus(&w.scale(u.0[a]));
    }
}

impl Whole for Six {
    fn plus(&self, b: &Six) -> Six {
        Six::plus(self, b)
    }

    fn minus(&self, b: &Six) -> Six {
        Six::minus(self, b)
    }

    fn times(&self, b: &Six) -> Six {
        Six::times(self, b)
    }

    fn draw_many(s: &mut Stream, count: usize, out: &mut Vec<Six>) {
        for _ in 0..count {
            out.push(Six::draw(s));
        }
    }

    fn node(m: usize) -> Six {
        unit(0).scale(m as u64)
    }

    fn is_node(&self) -> bool {
        self.0[0] < 15 && *self == Six::node(self.0[0] as usize)
    }

    fn basis(n: usize, at: &Six) -> Vec<Six> {
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            out.push(weight(n, i, at));
        }
        out
    }

    fn dot(a: &[Six], b: &[Six]) -> Six {
        let mut out = Six::default();
        for i in 0..a.len() {
            out = out.plus(&a[i].times(&b[i]));
        }
        out
    }

    fn of(data: &Data) -> &[Six] {
        data.six()
    }

    fn wrap(v: Vec<Six>) -> Data {
        Data::Six(v)
    }

    fn mix(v: &mut [Six], w: &[Six], size: usize, count: usize) {
        for i in 0..count {
            let mut sum = Six::default();
            for m in 0..w.len() {
                sum = sum.plus(&v[m * size + i].times(&w[m]));
            }
            v[i] = sum;
        }
    }
}

impl Big for Six {
    const PACK: usize = 6;

    fn rows(_: &Plan, store: &Store, line: &Line, weights: &[Six], all: bool) -> Six {
        weighed(store, line, weights, line.count.div_ceil(6), all as usize * line.form.products.len())
    }

    /// The right factor is lane b of a polynomial of s, and the left one sums the weights times the lanes of x that it
    /// meets.
    fn star(store: &Store, line: &Line, weights: &[Six], x: &mut Vec<Six>, y: &mut Vec<Six>) {
        let Some((left, right)) = line.form.star else { return };
        let (left, right, mut each) = (store.point(left).wide(), store.point(right).wide(), Vec::new());
        for i in 0..line.count {
            each.push(weights[i / 6].times(&unit(i % 6)));
        }
        for at in 0..right.len() {
            x.push(turned(&left[at - at % 256..], at % 256, &each));
            y.push(unit(0).scale(right[at]));
        }
    }

    fn cross(_: &Plan, store: &Store, g: &Groups<Six>) -> Vec<Six> {
        let (mut out, mut y) = (vec![Six::default(); 64], [Six::default(); 8]);
        for i in 0..g.size {
            let here = (g.entries.len() - i).div_ceil(g.size);
            for m in 0..here {
                let e = g.entries[m * g.size + i];
                y[m] = lanes(store, e.right, e.group);
            }
            for m in 0..here {
                let e = g.entries[m * g.size + i];
                add_entry(
                    &mut out[8 * m..],
                    &lanes(store, e.left, e.group),
                    &y[..here],
                    &g.weights[e.weight],
                );
            }
        }
        y.zeroize();
        out
    }

    fn second(_: &Plan, _: &Store, _: &Groups<Six>, _: &[Six], _: &mut [Six]) {}

    fn fold(
        _: &Plan,
        store: &Store,
        g: &Groups<Six>,
        at: &[Six],
        _: &[Six],
        x: &mut Vec<Six>,
        y: &mut Vec<Six>,
    ) {
        let (mut left, mut right) = ([Six::default(); 6], [Six::default(); 6]);
        for i in 0..g.size {
            (left, right) = ([Six::default(); 6], [Six::default(); 6]);
            for m in 0..(g.entries.len() - i).div_ceil(g.size) {
                let e = g.entries[m * g.size + i];
                add_lanes(&mut left, &lanes(store, e.left, e.group), &at[m].times(&g.weights[e.weight]));
                add_lanes(&mut right, &lanes(store, e.right, e.group), &at[m]);
            }
            for a in 0..6 {
                x.push(left[a].times(&unit(a)));
                y.push(right[a]);
            }
        }
        left.zeroize();
        right.zeroize();
    }
}
