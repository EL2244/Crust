//! The rows of the check of the engine for large groups, as a coordinator computes them from the public plan, and slices
//! that it changes by hand.
#![allow(dead_code)]
use large_engine::base::{Wide, mask, odd_inverse};
use large_engine::hash::{self, Digest};
use large_engine::points::{self, Element, Terms};
use large_engine::program::Plan;

/// An element of a check ring, modulo x^256 + x^10 + x^5 + x^2 + 1. Only the low bits of its ring count.
pub type L = [u64; 256];

const RINGS: [(&str, usize, usize); 4] = [("Bit", 1, 8), ("Small", 17, 8), ("Wide", 64, 8), ("Q", 23, 1)];

pub fn plus(a: &mut L, b: &L, by: u64) {
    (0..256).for_each(|i| a[i] = a[i].wrapping_add(b[i].wrapping_mul(by)));
}

fn reduce(mut wide: [u64; 512]) -> L {
    for i in (256..512).rev() {
        [10, 5, 2, 0].iter().for_each(|k| wide[i - 256 + k] = wide[i - 256 + k].wrapping_sub(wide[i]));
    }
    wide[..256].try_into().unwrap()
}

pub fn times(a: &L, b: &L) -> L {
    let mut wide = [0u64; 512];
    for i in (0..256).filter(|&i| a[i] != 0) {
        (0..256).for_each(|k| wide[i + k] = wide[i + k].wrapping_add(a[i].wrapping_mul(b[k])));
    }
    reduce(wide)
}

fn turned(a: &L, t: usize) -> L {
    let mut wide = [0; 512];
    wide[t..t + 256].copy_from_slice(a);
    reduce(wide)
}

/// A solution modulo 2^bits with this rank, where each row ends with its right side. Other unknowns are zero.
pub fn solve(mut rows: Vec<Vec<u64>>, bits: usize, rank: usize) -> Option<Vec<u64>> {
    let (count, mut pivots) = (rows[0].len() - 1, Vec::new());
    for c in 0..count {
        let r = pivots.len();
        let Some(at) = (r..rows.len()).find(|&i| rows[i][c] & 1 == 1) else { continue };
        rows.swap(r, at);
        let by = odd_inverse(rows[r][c]);
        let top: Vec<_> = rows[r].iter().map(|x| x.wrapping_mul(by)).collect();
        for row in &mut rows {
            let x = row[c];
            (c..=count).for_each(|k| row[k] = row[k].wrapping_sub(x.wrapping_mul(top[k])));
        }
        rows[r] = top;
        pivots.push(c);
    }
    let mut out = vec![0; count];
    pivots.iter().enumerate().for_each(|(r, &c)| out[c] = rows[r][count] & mask(bits));
    (pivots.len() == rank).then_some(out)
}

pub struct Node {
    pub ring: usize,
    pub count: usize,
    shape: String,
    sliced: bool,
}

pub struct Step {
    pub round: usize,
    /// Gate, Lift, or the way of a place by values.
    pub kind: String,
    pub ring: usize,
    pub count: usize,
    digits: usize,
    chunk: usize,
    out: usize,
}

/// A plan, read from its printed form.
pub struct Shape {
    pub terms: Terms,
    pub nodes: Vec<Node>,
    pub steps: Vec<Step>,
    pub last: usize,
}

fn word<'a>(text: &'a str, name: &str) -> &'a str {
    let rest = text.split_once(name).map_or("", |x| x.1);
    &rest[..rest.find(|c: char| !c.is_alphanumeric()).unwrap_or(rest.len())]
}

/// The weights of one ring: by value, for the families of each step, and for the domain of each vector.
pub struct Weights {
    ring: usize,
    values: Vec<L>,
    steps: Vec<Vec<Vec<L>>>,
    domains: Vec<Vec<L>>,
}

impl Shape {
    pub fn of(plan: &Plan) -> Shape {
        let text = format!("{plan:?}");
        let (number, ring) = (
            |x: &str, name: &str| word(x, name).parse().unwrap_or(0),
            |x: &str, name: &str| RINGS.iter().position(|r| r.0 == word(x, name)).unwrap(),
        );
        let node = |x: &str| Node {
            ring: ring(x, "ring: "),
            count: number(x, "count: "),
            shape: word(x, "shape: ").into(),
            sliced: ["Drawn", "Chosen", "Kept", "Root", "Iota"].contains(&word(x, "op: ")),
        };
        let step = |x: &str| Step {
            round: number(x, "round: "),
            kind: if x.contains("kind: Values(") { word(x, "Values(") } else { word(x, "kind: ") }.into(),
            ring: ring(x, ", ring: "),
            count: number(x, ", count: "),
            digits: number(x, "{ m: "),
            chunk: if x.contains("period: ") { number(x, "period: ") } else { 256 },
            out: number(x, "out: Wire("),
        };
        let (nodes, steps) = text.split_once("steps: [").unwrap();
        let steps: Vec<_> = steps.split("Step {").skip(1).map(step).collect();
        let last = steps.iter().map(|x| x.round).max().unwrap();
        Shape { terms: *plan.terms(), nodes: nodes.split("Node {").skip(1).map(node).collect(), steps, last }
    }

    /// The classes of a round, each with its steps and the count of its wires.
    pub fn classes(&self, round: usize) -> Vec<(Vec<usize>, usize)> {
        let mut out = Vec::new();
        for (kind, ring) in (0..3).flat_map(|k| (0..4).map(move |r| (k, r))) {
            let sort = |x: &Step| ["Gate", "Lift"].iter().position(|k| *k == x.kind).unwrap_or(2);
            let fits = |i: &usize| {
                (self.steps[*i].round, self.steps[*i].ring, sort(&self.steps[*i])) == (round, ring, kind)
            };
            let all: Vec<_> = (0..self.steps.len()).filter(fits).collect();
            if kind == 2 {
                out.extend(all.iter().map(|&i| (vec![i], self.nodes[self.steps[i].out].count)));
            } else if !all.is_empty() {
                let count = all.iter().map(|&i| self.steps[i].count).sum::<usize>() * (kind + 1);
                out.push((all, count));
            }
        }
        out
    }

    /// Round and number of the class of a step.
    pub fn place(&self, step: usize) -> (usize, usize) {
        let round = self.steps[step].round;
        (round, self.classes(round).iter().position(|x| x.0.contains(&step)).unwrap())
    }

    /// The pieces of the class of a step: first wire, length, and the first of the f holders that get no slice.
    pub fn pieces(&self, (round, class): (usize, usize)) -> Vec<(usize, usize, usize)> {
        let (n, f, count) = (self.terms.n, self.terms.f, self.classes(round)[class].1);
        let turns =
            (2..=n.min(16)).fold(1, |best, t| if f * t / n * best > f * best / n * t { t } else { best });
        let parts = (count / 32).clamp(1, turns);
        let start = |k: usize| n * ((k * turns / parts + round + class) % turns) / turns;
        (0..parts)
            .map(|k| (count * k / parts, count * (k + 1) / parts - count * k / parts, start(k)))
            .collect()
    }

    /// Adds an element to the slice of holder j for a wire, in its reply to a round from 3 on. False if it gets none.
    pub fn add(
        &self,
        (round, class): (usize, usize),
        wire: usize,
        j: usize,
        x: &Element,
        reply: &mut [u8],
    ) -> bool {
        let (n, mut at) = (self.terms.n, 0);
        for (k, (steps, _)) in self.classes(round).iter().enumerate().take(class + 1) {
            let (_, bits, planes) = RINGS[self.steps[steps[0]].ring];
            for (from, len, start) in self.pieces((round, k)) {
                let gets = (j + n - start) % n >= self.terms.f;
                if k == class && (from..from + len).contains(&wire) {
                    for c in 0..planes * gets as usize {
                        let first = at + (c * len + wire - from) * bits;
                        let old = (0..bits).fold(0, |s, i| {
                            s | ((reply[(first + i) / 8] >> ((first + i) % 8)) as u64 & 1) << i
                        });
                        let change = old ^ old.wrapping_add(x[c]);
                        (0..bits).for_each(|i| {
                            reply[(first + i) / 8] ^= ((change >> i & 1) as u8) << ((first + i) % 8)
                        });
                    }
                    return gets;
                }
                at += planes * len * bits * gets as usize;
            }
        }
        unreachable!()
    }

    /// The weights under the digest that holds the notes.
    pub fn weights(&self, g: &Digest, ring: usize) -> Weights {
        let (mut s, bits) = (hash::oracle("large-engine/weights", &[g, &[ring as u8]]), RINGS[ring].1);
        let mut family = |count: usize, chunk: usize| -> Vec<L> {
            let mut one = |_| {
                let (each, mut b) = (bits.div_ceil(8), [0; 2056]);
                s.squeeze(&mut b[..if bits == 1 { 32 } else { 256 * each }]);
                let word = |i: usize| u64::from_le_bytes(b[each * i..][..8].try_into().unwrap());
                core::array::from_fn(
                    |i| if bits == 1 { (b[i / 8] >> (i % 8)) as u64 } else { word(i) } & mask(bits),
                )
            };
            (0..count.div_ceil(chunk)).map(&mut one).collect()
        };
        let values = family(8 * self.terms.slots, 1);
        let mut of = |x: &Step| {
            let own = (x.ring == ring) as usize;
            let count = if x.kind == "Lift" { 2 * own + (ring == 0) as usize } else { own };
            (0..count).map(|_| family(x.count, x.chunk)).collect()
        };
        let steps = self.steps.iter().map(&mut of).collect();
        let bound = |x: &Node| x.ring == ring && x.sliced && !x.shape.ends_with("Whole");
        let domains = self.nodes.iter().map(|x| family(x.count * bound(x) as usize, 256)).collect();
        Weights { ring, values, steps, domains }
    }

    /// The weighted rows of a lift whose wires iota are all zero.
    pub fn no_iota(&self, w: &Weights, step: usize) -> L {
        let (x, mut sum, mut all) = (&self.steps[step], [0; 256], [0; 256]);
        for (g, a) in w.steps[step][1].iter().enumerate() {
            let run: L = core::array::from_fn(|t| (256 * g + t < x.count) as u64);
            plus(&mut sum, &times(&run, a), 1 << (RINGS[w.ring].1 - x.digits));
        }
        (0..4 * self.terms.slots)
            .for_each(|v| plus(&mut all, &w.values[v], points::lane_out::<Wide>(v % 4)[0]));
        times(&sum, &all)
    }

    /// The weighted rows of a place whose value v in lane t was raised by this much.
    pub fn raised(&self, w: &Weights, step: usize, by: &dyn Fn(usize, usize) -> u64) -> L {
        let (x, mut out) = (&self.steps[step], [0; 256]);
        for v in 0..4 * self.terms.slots {
            let mut sum = [0; 256];
            for (g, a) in w.steps[step][0].iter().enumerate() {
                let inside = |t: usize| t < x.chunk && x.chunk * g + t < x.count;
                let run: L = core::array::from_fn(|t| if inside(t) { by(v, x.chunk * g + t) } else { 0 });
                plus(&mut sum, &times(&run, a), u64::MAX);
            }
            plus(&mut out, &times(&sum, &w.values[v]), 1);
        }
        out
    }

    /// For each coordinate of the value of a new single wire, its weight in all rows.
    fn column(&self, w: &Weights, step: usize, wire: usize) -> Vec<L> {
        let (x, mut out) = (&self.steps[step], vec![[0; 256]; 8]);
        let reads: Vec<_> = match &x.kind[..] {
            "Rows" => (0..4).map(|b| (b, (4 * wire + b) / x.count, (4 * wire + b) % x.count)).collect(),
            "Slots" => (0..4).map(|b| (b, 4 * (wire / x.count) + b, wire % x.count)).collect(),
            "Plain" => vec![(0, wire / x.count, wire % x.count)],
            _ => (0..4 * self.terms.slots).map(|v| (0, v, wire)).collect(),
        };
        for (b, v, t) in reads {
            let a = turned(&times(&w.steps[step][0][t / x.chunk], &w.values[v]), t % x.chunk);
            (0..8).for_each(|c| plus(&mut out[c], &a, points::lane_out::<Wide>(b)[c].wrapping_neg()));
        }
        let (beta, lanes) = (turned(&w.domains[x.out][wire / 256], wire % 256), reads_lanes(&x.kind));
        for k in !lanes as usize..8 {
            let a = times(&beta, &w.values[k]);
            plus(&mut out[k], &a, 1);
            for (b, c) in (0..4 * lanes as usize).flat_map(|b| (0..8).map(move |c| (b, c))) {
                let by = points::lane_in::<Wide>(b)[k].wrapping_mul(points::lane_out::<Wide>(b)[c]);
                plus(&mut out[c], &a, by.wrapping_neg());
            }
        }
        out
    }

    /// Changes of up to 40 new wires of a place that cancel the weighted error. The wires lie in a piece that starts at
    /// this holder.
    pub fn cancel(&self, w: &Weights, step: usize, start: usize, error: &L) -> Option<Vec<(usize, Element)>> {
        let (from, len, _) = *self.pieces(self.place(step)).iter().find(|x| x.2 == start)?;
        let wires: Vec<_> = (from..from + len.min(40)).collect();
        let columns: Vec<_> = wires.iter().flat_map(|&i| self.column(w, step, i)).collect();
        let row = |i: usize| columns.iter().map(|x| x[i]).chain([error[i].wrapping_neg()]).collect();
        let x = solve((0..256).map(row).collect(), RINGS[w.ring].1, 256)?;
        Some(wires.into_iter().zip(x.as_chunks().0.iter().copied()).collect())
    }

    /// The value at holder j of the polynomial that vanishes at these holders and is one in slot 0.
    pub fn vanishing(&self, at: &[usize], j: usize) -> Element {
        let point = |l: usize| self.terms.point::<Wide>(l);
        let nodes: Vec<_> =
            [self.terms.slot::<Wide>(0)].into_iter().chain(at.iter().map(|&l| point(l))).collect();
        points::lagrange::<Wide>(&nodes, &[point(j)])[0]
    }
}

fn reads_lanes(kind: &str) -> bool {
    kind == "Rows" || kind == "Slots"
}
