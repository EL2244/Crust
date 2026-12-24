//! Unlike numbers of groups under one name, in the form with reuse of nonces (proof file, section 7, rules 4 and 5,
//! and Table B). This form has no code, so the play runs its program on the crate's engine and dealing, in rings of
//! degree 1 to 8 in place of 256, with all counts of the circuit scaled alike and no spares. Five helpers hold two
//! lanes. Helper 0 and the coordinator are corrupt. An old pair of polynomials holds xi and l = xi mod 8 of a donor
//! in lane 0, and in lane 1 those of an attempt whose psi = xi + 8 c s1 has opened. The helpers are given their points.
//!
//! The rule says that the task fixes the number of groups and that the name of the batch covers it. Without it the
//! callers may take the number from the coordinator, which tells one honest helper 60 groups and the others 61. It
//! answers each round with zeros, so that all bits and trits are constants. Covers are taken by a running index, so
//! one cover then hides the show that enters the donor at some helpers and another show at the rest. Each cover on
//! sums gives two linear equations. The numbers come from trials. The gain came only in large batches (61 groups is
//! near the cap) and at some places of the donor, and sums that meet under one cover are needed but not enough.
#[path = "support/batch.rs"]
mod support;
use attacks_gyre_helped::algebra::solve;
use attacks_gyre_helped::dealer::Tape;
use attacks_gyre_helped::judge::report;
use gyre_helped::deal::{self, Use, pair_stream};
use gyre_helped::engine::Helper;
use gyre_helped::field::{HALF, Q, add, centre, inverse, low_root, mul, neg, of_signed, sub};
use gyre_helped::hash::{digest, uniforms};
use gyre_helped::pack::{Geometry, dot, lane, point, weights};
use gyre_helped::shows::{Fresh, Kind, Many, Out, Program, Show, View};
use gyre_helped::wire::{Reader, Writer};
use std::collections::BTreeMap;
use support::{WIDTH, lanes_of, message};

const M: usize = 5;
const DONOR: usize = 20;

/// A fresh value of a group, or a kept one, by its number.
#[derive(Clone, Copy)]
enum Value {
    Fresh(usize),
    Kept(usize),
}
use Value::{Fresh as F, Kept as K};

/// A show: a product of two values, or a sum of kept values and bits by public weights. A sum that can
/// enter a donor names the old polynomial. Trits are left out of the sums, since they are 0 in this play.
#[derive(Clone, Default)]
struct Plan {
    keep: bool,
    product: Option<(Value, Value)>,
    kept: Vec<(usize, u32)>,
    bits: Vec<(usize, u32)>,
    old: Option<usize>,
}

/// Row j of the matrix of a polynomial, modulo X^n + 1.
fn row_of(a: &[u32], j: usize) -> Vec<u32> {
    (0..a.len()).map(|k| if k <= j { a[j - k] } else { neg(a[a.len() + j - k]) }).collect()
}

/// The 13 rounds of one group in a ring of degree n, and the count of its fresh values.
fn rounds(n: usize) -> (Vec<Vec<Plan>>, usize) {
    let (n1, n2, mut tape) = (5 * n, 6 * n, Tape::new("matrix", n as u64));
    let (c, tests) = (n1 + n2, 3 * n2);
    let (m_bits, u_bits) = (WIDTH * c, WIDTH * c + 6 * n1);
    let (p_bits, test_bits) = (u_bits + 4 * n2, u_bits + 5 * n2);
    let (bits, trits) = (test_bits + tests, 2 * c);
    let product = |a: Value, b: Value, keep: bool| Plan { keep, product: Some((a, b)), ..Plan::default() };
    let sum = |bits: Vec<(usize, u32)>| Plan { keep: true, bits, ..Plan::default() };
    let number = |at: usize, width: usize| Vec::from_iter((0..width).map(|b| (at + b, 1 << b)));
    let square = |at: usize, keep: bool| product(F(at), F(at), keep);
    let (sums, factors) = (trits + tests, trits + tests + 2 * c);
    let (times, xi) = (factors + tests, factors + tests + 2 * c);
    let (l, r, m, mut form) = (xi + n1, xi + 2 * n1, xi + 2 * n1 + n2, xi + 3 * n1 + n2);
    let mut out: Vec<Vec<Plan>> = vec![Vec::new(); 6];
    out[0].extend((0..bits).map(|i| square(i, false)));
    out[0].extend((0..trits).map(|i| square(bits + i, true)));
    out[0].extend((0..tests).map(|i| square(bits + trits + c + i, true)));
    out[1].extend((0..trits).map(|i| product(F(bits + i), K(i), false)));
    out[1].extend(
        (0..2 * c).map(|i| sum((13 * (1 - i % 2)..WIDTH).map(|b| (WIDTH * (i / 2) + b, 1)).collect())),
    );
    out[1].extend((0..tests).map(|i| product(K(trits + i), F(test_bits + i), true)));
    out[2].extend((0..2 * c).map(|i| product(F(bits + trits + i / 2), K(sums + i), true)));
    out[3].extend((0..c).map(|i| product(K(times + 2 * i), K(times + 2 * i + 1), false)));
    // Round 5 keeps xi and l by rule 5, then R and m. Round 6 opens D = 16 A ((xi - l) / 8 - m) + 16 m' + u - R.
    out[4].extend((0..n1).map(|i| Plan { old: Some(i), ..sum(number(WIDTH * i, WIDTH)) }));
    out[4].extend((0..n1).map(|i| Plan { old: Some(n1 + i), ..sum(number(WIDTH * i, 3)) }));
    out[4].extend((0..n2).map(|j| sum(number(WIDTH * (n1 + j), WIDTH))));
    out[4].extend((0..n1).map(|i| sum((0..6).map(|b| (m_bits + 6 * i + b, 9 << b)).collect())));
    let a: Vec<Vec<u32>> = (0..30).map(|_| tape.values(n)).collect();
    for j in 0..n2 {
        let row: Vec<u32> = (0..5).flat_map(|i| row_of(&a[5 * (j / n) + i], j % n)).collect();
        let terms =
            |i: usize| [(xi + i, 2), (l + i, Q - 2), (m + i, Q - 16)].map(|(at, w)| (at, mul(w, row[i])));
        let kept = (0..n1).flat_map(terms).chain([(r + j, Q - 1)]).collect();
        let bits = [number(u_bits + 4 * j, 4), vec![(p_bits + j, 144)]].concat();
        out[5].push(Plan { kept, bits, ..Plan::default() });
    }
    for g in 0..3 {
        out.push((0..n2).map(|j| sum(number(WIDTH * (n1 + j) + [11, 17, 0][g], 6))).collect());
        out.push((0..n2).map(|j| product(K(factors + 3 * j + g), K(form + j), false)).collect());
        form += n2;
    }
    out.push((0..n2).map(|j| sum(number(WIDTH * (n1 + j), 4))).collect());
    (out, bits + trits + c + tests)
}

/// The weights of the fresh bits of a show on the two lanes. A show that enters the donor gives them 0 on lane 0.
fn on_lanes(plan: &Plan, donor: bool) -> [u32; 2] {
    [!(donor && plan.old.is_some()) as u32, 1]
}

/// One group at one helper. It holds points of the old polynomials if it takes the donor.
struct Group {
    plan: (Vec<Vec<Plan>>, usize),
    view: View,
    old: Option<Vec<u32>>,
    at: usize,
    fresh: Vec<u32>,
    kept: Vec<u32>,
    over_root: Vec<Vec<u32>>,
}

impl Program for Group {
    fn fresh(&self) -> usize {
        self.plan.1
    }

    fn shows(&self) -> [usize; 2] {
        let kept = self.plan.0.iter().flatten().filter(|p| p.keep).count();
        [kept, self.plan.0.iter().flatten().count() - kept]
    }

    fn ask(&mut self, fresh: &mut Fresh) -> Vec<Show> {
        if self.at == 0 {
            self.fresh = (0..self.plan.1).map(|_| fresh.take()).collect();
        }
        let value = |v: Value| match v {
            F(i) => self.fresh[i],
            K(i) => self.kept[i],
        };
        let show = |plan: &Plan| {
            let (mut s, on) = (
                Show::new(if plan.keep { Kind::Keep } else { Kind::Open }),
                on_lanes(plan, self.old.is_some()),
            );
            plan.product.iter().for_each(|&(a, b)| s.pair(value(a), value(b)));
            plan.kept.iter().for_each(|&(i, w)| s.plus(mul(w, self.kept[i])));
            for &(b, w) in &plan.bits {
                let half = on.map(|x| mul(x, mul(w, HALF)));
                s.pair(self.fresh[b], self.view.at(&[0, 1].map(|q| mul(half[q], self.over_root[b][q]))));
                s.plus(self.view.at(&half));
            }
            if let (Some(i), Some(old)) = (plan.old, &self.old) {
                s.pair(old[i], self.view.at(&[1, 0]));
            }
            s
        };
        self.plan.0.get(self.at).map_or(Vec::new(), |round| round.iter().map(show).collect())
    }

    fn take(&mut self, outs: &[Out]) {
        for out in outs {
            match out {
                Out::Kept(p) => self.kept.push(*p),
                Out::Opened(lanes, _) if self.at == 0 => {
                    self.over_root.push(lanes.iter().map(|&x| inverse(low_root(x).unwrap_or(0))).collect())
                }
                Out::Opened(..) => {}
            }
        }
        self.at += 1;
    }
}

/// A show as the adversary places it: its plan, whether it enters the donor, and the random sharings that it reads,
/// by their number in the batch. On zero lanes a kept value is its mask.
type Placed<'a> = (&'a Plan, bool, Vec<(usize, u32)>);

/// The shows of a helper with this many groups, in the order of their covers.
fn layout(plan: &(Vec<Vec<Plan>>, usize), groups: usize) -> Vec<Placed<'_>> {
    let (mut kept, mut mask, mut out) = (vec![Vec::new(); groups], plan.1 * groups, Vec::new());
    for round in &plan.0 {
        for g in 0..groups {
            for show in round {
                let mut terms: Vec<(usize, u32)> = show.kept.iter().map(|&(i, w)| (kept[g][i], w)).collect();
                if show.keep {
                    terms.push((mask, Q - 1));
                    kept[g].push(mask);
                    mask += 1;
                }
                out.push((show, g == DONOR && show.old.is_some(), terms));
            }
        }
    }
    out
}

/// A sparse equation, and the number from which unknowns stand for lanes of the old polynomials.
type Row = (BTreeMap<usize, u32>, u32);
const OLD: usize = 1 << 40;

fn reduce(row: &mut Row, pivots: &BTreeMap<usize, Row>) {
    let mut from = 0;
    while let Some((v, c)) = row.0.range(from..).map(|(&v, &c)| (v, c)).find(|x| pivots.contains_key(&x.0)) {
        for (&x, &y) in &pivots[&v].0 {
            let left = sub(row.0.remove(&x).unwrap_or(0), mul(c, y));
            if left != 0 {
                row.0.insert(x, left);
            }
        }
        (row.1, from) = (sub(row.1, mul(c, pivots[&v].1)), v + 1);
    }
}

/// Runs the batch up to the first echo. It gives what the adversary reads of xi - l in lane 1, and whether some of
/// its equations clash. points holds each helper's points of the old polynomials.
fn batch(n: usize, counts: [usize; M], named: bool, mut points: Vec<Vec<u32>>) -> (Vec<Option<u32>>, bool) {
    let (geo, plan, kid) = (Geometry::new(M, 1, 2).unwrap(), rounds(n), [1; 64]);
    let at = weights(&[lane(0), lane(1), point(0)], &Vec::from_iter((0..M).map(point)));
    let keys = |a: usize| {
        Vec::from_iter((0..M).map(|b| Tape::new("pair", (M * a.min(b) + a.max(b)) as u64).bytes()))
    };
    // Under the rule the task names the number of groups, and so does the name of the batch.
    let task = |a: usize| [if named { counts[a] as u8 } else { 0 }; 32];
    let helper = |a: usize| {
        let group = |g: usize| Group {
            plan: plan.clone(),
            view: View::of(geo.to_points[a].clone()),
            old: (g == DONOR).then(|| points[a].clone()),
            at: 0,
            fresh: Vec::new(),
            kept: Vec::new(),
            over_root: Vec::new(),
        };
        let program = Many::of((0..counts[a]).map(group).collect());
        Helper::new(&geo, a, keys(a), kid, task(a), &[a as u8; 32], program)
    };
    let mut helpers: Vec<_> = (0..M).map(helper).collect();
    // From here on the adversary acts, on messages and on the keys and points of helper 0.
    let old = points.swap_remove(0);
    drop(points);
    let nonces: Vec<u8> =
        (0..M).flat_map(|a| helpers[a].round(&geo, &task(a)).unwrap()[1..].to_vec()).collect();
    let rid = |a: usize| digest(b"gyre-helped/batch", &[&kid, &task(a), &nonces]);
    let (kept, all) = (plan.0.iter().flatten().filter(|p| p.keep).count(), plan.0.iter().flatten().count());
    let wanted = |g: usize| ((plan.1 + kept) * g, all * g);
    let dealings = |g: usize| (deal::dealings(&geo, wanted(g).0), deal::dealings(&geo, wanted(g).1));
    // The adversary deals and receives for helper 0 as the crate does, with each peer under the name that this peer
    // holds. Helpers 1 to 3 fix its random sharings and 2 to 4 its covers, so it sends to helpers 4 and 1 alone.
    let (low, (dr, dc)) = (*counts.iter().min().unwrap(), dealings(*counts.iter().max().unwrap()));
    let draw = |what: Use, (i, j): (usize, usize), count: usize| {
        uniforms(&mut pair_stream(&keys(0)[i + j], &rid(i + j), 1, what, i, j), count)
    };
    let mix =
        |w: &[u32], lists: &[Vec<u32>], u: usize| dot(w, &Vec::from_iter(lists.iter().map(|list| list[u])));
    let seeds = [1, 2, 3].map(|j| draw(Use::Random, (0, j), dr));
    let free = [0, 1, 2, 3, 4].map(|j| if j < 2 { vec![0; dc] } else { draw(Use::Cover, (0, j), dc) });
    let (pad1, pad4) = (draw(Use::Pad, (0, 1), dc), draw(Use::Pad, (0, 4), dr));
    let mut sent = vec![vec![Vec::new(); M]];
    sent[0][1] = (0..dc).map(|u| add(mix(&geo.cover[0][1], &free, u), pad1[u])).collect();
    sent[0][4] = (0..dr).map(|u| add(mix(&geo.fill[0][4], &seeds, u), pad4[u])).collect();
    for a in 1..M {
        let reply = helpers[a].round(&geo, &nonces).unwrap();
        let mut r = Reader::new(&reply[5..]);
        sent.push((0..M).map(|_| (r.list(1 << 26).unwrap(), r.short()).0).collect());
    }
    // It cuts or fills each list to the length that its receiver expects.
    let cut = |i: usize, j: usize, g: usize| {
        let mut list = sent[i][j].clone();
        list.resize(deal::sent(&geo, i, j, dealings(g).0, dealings(g).1), 0);
        list
    };
    // Dealer 1 sends it points of random sharings, and dealer 4 points of covers. All others come from streams.
    let (lr, lc) = dealings(low);
    let less = |i: usize, count: usize| {
        let (list, pad) = (cut(i, 0, low), draw(Use::Pad, (i, 0), count));
        Vec::from_iter((0..count).map(|u| sub(list[u], pad[u])))
    };
    let mut points = vec![Vec::from_iter((0..lr).map(|u| mix(&geo.fill[0][0], &seeds, u))), less(1, lr)];
    points.extend([2, 3, 4].map(|i| draw(Use::Random, (i, 0), lr)));
    let randoms: Vec<u32> = (0..wanted(low).0).map(|t| mix(&geo.extract[t % 4], &points, t / 4)).collect();
    points = vec![Vec::from_iter((0..lc).map(|u| mix(&geo.cover[0][0], &free, u)))];
    points.extend([1, 2, 3].map(|i| draw(Use::Cover, (i, 0), lc)).into_iter().chain([less(4, lc)]));
    let covers: Vec<u32> = (0..wanted(low).1).map(|t| mix(&geo.extract[t % 4], &points, t / 4)).collect();
    let mut said = vec![Vec::new(); M];
    for a in 1..M {
        let mut w = Writer::new();
        (0..M).for_each(|i| (w.values(&cut(i, a, counts[a])), w.bytes(&[0; 32])).1);
        let mut reply = helpers[a].round(&geo, &w.finish()).unwrap();
        while reply[0] == 3 {
            let values = lanes_of(&reply[1..]);
            reply = helpers[a].round(&geo, &message(&[&vec![0; 2 * values.len()]])).unwrap();
            said[a].extend(values);
        }
    }
    let placed: Vec<_> = counts.iter().map(|&g| layout(&plan, g)).collect();
    let (mut pivots, mut clash) = (BTreeMap::new(), false);
    for t in 0..covers.len() {
        let open = |x: &Placed| x.0.product.is_none() && x.2.iter().all(|term| term.0 < randoms.len());
        if !(1..M).all(|a| open(&placed[a][t])) {
            continue;
        }
        for s in 0..2 {
            // The cover is zero in lane s. A point is a sum over the two lanes and the point of helper 0.
            let mut row: Row = (BTreeMap::new(), neg(mul(geo.to_lanes[s][0], covers[t])));
            for a in 1..M {
                let ((show, enters, terms), by) = (&placed[a][t], geo.to_lanes[s][a]);
                let half = show.bits.iter().fold(0, |x, b| add(x, mul(b.1, HALF)));
                let constant = geo.at(a, &on_lanes(show, *enters).map(|x| mul(x, half)));
                row.1 = add(row.1, mul(by, sub(said[a][t], constant)));
                let entry = show.old.filter(|_| *enters).map(|i| (OLD + 2 * i, geo.at(a, &[1, 0]), old[i]));
                for (v, w, own) in terms.iter().map(|&(i, w)| (2 * i, w, randoms[i])).chain(entry) {
                    row.1 = sub(row.1, mul(mul(by, w), mul(at[a][2], own)));
                    for q in 0..2 {
                        let e = row.0.entry(v + q).or_insert(0);
                        *e = add(*e, mul(mul(by, w), at[a][q]));
                    }
                }
            }
            row.0.retain(|_, c| *c != 0);
            reduce(&mut row, &pivots);
            clash |= row.0.is_empty() && row.1 != 0;
            if let Some((&v, &c)) = row.0.iter().next() {
                let by = inverse(c);
                pivots.insert(v, (row.0.iter().map(|(&x, &y)| (x, mul(y, by))).collect(), mul(row.1, by)));
            }
        }
    }
    let read = |i: usize| {
        let mut row = (BTreeMap::from([(OLD + 2 * i + 1, 1), (OLD + 2 * (5 * n + i) + 1, Q - 1)]), 0);
        reduce(&mut row, &pivots);
        row.0.is_empty().then(|| neg(row.1))
    };
    ((0..5 * n).map(read).collect(), clash)
}

fn play(n: usize, counts: [usize; M], named: bool) -> String {
    let mut tape = Tape::new("old", n as u64);
    let xi: Vec<[u32; 3]> = (0..5 * n).map(|_| [tape.value(), tape.value(), tape.value()]).collect();
    let l: Vec<[u32; 3]> = xi.iter().map(|p| [p[0] % 8, p[1] % 8, tape.value()]).collect();
    let s1: Vec<u32> = (0..5 * n).map(|_| of_signed(i64::from(tape.below(9)) - 4)).collect();
    let c: Vec<u32> =
        (0..n).map(|k| if k % 3 == 0 { of_signed(1 - 2 * i64::from(tape.below(2))) } else { 0 }).collect();
    let times_c = |i: usize| dot(&row_of(&c, i % n), &s1[i / n * n..i / n * n + n]);
    let psi: Vec<u32> = (0..5 * n).map(|i| add(xi[i][1], mul(8, times_c(i)))).collect();
    let at = weights(&[lane(0), lane(1), point(0)], &Vec::from_iter((0..M).map(point)));
    let points = at.iter().map(|w| xi.iter().chain(&l).map(|p| dot(w, p)).collect()).collect();
    let (read, clash) = batch(n, counts, named, points);
    let right = (0..5 * n).filter(|&i| read[i] == Some(xi[i][1] - l[i][1])).count();
    // psi - (xi - l) is l + 8 c s1.
    let cs1 = |i: usize| of_signed(centre(sub(psi[i], read[i].unwrap_or(0))) >> 3);
    let row = |j: usize| row_of(&c, j).into_iter().chain((0..5).map(|p| cs1(p * n + j))).collect();
    let found = solve((0..n).map(row).collect(), n).unwrap();
    let whole = (0..5 * n).all(|i| found[i % n][i / n] == s1[i]);
    let (gain, note) =
        (if whole { "and s1" } else { "no key" }, if clash { ", and equations clash" } else { "" });
    format!("xi - l of the other lane at {right} of {} places, {gain}{note}", 5 * n)
}

/// Under two names the honest streams differ, so no common sharings stand behind the equations.
fn cases(n: usize) {
    let (all, none) = (format!("{0} of {0} places, and s1", 5 * n), format!("0 of {} places, no key", 5 * n));
    let clash = format!("{none}, and equations clash");
    let cases = [
        ("61 groups at all helpers", [61; M], false, &none),
        ("60 groups at one helper", [61, 61, 61, 61, 60], false, &all),
        ("41 groups, and 40 at one helper", [41, 41, 41, 41, 40], false, &none),
        ("60 groups at one helper, with the number in the name", [61, 61, 61, 61, 60], true, &clash),
    ];
    for (name, counts, named, expected) in cases {
        let expected = format!("xi - l of the other lane at {expected}");
        report(&format!("degree {n}, {name}"), &play(n, counts, named), &expected);
    }
}

#[test]
fn unlike_numbers_of_groups() {
    cases(1);
    cases(2);
}

#[test]
#[ignore = "about twelve minutes"]
fn unlike_numbers_of_groups_in_larger_rings() {
    cases(4);
    cases(8);
}
