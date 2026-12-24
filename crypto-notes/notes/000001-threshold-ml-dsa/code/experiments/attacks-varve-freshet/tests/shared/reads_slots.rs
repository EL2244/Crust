//! Short values in the slots, from fewer points than the degree asks. The polynomials that vanish at the known points
//! give a lattice of five dimensions at most, and each coefficient is rounded in it.
#![allow(dead_code)]
use freshet::Setting;
use mldsa::encode::pk_decode;
use mldsa::ring::{centre, mul, reduce_signed, sub, vector_norm};
use mldsa::{Poly, PublicKey, Q, Set};
use range_keys::share::{blend, inverse, lagrange};
use std::collections::HashMap;

type Basis = Vec<Vec<i64>>;

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

fn real(v: &[i64]) -> Vec<f64> {
    v.iter().map(|&x| x as f64).collect()
}

fn orthogonal(b: &Basis) -> Vec<Vec<f64>> {
    let mut out: Vec<Vec<f64>> = Vec::new();
    for row in b {
        let mut v = real(row);
        for u in &out {
            let mu = dot(&real(row), u) / dot(u, u);
            v.iter_mut().zip(u).for_each(|(x, y)| *x -= mu * y);
        }
        out.push(v);
    }
    out
}

/// Takes from v the multiples of the first rows that the nearest planes give.
fn reduce(b: &[Vec<i64>], star: &[Vec<f64>], v: &mut [i64]) {
    for j in (0..b.len()).rev() {
        let r = (dot(&real(v), &star[j]) / dot(&star[j], &star[j])).round() as i64;
        v.iter_mut().zip(&b[j]).for_each(|(x, y)| *x -= r * y);
    }
}

fn lll(mut b: Basis) -> Basis {
    let mut k = 1;
    while k < b.len() {
        let star = orthogonal(&b);
        let (head, rest) = b.split_at_mut(k);
        reduce(head, &star, &mut rest[0]);
        let (before, mu) = (dot(&star[k - 1], &star[k - 1]), dot(&real(&b[k]), &star[k - 1]));
        if dot(&star[k], &star[k]) + mu * mu / before >= 0.99 * before {
            k += 1;
        } else {
            b.swap(k - 1, k);
            k = (k - 1).max(1);
        }
    }
    b
}

/// The slots of group g that hold an element, and the known points with the slots that are filled with zero.
fn group(s: &Setting, points: &[usize], g: usize) -> (usize, Vec<u32>) {
    let used = s.slots.min(5 - s.slots * g);
    let zeros = (used..s.slots).map(|k| s.slot(k));
    (used, points.iter().map(|&i| i as u32).chain(zeros).take(s.degree + 1).collect())
}

/// A reduced basis for the values in the used slots of all polynomials of degree e that vanish at these points.
fn kernel(s: &Setting, used: usize, zeros: &[u32]) -> Basis {
    let free = used.min(s.degree + 1 - zeros.len());
    let at =
        |x: u32, k: usize| (0..k).fold(zeros.iter().fold(1, |v, &z| mul(v, sub(x, z))), |v, _| mul(v, x));
    let mut rows: Vec<Vec<u32>> = (0..free).map(|k| (0..used).map(|c| at(s.slot(c), k)).collect()).collect();
    for c in 0..free {
        let by = inverse(rows[c][c]);
        rows[c].iter_mut().for_each(|x| *x = mul(*x, by));
        let pivot = rows[c].clone();
        for row in rows.iter_mut().enumerate().filter(|(j, _)| *j != c).map(|(_, row)| row) {
            let t = row[c];
            row.iter_mut().zip(&pivot).for_each(|(x, &p)| *x = sub(*x, mul(t, p)));
        }
    }
    let top = rows.iter().map(|row| row.iter().map(|&x| x.into()).collect());
    let wrap = (free..used).map(|c| (0..used).map(|k| if k == c { Q.into() } else { 0 }).collect());
    lll(top.chain(wrap).collect())
}

/// All sums of the rows with factors -1, 0 and 1.
fn near(b: &Basis) -> Basis {
    let step = |sums: Basis, row: &Vec<i64>| {
        let moved = |v: &Vec<i64>, k: i64| v.iter().zip(row).map(|(x, y)| x + k * y).collect::<Vec<_>>();
        sums.iter().flat_map(|v| [0, 1, -1].map(|k| moved(v, k))).collect()
    };
    b.iter().fold(vec![vec![0; b.len()]], step)
}

fn square(v: &[i64]) -> f64 {
    dot(&real(v), &real(v))
}

/// The gap: the least distance between two solutions that these points leave for one coefficient of the first group. At
/// 1 the points say nothing.
pub fn gap(s: &Setting, points: &[usize]) -> f64 {
    let (used, zeros) = group(s, points, 0);
    near(&kernel(s, used, &zeros))[1..].iter().map(|v| square(v).sqrt()).fold(f64::MAX, f64::min)
}

/// The fixed parties and then, in rising order, count parties of a list, with the widest gap among 3,000 draws.
pub fn best_set(s: &Setting, fixed: &[usize], count: usize, from: &[usize]) -> Vec<usize> {
    let draw = |k| {
        let coins: [u8; 128] = harness::seed::fixed("set", k);
        let mut all = from.to_vec();
        (0..count).for_each(|j| all.swap(j, j + coins[j] as usize % (from.len() - j)));
        all.truncate(count);
        all.sort();
        let set = [fixed, &all].concat();
        (gap(s, &set), set)
    };
    (0..3000).map(draw).max_by(|a, b| a.0.total_cmp(&b.0)).unwrap().1
}

/// Another value for one coefficient of one group, with the growth of the squared distance from the centre.
pub struct Move {
    place: usize,
    by: [i64; 5],
    cost: f64,
}

/// The nearest values, and the next ones.
pub struct Rounded {
    pub best: [Poly; 5],
    moves: Vec<Move>,
}

/// Rounds each coefficient to the vector that fits the shares and lies nearest to the centre.
pub fn round(s: &Setting, points: &[usize], shares: &[Vec<u32>], centre_at: &[Poly; 5]) -> Rounded {
    let mut out = Rounded { best: [[0; 256]; 5], moves: Vec::new() };
    for g in 0..s.groups {
        let (used, known) = group(s, points, g);
        let basis = kernel(s, used, &known);
        let (star, around) = (orthogonal(&basis), near(&basis));
        let mut rows: Vec<_> = shares.iter().map(|v| v[256 * g..256 * (g + 1)].to_vec()).collect();
        rows.resize(known.len(), vec![0; 256]);
        let some: Vec<_> = (0..used).map(|c| blend(&rows, &lagrange(&known, s.slot(c)), 0, 256)).collect();
        for j in 0..256 {
            let from = |c: usize| centre(sub(some[c][j], centre_at[s.slots * g + c][j])).into();
            let mut rest: Vec<i64> = (0..used).map(from).collect();
            reduce(&basis, &star, &mut rest);
            let less = |v: &Vec<i64>| rest.iter().zip(v).map(|(x, y)| x - y).collect::<Vec<_>>();
            let mut all: Vec<_> = around.iter().map(less).map(|v| (square(&v), v)).collect();
            all.sort_by(|a, b| a.0.total_cmp(&b.0));
            for c in 0..used {
                let r = s.slots * g + c;
                out.best[r][j] = reduce_signed(all[0].1[c] + i64::from(centre_at[r][j]));
            }
            for (distance, v) in all[1..].iter().take(6) {
                let mut by = [0; 5];
                (0..used).for_each(|c| by[s.slots * g + c] = v[c] - all[0].1[c]);
                out.moves.push(Move { place: 256 * g + j, by, cost: distance - all[0].0 });
            }
        }
    }
    out
}

/// The largest gap between A s1 and 2^13 t1 under a true s1.
const CLOSE: u32 = 6000;
/// The most sets of moves in one half of the search.
const CAP: usize = 1 << 20;

/// A set of moves: the set that it extends, its last move, and its effect on four values of A s1.
type Sets = Vec<(usize, usize, [u32; 4])>;

fn sets(moves: &Moves, budget: f64) -> Option<Sets> {
    let mut out = vec![(0, usize::MAX, [0; 4])];
    let mut open = vec![(0, 0, budget)];
    while let Some((set, from, left)) = open.pop() {
        for k in (from..moves.len()).take_while(|&k| moves[k].0.cost <= left) {
            let sum = std::array::from_fn(|i| mldsa::ring::add(out[set].2[i], moves[k].1[i]));
            out.push((set, k, sum));
            open.push((out.len() - 1, k + 1, left - moves[k].0.cost));
        }
        if out.len() > CAP {
            return None;
        }
    }
    Some(out)
}

type Moves<'a> = Vec<(&'a Move, [u32; 4])>;

fn within(a: &[u32], b: &[u32; 4], bound: u32) -> bool {
    (0..4).all(|i| centre(sub(a[i], b[i])).unsigned_abs() <= bound)
}

impl Rounded {
    /// The moves in this many lists, cheapest first, each with its effect on the first four values of A x.
    fn lists(&self, key: &PublicKey, count: usize) -> Vec<Moves<'_>> {
        let column = |r: usize| {
            let (mut unit, mut w) = ([[0; 256]; 5], [[0; 256]; 6]);
            unit[r][0] = 1;
            key.a.times(&unit, &mut w);
            w[0]
        };
        let columns = [0, 1, 2, 3, 4].map(column);
        let effect = |m: &Move| {
            let j = m.place % 256;
            let turned = |r: usize, k: usize| {
                i64::from(centre(columns[r][(k + 256 - j) % 256])) * if k < j { -1 } else { 1 }
            };
            std::array::from_fn(|k| reduce_signed((0..5).map(|r| m.by[r] * turned(r, k)).sum()))
        };
        let mut out = vec![Vec::new(); count];
        self.moves.iter().for_each(|m| out[m.place % count].push((m, effect(m))));
        out.iter_mut().for_each(|list| list.sort_by(|a, b| a.0.cost.total_cmp(&b.0.cost)));
        out
    }

    /// The rounded values after these sets of moves.
    fn moved(&self, chosen: &[(&Moves, &Sets, usize)]) -> [Poly; 5] {
        let mut x = self.best;
        for &(moves, sets, mut at) in chosen {
            while at != 0 {
                let (m, j) = (moves[sets[at].1].0, moves[sets[at].1].0.place % 256);
                (0..5).for_each(|r| x[r][j] = reduce_signed(i64::from(x[r][j]) + m.by[r]));
                at = sets[at].0;
            }
        }
        x
    }

    /// The s1 near the rounded values that fits the public key. It meets in the middle over two lists of the likeliest
    /// sets of moves, for values of this deviation, and gives up at lists of 2^20.
    pub fn fitted(&self, pk: &[u8], deviation: f64) -> Option<[Poly; 5]> {
        let key = PublicKey::expand(Set::MlDsa65, pk)?;
        let mut t = [[0; 256]; 6];
        pk_decode(Set::MlDsa65, pk, &mut t);
        let residue = |s1: &[Poly; 5]| {
            let mut w = [[0; 256]; 6];
            key.a.times(s1, &mut w);
            std::array::from_fn::<Poly, 6, _>(|i| std::array::from_fn(|j| sub(mul(t[i][j], 8192), w[i][j])))
        };
        let (halves, goal) = (self.lists(&key, 2), residue(&self.best)[0]);
        let cell = |x: u32| (x >> 14) as i32;
        for nats in (0..40).step_by(2) {
            let budget = 2.0 * deviation * deviation * f64::from(nats);
            let (one, two) = (sets(&halves[0], budget)?, sets(&halves[1], budget)?);
            let mut grid: HashMap<_, Vec<usize>> = HashMap::new();
            for (k, set) in one.iter().enumerate() {
                grid.entry((cell(set.2[0]), cell(set.2[1]))).or_default().push(k);
            }
            for (b, set) in two.iter().enumerate() {
                let want: [u32; 4] = std::array::from_fn(|i| sub(goal[i], set.2[i]));
                let next = |k| ((cell(want[0]) + 511 + k % 3) % 512, (cell(want[1]) + 511 + k / 3) % 512);
                for &a in (0..9).filter_map(|k| grid.get(&next(k))).flatten() {
                    if within(&want, &one[a].2, CLOSE) {
                        let s1 = self.moved(&[(&halves[0], &one, a), (&halves[1], &two, b)]);
                        if vector_norm(&residue(&s1), 6) <= CLOSE {
                            return Some(s1);
                        }
                    }
                }
            }
        }
        None
    }

    /// What "make" gives on the first response near the rounded values that it takes. "goal" is the first element of
    /// the public commitment less the verifier's estimate on the rounded values. The search reads one list of 2^20.
    pub fn answered<T>(
        &self,
        key: &PublicKey,
        goal: &Poly,
        deviation: f64,
        make: impl Fn([Poly; 5]) -> Option<T>,
    ) -> Option<T> {
        let moves = self.lists(key, 1).remove(0);
        let all =
            (0..40).step_by(2).map_while(|nats| sets(&moves, 2.0 * deviation * deviation * f64::from(nats)));
        let tried = |list: Sets| {
            let close = |&k: &usize| within(goal, &list[k].2, 400_000);
            (0..list.len()).filter(close).find_map(|k| make(self.moved(&[(&moves, &list, k)])))
        };
        all.filter_map(tried).next()
    }
}

/// The judge: the places at which all five elements of a claim are true.
pub fn places_right(claim: &[Poly; 5], truth: &[Poly; 5]) -> usize {
    (0..256).filter(|&j| (0..5).all(|r| claim[r][j] == truth[r][j])).count()
}
