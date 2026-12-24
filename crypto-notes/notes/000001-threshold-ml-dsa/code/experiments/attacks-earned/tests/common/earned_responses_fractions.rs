//! From values y + a c' s1 modulo p', for a known fraction a and noise y, to s1. All inputs are the adversary's.
#![allow(dead_code)]
use mldsa::ring::{centre, from_signed, sub};
use mldsa::{Poly, PublicKey, Set};
use std::f64::consts::PI;

pub const P: i64 = (1 << 20) - 3;
type Vector = Vec<[i64; 256]>;

pub fn gcd(a: i64, b: i64) -> i64 {
    if b == 0 { a.abs() } else { gcd(b, a % b) }
}
pub fn lcm(a: i64, b: i64) -> i64 {
    a / gcd(a, b) * b
}
/// The inverse of a unit x modulo m.
pub fn inverse(x: i64, m: i64) -> i64 {
    let (mut a, mut b, mut u, mut v) = (x.rem_euclid(m), m, 1, 0);
    while b != 0 {
        (a, b, u, v) = (b, a % b, v, u - a / b * v);
    }
    u.rem_euclid(m)
}
pub fn mid(x: i64, m: i64) -> i64 {
    (x + m / 2).rem_euclid(m) - m / 2
}
/// c x over the integers, for a sparse c.
pub fn times(c: &[i64; 256], x: &[i64; 256]) -> [i64; 256] {
    let mut out = [0; 256];
    for e in (0..256).filter(|&e| c[e] != 0) {
        (0..256 - e).for_each(|j| out[e + j] += c[e] * x[j]);
        (256 - e..256).for_each(|j| out[e + j - 256] -= c[e] * x[j]);
    }
    out
}
/// The weight at x of the point of among the points, modulo p'.
pub fn weight(points: &[i64], of: i64, x: i64) -> i64 {
    let step = |w: i64, &m: &i64| w * (x - m).rem_euclid(P) % P * inverse(of - m, P) % P;
    points.iter().filter(|&&m| m != of).fold(1, step)
}
/// The factor of s1 in the share of the point i under the weight of a set, beside the shares at the known points: the
/// weight of i in the set over its weight among the known points and i, as a fraction in lowest terms.
pub fn fraction(set: &[i64], known: &[i64], i: i64) -> (i64, i64) {
    let (mut num, mut den) = (1, 1);
    set.iter()
        .filter(|&&j| j != i && !known.contains(&j))
        .for_each(|j| (num, den) = (num * j, den * (j - i)));
    known.iter().filter(|j| !set.contains(j)).for_each(|j| (num, den) = (num * (j - i), den * j));
    let g = gcd(num, den) * den.signum();
    (num / g, den / g)
}

/// The values o = y + (num / den) c' s1 modulo p', where y has the deviation dev.
#[derive(Clone)]
pub struct Reading {
    pub c: [i64; 256],
    pub a: (i64, i64),
    pub o: Vector,
    pub dev: f64,
}
impl Reading {
    /// c' s1 modulo den at a place, the next guess, and the logarithm of the ratio of their likelihoods.
    pub fn residue(&self, l: usize, r: usize) -> (i64, i64, f64) {
        let (den, step) = (self.a.1, P as f64 / self.a.1 as f64);
        let k = (self.o[l][r] as f64 / step).round();
        let off = self.o[l][r] as f64 - k * step;
        let of = |k: i64| (-k * P % den * inverse(self.a.0, den)).rem_euclid(den);
        let ratio = step * (step - 2. * off.abs()) / (2. * self.dev * self.dev);
        (of(k as i64), of(k as i64 + off.signum() as i64), ratio)
    }
}

/// The doubtful equations that a guess may change.
const DOUBT: usize = 14;
const WIDE: usize = 257 + DOUBT;
/// Guesses of polynomial l modulo a prime power d, with their costs: the solution of the 256 surest independent
/// equations, and those with one or two of the least sure ones changed.
fn guesses(all: &[Reading], l: usize, d: i64) -> Option<Vec<(f64, [i64; 256])>> {
    let of = |x: &Reading| (0..256).map(|r| (r, x.residue(l, r))).collect::<Vec<_>>();
    let with = all.iter().filter(|x| x.a.1 % d == 0);
    let mut eqs: Vec<_> = with.flat_map(|x| of(x).into_iter().map(move |e| (x, e.0, e.1))).collect();
    eqs.sort_by(|a, b| b.2.2.total_cmp(&a.2.2));
    let (mut rows, mut costs, m): (Vec<(usize, [u16; WIDE])>, _, _) = (Vec::new(), Vec::new(), d as u16);
    for (x, r, (first, next, ratio)) in eqs {
        let entry = |j: usize| if j <= r { x.c[r - j] } else { -x.c[256 + r - j] }.rem_euclid(d) as u16;
        let mut e: [u16; WIDE] = std::array::from_fn(|j| if j < 256 { entry(j) } else { 0 });
        e[256] = (first % d) as u16;
        let doubtful = rows.len() >= 256 - DOUBT;
        if doubtful {
            e[257 + costs.len()] = (next - first).rem_euclid(d) as u16;
        }
        for (at, row) in &rows {
            let f = (m - e[*at] % m) % m;
            e.iter_mut().zip(row).for_each(|(v, w)| *v = v.wrapping_add(f.wrapping_mul(*w)));
        }
        let Some(at) = (0..256).find(|&j| gcd(i64::from(e[j]), d) == 1) else { continue };
        let scale = inverse(i64::from(e[at]), d) as u16;
        rows.push((at, e.map(|v| v % m * scale % m)));
        costs.extend(doubtful.then_some(ratio));
        if rows.len() == 256 {
            break;
        }
    }
    if rows.len() < 256 {
        return None;
    }
    let mut s = vec![[0i64; 256]; 1 + DOUBT];
    for (at, row) in rows.iter().rev() {
        for (n, x) in s.iter_mut().enumerate() {
            let known: i64 = (0..256).filter(|j| j != at).map(|j| i64::from(row[j]) * x[j]).sum();
            x[*at] = (i64::from(row[256 + n]) - known).rem_euclid(d);
        }
    }
    let sum = |x: &[i64; 256], a: usize| std::array::from_fn(|j| (x[j] + s[1 + a][j]) % d);
    let mut out = vec![(0., s[0])];
    for a in 0..DOUBT {
        let one = sum(&s[0], a);
        out.push((costs[a], one));
        out.extend((0..a).map(|b| (costs[a] + costs[b], sum(&one, b))));
    }
    out.sort_by(|a, b| a.0.total_cmp(&b.0));
    Some(out)
}
/// The prime powers in a number.
fn powers(all: i64) -> Vec<i64> {
    let (mut out, mut m) = (Vec::new(), all);
    for p in 2..=all {
        let mut d = 1;
        while m % p == 0 {
            (m, d) = (m / p, d * p);
        }
        out.extend((d > 1).then_some(d));
    }
    out
}
/// The joint guesses modulo m, cheapest first.
fn joint(all: &[Reading], l: usize, m: i64) -> Option<impl Iterator<Item = [i64; 256]>> {
    let parts = powers(m);
    let lists = parts.iter().map(|&d| guesses(all, l, d)).collect::<Option<Vec<_>>>()?;
    let units: Vec<i64> = parts.iter().map(|d| m / d * inverse(m / d, *d)).collect();
    let mut order = vec![(0., Vec::new())];
    for list in &lists {
        let more = |(cost, at): &(f64, Vec<usize>)| {
            list.iter().enumerate().map(|(a, x)| (cost + x.0, [&at[..], &[a]].concat())).collect::<Vec<_>>()
        };
        order = order.iter().flat_map(more).collect();
        order.sort_by(|a, b| a.0.total_cmp(&b.0));
        order.truncate(4000);
    }
    let value =
        move |at: &[usize], j: usize| (0..at.len()).map(|a| lists[a][at[a]].1[j] * units[a]).sum::<i64>() % m;
    Some(order.into_iter().map(move |x| std::array::from_fn(|j| value(&x.1, j))))
}
impl Reading {
    /// Polynomial l of the reading, for the s' in s1 = r + m s'.
    fn given(&self, l: usize, r: &[i64; 256], m: i64) -> Reading {
        let (a, g) = (self.a.0.rem_euclid(P) * inverse(self.a.1, P) % P, gcd(m, self.a.1));
        let shift = times(&self.c, r);
        let o = vec![std::array::from_fn(|j| (self.o[l][j] - a * shift[j]).rem_euclid(P))];
        Reading { a: (self.a.0 * (m / g), self.a.1 / g), o, ..*self }
    }
    /// Whether the values lie as near to the multiples of p' / den as the noise lets them.
    fn sharp(&self) -> bool {
        let step = P as f64 / self.a.1 as f64;
        let off = |&v: &i64| (v as f64 - (v as f64 / step).round() * step).powi(2);
        let bound = (1.45 * self.dev * self.dev).min(0.83 * step * step / 12.);
        self.o[0].iter().map(off).sum::<f64>() < 256. * bound
    }
}
/// Polynomial l of s1, given that it is r modulo m. The readings whose denominator falls to cap or less give the next
/// residue. A guess must make the readings sharp that it brings under cap, and the last must be short.
fn lift(all: &[Reading], l: usize, r: [i64; 256], m: i64, cap: i64, dev: f64) -> Option<[i64; 256]> {
    let under = |m: i64| all.iter().filter(move |x| x.a.1 / gcd(m, x.a.1) <= cap);
    let now: Vec<Reading> = under(m).filter(|x| m % x.a.1 != 0).map(|x| x.given(l, &r, m)).collect();
    if now.is_empty() {
        let s = r.map(|v| mid(v, m));
        return (s.iter().map(|v| v * v).sum::<i64>() as f64 <= 256. * 1.7 * dev * dev).then_some(s);
    }
    let more = now.iter().fold(1, |m, x| lcm(m, x.a.1));
    let later: Vec<_> = under(m * more).filter(|x| x.a.1 / gcd(m, x.a.1) > cap).collect();
    let next = joint(&now, 0, more)?.map(|x| std::array::from_fn(|j| r[j] + m * x[j]));
    let fit = next.filter(|x| later.iter().all(|y| y.given(l, x, m * more).sharp()));
    fit.take(if later.is_empty() { 4000 } else { 20 }).find_map(|x| lift(all, l, x, m * more, cap, dev))
}
/// t1 2^13 - A s1, which is short just for the true s1.
fn rest(pk: &[u8], key: &PublicKey, s: &Vector) -> Vec<Poly> {
    let k = Set::MlDsa87.params().k;
    let (mut t1, mut w) = (vec![[0; 256]; k], vec![[0; 256]; k]);
    mldsa::encode::pk_decode(Set::MlDsa87, pk, &mut t1);
    key.a.times(&s.iter().map(|p| p.map(|v| from_signed(v as i32))).collect::<Vec<_>>(), &mut w);
    (0..k).map(|r| std::array::from_fn(|j| sub(t1[r][j] << 13, w[r][j]))).collect()
}
/// The vector, with up to three of the listed changes, that fits the public key.
fn fitted(pk: &[u8], s: Vector, changes: &[(usize, i64)]) -> Option<Vector> {
    let key = PublicKey::expand(Set::MlDsa87, pk)?;
    let with = |list: &[usize]| {
        let mut x = s.clone();
        list.iter().for_each(|&a| x.as_flattened_mut()[changes[a].0] += changes[a].1);
        x
    };
    let head = |x: &Vector| rest(pk, &key, x)[0];
    let base = head(&s);
    let moves: Vec<Poly> = (0..changes.len()).map(|a| head(&with(&[a]))).collect();
    let fits = |list: &[usize]| {
        let at = |j: usize| list.iter().fold(base[j], |v, &a| sub(v, sub(base[j], moves[a][j])));
        (0..256).all(|j| centre(at(j)).abs() < 1 << 13)
    };
    let n = changes.len();
    let lists = (0..=n).flat_map(|a| (a..=n).flat_map(move |b| (b..=n).map(move |c| [a, b, c])));
    let distinct = |x: [usize; 3]| (x[0] < x[1] || x[0] == n) && (x[1] < x[2] || x[1] == n);
    let lists = lists.filter(|&x| distinct(x)).map(|x| x.into_iter().filter(|&a| a < n).collect::<Vec<_>>());
    lists.filter(|x| fits(x)).map(|x| with(&x)).next()
}
/// The modulus that denominators reach, where each step multiplies it by cap at most.
pub fn reach(dens: &[i64], cap: i64) -> i64 {
    let mut m = 1;
    while let Some(d) = dens.iter().find(|&&d| (2..=cap).contains(&(d / gcd(m, d)))) {
        m = lcm(m, *d);
    }
    m
}
/// s1 from its residues, if the readings give a vector that fits the public key. dev is the deviation of the key,
/// which the class fixes.
pub fn by_residues(pk: &[u8], all: &[Reading], cap: i64, dev: f64) -> Option<Vector> {
    let m = reach(&all.iter().map(|x| x.a.1).collect::<Vec<_>>(), cap);
    let s = (0..all[0].o.len()).map(|l| lift(all, l, [0; 256], 1, cap, dev)).collect::<Option<Vector>>()?;
    let mut edge: Vec<_> = s.as_flattened().iter().enumerate().map(|(p, &v)| (p, -v.signum() * m)).collect();
    edge.sort_by_key(|x| -s.as_flattened()[x.0].abs());
    fitted(pk, s, &edge[..40])
}
/// s1 modulo the denominator of one reading.
pub fn modulo(x: &Reading) -> Option<Vector> {
    (0..x.o.len()).map(|l| joint(std::slice::from_ref(x), l, x.a.1)?.next()).collect()
}
/// The largest mean of cos(2 pi d o / p') for d up to 10, which is near zero for uniform values.
pub fn lean(x: &Reading) -> f64 {
    let all = x.o.as_flattened();
    let mean = |d: i64| all.iter().map(|v| (2. * PI * (d * v % P) as f64 / P as f64).cos()).sum::<f64>();
    (1..11).map(mean).fold(0., f64::max) / all.len() as f64
}
/// The fewest options, five at most, that reach the modulus need, with the least cap up to most.
pub fn plan(dens: &[i64], most: i64, need: i64) -> Option<Vec<usize>> {
    let fit: Vec<usize> = (0..dens.len()).filter(|&a| dens[a] > 1 && !dens[..a].contains(&dens[a])).collect();
    let pick = |x: u32| (0..fit.len()).filter(|a| x >> a & 1 == 1).map(|a| fit[a]).collect::<Vec<_>>();
    let of = |x: &[usize]| x.iter().map(|&a| dens[a]).collect::<Vec<_>>();
    let least = |x: &[usize]| (2..=most).find(|&cap| reach(&of(x), cap) >= need);
    (reach(dens, most) >= need).then_some(())?;
    (1..6).find_map(|size| {
        let all = (1..1u32 << fit.len()).filter(|x| x.count_ones() == size).map(pick);
        all.filter_map(|x| Some((least(&x)?, x))).min().map(|x| x.1)
    })
}

/// The values at the roots of X^256 + 1, or the way back.
fn transform(x: &[(f64, f64); 256], back: bool) -> [(f64, f64); 256] {
    let turn: Vec<_> = (0..512).map(|e| (PI * e as f64 / 256.).sin_cos()).collect();
    std::array::from_fn(|a| {
        let term = |b: usize| {
            let e = if back { 512 - (2 * b + 1) * a % 512 } else { (2 * a + 1) * b } % 512;
            let ((sin, cos), scale) = (turn[e], if back { 256. } else { 1. });
            ((x[b].0 * cos - x[b].1 * sin) / scale, (x[b].0 * sin + x[b].1 * cos) / scale)
        };
        (0..256).map(term).fold((0., 0.), |s, t| (s.0 + t.0, s.1 + t.1))
    })
}
/// The transpose of c times x.
pub fn along(c: &[i64; 256], x: &[f64; 256]) -> [f64; 256] {
    let mut out = [0.; 256];
    for e in (0..256).filter(|&e| c[e] != 0) {
        (0..256 - e).for_each(|j| out[j] += c[e] as f64 * x[e + j]);
        (256 - e..256).for_each(|j| out[j] -= c[e] as f64 * x[e + j - 256]);
    }
    out
}
/// A real estimate of s by least squares, from values y + a c' s modulo p' with one factor a of up to a few thousand.
/// Each pass lifts the values to the integers nearest to the last estimate.
pub fn estimate(all: &[Reading], a: f64, passes: usize) -> Vec<[f64; 256]> {
    let mut gram = [0.; 256];
    for x in all {
        gram.iter_mut().zip(along(&x.c, &x.c.map(|v| v as f64))).for_each(|(g, v)| *g += v);
    }
    let gram = transform(&gram.map(|v| (v, 0.)), false);
    let one = |l: usize| {
        let mut s = [0.; 256];
        for _ in 0..passes {
            let (fine, mut sum) = (s.map(|v: f64| (v * a).round() as i64), [0.; 256]);
            for x in all {
                let near = times(&x.c, &fine);
                let lift = std::array::from_fn(|j| (near[j] + mid(x.o[l][j] - near[j], P)) as f64);
                sum.iter_mut().zip(along(&x.c, &lift)).for_each(|(v, w)| *v += w);
            }
            let sum = transform(&sum.map(|v| (v, 0.)), false);
            let ratio = std::array::from_fn(|k| (sum[k].0 / gram[k].0 / a, sum[k].1 / gram[k].0 / a));
            s = transform(&ratio, true).map(|v| v.0);
        }
        s
    };
    (0..all[0].o.len()).map(one).collect()
}
/// The vector r + m s that fits the public key, for an s near the estimate.
pub fn nearest(pk: &[u8], real: &[[f64; 256]], r: &Vector, m: i64) -> Option<Vector> {
    let off = |p: usize| real.as_flattened()[p] - real.as_flattened()[p].round();
    let mut edge: Vec<_> = (0..256 * real.len()).map(|p| (p, m * off(p).signum() as i64)).collect();
    edge.sort_by(|x, y| off(y.0).abs().total_cmp(&off(x.0).abs()));
    let whole = |(x, r): (&[f64; 256], &[i64; 256])| std::array::from_fn(|j| r[j] + m * x[j].round() as i64);
    fitted(pk, real.iter().zip(r).map(whole).collect(), &edge[..40])
}
/// s1 modulo the reach m of the readings, by first guesses, and m.
pub fn residues(all: &[Reading], cap: i64) -> Option<(Vector, i64)> {
    let m = reach(&all.iter().map(|x| x.a.1).collect::<Vec<_>>(), cap);
    Some(((0..all[0].o.len()).map(|l| lift(all, l, [0; 256], 1, cap, 1e6)).collect::<Option<_>>()?, m))
}
/// For the mean of two responses, which holds (a - 1/2) c' s1: the values for the s' in s1 = r + m s'.
pub fn beside(x: &Reading, r: &Vector, m: i64) -> Reading {
    let one = |l: usize| {
        let (o, half) = (x.given(l, &r[l], m).o[0], times(&x.c, &r[l]));
        std::array::from_fn(|j| (o[j] + half[j] / 2).rem_euclid(P))
    };
    Reading { o: (0..r.len()).map(one).collect(), ..x.given(0, &r[0], m) }
}
/// The releases after which least squares reach an error of 0.125, for noise of deviation dev and the factor a.
pub fn needed(dev: f64, a: f64) -> f64 {
    (dev / a / 0.125).powi(2) / 59.
}
