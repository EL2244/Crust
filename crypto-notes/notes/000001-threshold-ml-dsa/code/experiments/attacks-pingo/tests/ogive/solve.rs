//! From values that dead places show of released nonces to the hidden piece.
use crate::group::Group;
use attacks_pingo::fit::{C, Roots, back, roots, roots_of};
use mldsa::{Poly, Q, ring};
use rayon::prelude::*;
use std::collections::HashMap;
use std::sync::Mutex;

/// The two parts of a vector.
pub type Long = [[i32; 256]; 11];

/// A released nonce: z = y + c s as the adversary forms it, and what earlier lists showed on other challenges.
pub struct Shown {
    pub z: Long,
    pub seen: Vec<([u16; 49], f64)>,
}

/// The places of the 49 terms of a challenge, with 256 added for a minus sign.
pub fn sparse(c: &[i32; 256]) -> [u16; 49] {
    let mut terms =
        (0..256u16).filter(|&i| c[usize::from(i)] != 0).map(|i| i + 256 * u16::from(c[usize::from(i)] < 0));
    std::array::from_fn(|_| terms.next().unwrap())
}

/// z, from the first part of the hidden response, the image of the hidden nonce and the public image of the piece.
pub fn whole(g: &Group, first: &[[i32; 256]; 5], image: &[Poly], c: &[i32; 256], t: &[Poly]) -> Long {
    let mut az = [[0; 256]; 6];
    g.a.times(&first.each_ref().map(ring::lifted), &mut az);
    std::array::from_fn(|l| {
        if l < 5 {
            return first[l];
        }
        let mut x = ring::multiply(&ring::lifted(c), &t[l - 5]);
        ring::add_assign(&mut x, &image[l - 5]);
        ring::sub_assign(&mut x, &az[l - 5]);
        ring::centred(&x)
    })
}

/// The linear map from s to the values wt(z, c s) / (32 V), for each nonce and challenge.
struct Design<'a> {
    shown: &'a [&'a Shown],
    /// z at the roots, times 1 / (32 V) in the first part and 1 / V in the second.
    z: Vec<[Roots; 11]>,
}

impl Design<'_> {
    /// For each nonce: the values on s, which `then` takes to residuals. It gives the sums of the residuals, and the
    /// transposed map on them.
    fn pass(&self, s: &[f64], then: impl Fn(usize, usize, f64) -> f64 + Sync) -> (Vec<f64>, Vec<f64>) {
        let s: Vec<Roots> = s.chunks(256).map(|p| roots(p.try_into().unwrap())).collect();
        let some = |(part, z): (usize, &[[Roots; 11]])| {
            let (mut sum, mut totals) = (vec![[C::default(); 128]; 11], Vec::new());
            for (j, z) in z.iter().enumerate().map(|(j, z)| (8 * part + j, z)) {
                let v = back(&std::array::from_fn(|k| {
                    (0..11).fold(C::default(), |a, l| a + z[l][k] * s[l][k].conj())
                }));
                let (both, mut g, mut total) = ([v, v.map(|x| -x)].concat(), [0.0; 512], 0.0);
                for (i, (c, _)) in self.shown[j].seen.iter().enumerate() {
                    let r = then(j, i, c.iter().map(|&p| both[usize::from(p)]).sum());
                    c.iter().for_each(|&p| g[usize::from(p)] += r);
                    total += r;
                }
                let g = roots(&std::array::from_fn(|i| g[i] - g[256 + i]));
                (0..11).for_each(|l| (0..128).for_each(|k| sum[l][k] += z[l][k] * g[k].conj()));
                totals.push(total);
            }
            (sum, totals)
        };
        let parts: Vec<_> = self.z.par_chunks(8).enumerate().map(some).collect();
        let add =
            |l: usize| back(&std::array::from_fn(|k| parts.iter().fold(C::default(), |a, p| a + p.0[l][k])));
        (parts.iter().flat_map(|p| p.1.clone()).collect(), (0..11).flat_map(add).collect())
    }

    /// The values on s.
    fn values(&self, s: &[f64]) -> Vec<Vec<f64>> {
        let out = Vec::from_iter(self.shown.iter().map(|x| Mutex::new(vec![0.0; x.seen.len()])));
        self.pass(s, |j, i, u| (out[j].lock().unwrap()[i] = u, 0.0).1);
        out.into_iter().map(|x| x.into_inner().unwrap()).collect()
    }

    /// One step of weighted least squares by conjugate gradients. x holds s and one constant for each class of nonces,
    /// target and weight give the working value and weight of each datum, and ridge weighs the prior on s.
    fn step(
        &self,
        class: &[usize],
        target: &[Vec<f64>],
        weight: &[Vec<f64>],
        ridge: f64,
        v: f64,
    ) -> Vec<f64> {
        let classes = class.iter().max().unwrap() + 1;
        let join = |(totals, mut grad): (Vec<f64>, Vec<f64>)| {
            grad.resize(2816 + classes, 0.0);
            totals.iter().zip(class).for_each(|(t, &a)| grad[2816 + a] += t);
            grad
        };
        let apply = |x: &[f64]| {
            let mut y = join(self.pass(&x[..2816], |j, i, u| weight[j][i] * (u + x[2816 + class[j]])));
            (0..2816).for_each(|i| y[i] += ridge * x[i]);
            y
        };
        let mass = join((weight.iter().map(|w| w.iter().sum()).collect(), Vec::new()));
        let all: f64 = mass.iter().sum();
        let size = |i: usize| match i {
            ..1280 => all * 49.0 / (32.0 * v) + ridge,
            1280..2816 => all * 49.0 / v + ridge,
            _ => mass[i],
        };
        let dot = |a: &[f64], b: &[f64]| a.iter().zip(b).map(|(x, y)| x * y).sum::<f64>();
        let mut r = join(self.pass(&[0.0; 2816], |j, i, _| weight[j][i] * target[j][i]));
        let scaled = |r: &[f64]| Vec::from_iter(r.iter().enumerate().map(|(i, x)| x / size(i)));
        let (mut x, mut p) = (vec![0.0; r.len()], scaled(&r));
        let mut old = dot(&r, &p);
        for _ in 0..40 {
            let y = apply(&p);
            let a = old / dot(&p, &y);
            (0..x.len()).for_each(|i| (x[i], r[i]) = (x[i] + a * p[i], r[i] - a * y[i]));
            let z = scaled(&r);
            let new = dot(&r, &z);
            (0..p.len()).for_each(|i| p[i] = z[i] + new / old * p[i]);
            old = new;
        }
        x
    }
}

fn design<'a>(shown: &'a [&'a Shown], v: f64) -> Design<'a> {
    let one = |x: &&Shown| {
        std::array::from_fn(|l| {
            roots_of(&x.z[l]).map(|r| r.times(if l < 5 { 1.0 / (32.0 * v) } else { 1.0 / v }))
        })
    };
    Design { shown, z: shown.par_iter().map(one).collect() }
}

/// The second part of the piece from counts in steps of ln 2 / 8, with one unknown constant for each nonce.
pub fn from_counts(shown: &[&Shown], v: f64) -> Vec<f64> {
    let step = std::f64::consts::LN_2 / 8.0;
    let target: Vec<Vec<f64>> = shown.iter().map(|x| x.seen.iter().map(|d| d.1 * step).collect()).collect();
    let weight: Vec<Vec<f64>> = shown.iter().map(|x| vec![1.0; x.seen.len()]).collect();
    let class = Vec::from_iter(0..shown.len());
    design(shown, v).step(&class, &target, &weight, step * step / 12.0 / (20.0 / 3.0), v)[1280..2816].to_vec()
}

/// The second part of the piece from flags that are 1 below one threshold, by a logistic fit. The scale is the one that
/// brings the values nearest to integers.
pub fn from_flags(shown: &[&Shown], v: f64) -> Vec<f64> {
    let (design, class, mut x) = (design(shown, v), vec![0; shown.len()], vec![0.0; 2817]);
    for _ in 0..10 {
        let (u, mut weight, mut target) = (design.values(&x[..2816]), Vec::new(), Vec::new());
        for (u, s) in u.iter().zip(shown) {
            let one = |(u, d): (&f64, &([u16; 49], f64))| {
                let (u, p) = (u + x[2816], 1.0 / (1.0 + (-u - x[2816]).exp()));
                let w = (p * (1.0 - p)).max(1e-6);
                (w, u + (d.1 - p) / w)
            };
            let (w, t): (Vec<f64>, Vec<f64>) = u.iter().zip(&s.seen).map(one).unzip();
            weight.push(w);
            target.push(t);
        }
        x = design.step(&class, &target, &weight, 1.0 / (200.0 * 200.0 * 20.0 / 3.0), v);
    }
    let unit = -attacks_pingo::fit::rms(x[1280..2816].iter().copied()) / (20.0f64 / 3.0).sqrt();
    let fit = |k: &f64| x[1280..2816].iter().map(|y| (std::f64::consts::TAU * y / k).cos()).sum::<f64>();
    let best = (0..200)
        .map(|i| unit * (0.9 + f64::from(i) / 1000.0))
        .max_by(|a, b| fit(a).total_cmp(&fit(b)))
        .unwrap();
    x[1280..2816].iter().map(|y| y / best).collect()
}

/// How well products of counts on one nonce follow the autocorrelation of the piece: the cosine, about the means, of
/// their values at the roots. The piece serves the judge alone, and z is not read.
pub fn autocorrelation(shown: &[&Shown], truth: &Long) -> f64 {
    let (mut seen, mut piece) = ([0.0; 128], [0.0; 128]);
    for x in shown {
        let (mean, mut g) = (x.seen.iter().map(|d| d.1).sum::<f64>() / x.seen.len() as f64, [0.0; 512]);
        x.seen.iter().for_each(|(c, n)| c.iter().for_each(|&p| g[usize::from(p)] += n - mean));
        let g = roots(&std::array::from_fn(|i| g[i] - g[256 + i]));
        (0..128).for_each(|k| seen[k] += g[k].norm2());
    }
    for (l, p) in truth.iter().enumerate() {
        let p = roots_of(p);
        (0..128).for_each(|k| piece[k] += p[k].norm2() * if l < 5 { 1.0 } else { 32.0 });
    }
    let centred = |x: [f64; 128]| x.map(|v| v - x.iter().sum::<f64>() / 128.0);
    attacks_pingo::fit::cosine(&centred(seen), &centred(piece))
}

/// The nearest values of a stock piece.
pub fn rounded(x: &[f64]) -> Vec<i32> {
    x.iter().map(|v| v.round().clamp(-4.0, 4.0) as i32).collect()
}

/// How many values of the second part an estimate has right. This is the judge's count.
pub fn right(x: &[f64], truth: &Long) -> usize {
    rounded(x).iter().zip(truth[5..].as_flattened()).filter(|(a, b)| a == b).count()
}

/// The first part of a stock piece, from its public image t and an estimate of its second part. The surest 1,280 values
/// fix it, and eight more find up to three among them that are off by one.
pub fn first_part(g: &Group, t: &[Poly], x: &[f64]) -> Option<[Poly; 5]> {
    const N: usize = 1280;
    let near = rounded(x);
    let doubt = |i: usize| (x[i].clamp(-4.0, 4.0) - f64::from(near[i])).abs();
    let mut order = Vec::from_iter(0..1536);
    order.sort_by(|&a, &b| doubt(a).total_cmp(&doubt(b)));
    let column = |l: usize| {
        let (mut unit, mut out) = ([[0; 256]; 5], [[0; 256]; 6]);
        unit[l][0] = 1;
        g.a.times(&unit, &mut out);
        out
    };
    let a = [0, 1, 2, 3, 4].map(column);
    let row = |&at: &usize| {
        let (k, i) = (at / 256, at % 256);
        let entry = |x: usize| {
            let (l, j) = (x / 256, x % 256);
            if i >= j { a[l][k][i - j] } else { ring::sub(0, a[l][k][256 + i - j]) }
        };
        Vec::from_iter((0..N).map(entry))
    };
    let mut b =
        Vec::from_iter(order.iter().map(|&at| ring::sub(t[at / 256][at % 256], ring::from_signed(near[at]))));
    let (mut m, checks): (Vec<_>, Vec<_>) =
        (order[..N].iter().map(row).collect(), order[N..N + 8].iter().map(row).collect());
    // m becomes L and U, with the inverses of the diagonal of U apart.
    let power =
        |x: u32| (0..23).rev().fold(1, |y, b| ring::mul(ring::mul(y, y), [1, x][(Q as usize - 2) >> b & 1]));
    let mut over = vec![0; N];
    for i in 0..N {
        let (done, rest) = m.split_at_mut(i + 1);
        let pivot = &done[i];
        over[i] = power(Some(pivot[i]).filter(|&p| p != 0)?);
        rest.par_iter_mut().for_each(|r| {
            r[i] = ring::mul(r[i], over[i]);
            let f = u64::from(Q - r[i]);
            let step =
                |(y, &p): (&mut u32, &u32)| *y = ((u64::from(*y) + f * u64::from(p)) % u64::from(Q)) as u32;
            r[i + 1..].iter_mut().zip(&pivot[i + 1..]).for_each(step);
        });
    }
    let less = |y: u32, terms: &mut dyn Iterator<Item = (u32, u32)>| {
        terms.fold(y, |y, (u, v)| ring::sub(y, ring::mul(u, v)))
    };
    // Each further row as a combination h of the surest rows, and what is left of its equation.
    let combine = |(r, mut h): (usize, Vec<u32>)| {
        (0..N).for_each(|i| h[i] = ring::mul(over[i], less(h[i], &mut (0..i).map(|j| (m[j][i], h[j])))));
        (0..N).rev().for_each(|i| h[i] = less(h[i], &mut (i + 1..N).map(|j| (m[j][i], h[j]))));
        (less(b[N + r], &mut h.iter().copied().zip(b[..N].iter().copied())), h)
    };
    let checks: Vec<(u32, Vec<u32>)> = checks.into_par_iter().enumerate().map(combine).collect();
    // A move is an error of 1 or -1 at one place. The last move is none.
    let moved = |r: usize, e: usize| match (e / 2, e % 2) {
        (N, _) => 0,
        (i, 0) => checks[r].1[i],
        (i, _) => ring::sub(0, checks[r].1[i]),
    };
    let table: HashMap<u32, usize> = (0..2 * N + 1).map(|e| (moved(0, e), e)).collect();
    let fits = |e: &[usize; 3]| {
        (0..8).all(|r| ring::centre(e.iter().fold(checks[r].0, |y, &e| ring::add(y, moved(r, e)))).abs() <= 1)
    };
    let third = |(e, f): (usize, usize)| {
        let left = ring::add(checks[0].0, ring::add(moved(0, e), moved(0, f)));
        [0, 1, Q - 1].iter().filter_map(|&d| Some([e, f, *table.get(&ring::sub(d, left))?])).find(fits)
    };
    let errors =
        (0..2 * N + 1).rev().flat_map(|e| (e..2 * N + 1).rev().map(move |f| (e, f))).find_map(third)?;
    for e in errors.into_iter().filter(|&e| e < 2 * N) {
        b[e / 2] = if e % 2 == 0 { ring::sub(b[e / 2], 1) } else { ring::add(b[e / 2], 1) };
    }
    (0..N).for_each(|i| b[i] = less(b[i], &mut (0..i).map(|j| (m[i][j], b[j]))));
    (0..N)
        .rev()
        .for_each(|i| b[i] = ring::mul(over[i], less(b[i], &mut (i + 1..N).map(|j| (m[i][j], b[j])))));
    let s: [Poly; 5] = std::array::from_fn(|l| b[256 * l..256 * (l + 1)].try_into().unwrap());
    s.iter().all(|p| ring::norm(p) <= 4).then_some(s)
}
