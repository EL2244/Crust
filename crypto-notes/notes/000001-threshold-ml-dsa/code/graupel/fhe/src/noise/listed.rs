//! The rules of the certificate against Lean's rules on claims. This file writes Lean's rules out on all 61,440
//! embeddings, with no allowance. After each step the crate's bound must cover Lean's claim, and barely.
use super::*;
use crate::bgv::Automorphism;
use crate::kernel::{entry, exponent};
use crate::plaintext::{DEGREE, row};
use crate::testing::Rng;
use std::array::from_fn;

type Map = [usize; 4];

/// The embedding that reads the image under h, where j reads the element itself.
fn after(j: usize, [e, a, b, c]: Map) -> usize {
    let r = j / ROW;
    row(r / 60 + a, r / 10 + b, r + c) * ROW + entry(exponent(j % ROW) * e % 512)
}

fn each<T>(f: impl Fn(usize) -> T) -> Vec<T> {
    (0..DEGREE).map(f).collect()
}

#[derive(Clone)]
struct Claim {
    a: Vec<Complex>,
    b: Vec<Complex>,
    g: Vec<f64>,
    e: Vec<f64>,
    f2: Vec<f64>,
    maps: Vec<Map>,
}

fn profile(maps: &[Map]) -> f64 {
    let (kb, inclusion, mut count) = (&KEY_BOUNDS, entry(1), vec![0; H]);
    for &h in maps {
        let at = after(inclusion, h);
        count[if at < H { at } else { after(at, [511, 2, 3, 5]) }] += 1;
    }
    let on_row = |l: usize, row: &[usize]| row.iter().filter(|&&c| l <= c).count() as f64 * kb.smax * kb.smax;
    let level = |l: usize| count.chunks(ROW).map(|row| on_row(l, row).min(kb.ex)).sum::<f64>().min(kb.etot);
    (1..=maps.len()).map(level).sum()
}

impl Claim {
    fn known(a: Vec<Complex>) -> Self {
        let (b, zero) = (vec![Complex::default(); DEGREE], vec![0.0; DEGREE]);
        Self { a, b, g: zero.clone(), e: zero.clone(), f2: zero, maps: vec![] }
    }

    fn add(&self, y: &Self) -> Self {
        Self {
            a: each(|j| self.a[j].add(y.a[j])),
            b: each(|j| self.b[j].add(y.b[j])),
            g: each(|j| self.g[j] + y.g[j]),
            e: each(|j| self.e[j] + y.e[j]),
            f2: each(|j| self.f2[j] + y.f2[j]),
            maps: [&self.maps[..], &y.maps].concat(),
        }
    }

    fn scale(&self, k: &[Complex]) -> Self {
        Self {
            a: each(|j| k[j].mul(self.a[j])),
            b: each(|j| k[j].mul(self.b[j])),
            g: each(|j| k[j].abs() * self.g[j]),
            e: each(|j| k[j].abs() * self.e[j]),
            f2: each(|j| k[j].abs().powi(2) * self.f2[j]),
            maps: self.maps.clone(),
        }
    }

    fn own(&self, j: usize) -> f64 {
        self.b[j].abs() + self.g[j]
    }

    fn mul(&self, y: &Self) -> Self {
        let (x, s) = (self, KEY_BOUNDS.smax);
        assert!(x.maps.is_empty() && y.maps.is_empty());
        let [p, q] = [x, y].map(|x| each(|j| x.a[j].abs()));
        Self {
            b: each(|j| x.a[j].mul(y.b[j]).add(y.a[j].mul(x.b[j]))),
            g: each(|j| {
                p[j] * y.g[j]
                    + q[j] * x.g[j]
                    + x.own(j) * s * y.own(j)
                    + x.e[j] * y.own(j)
                    + y.e[j] * x.own(j)
            }),
            e: each(|j| p[j] * y.e[j] + q[j] * x.e[j] + x.e[j] * y.e[j]),
            ..Self::known(each(|j| x.a[j].mul(y.a[j])))
        }
    }

    fn image(&self, h: Map) -> Self {
        let then = |m: &Map| [m[0] * h[0] % 512, m[1] + h[1], m[2] + h[2], m[3] + h[3]];
        Self {
            e: each(|j| self.e[after(j, h)]),
            f2: each(|j| self.own(after(j, h)).powi(2) + self.f2[after(j, h)]),
            maps: [h].into_iter().chain(self.maps.iter().map(then)).collect(),
            ..Self::known(each(|j| self.a[after(j, h)]))
        }
    }

    fn fold(&self) -> Self {
        let energy = profile(&self.maps);
        let e = each(|j| self.e[j] + (self.f2[j] * energy).sqrt());
        Self { e, f2: vec![0.0; DEGREE], maps: vec![], ..self.clone() }
    }

    fn down(&self, m: f64, pi: &[Complex], [t0, t1]: &[Vec<Complex>; 2], key: &[f64], sub: bool) -> Self {
        let y = self.scale(&vec![Complex::new(1.0 / m, 0.0); DEGREE]);
        Self {
            a: each(|j| y.a[j].sub(pi[j].mul(t0[j]))),
            b: each(|j| if sub { y.b[j] } else { y.b[j].sub(pi[j].mul(t1[j])) }),
            e: each(|j| {
                y.e[j] + pi[j].abs() * (key[j] + if sub { t1[j].abs() * KEY_BOUNDS.s2max } else { 0.0 })
            }),
            ..y
        }
    }

    /// The bounds on the norm of a read-out and on its coefficient 0, for the dual values l. An output has no
    /// foreign term, so Lean's terms on it vanish.
    fn read(&self, l: &[Complex]) -> [f64; 2] {
        assert!(self.maps.is_empty());
        let kb = &KEY_BOUNDS;
        let above =
            |f: &dyn Fn(usize) -> f64| -> [f64; ROW] { from_fn(|z| (0..ROWS).map(|r| f(r * ROW + z)).sum()) };
        let [re, im] = [above(&|j| l[j].mul(self.a[j]).re), above(&|j| l[j].mul(self.a[j]).im)];
        let rest = above(&|j| l[j].abs() * self.e[j]);
        let own =
            [above(&|j| l[j].abs() * self.own(j) * kb.smax), above(&|j| (l[j].abs() * self.own(j)).powi(2))];
        let rms = |f: [f64; ROW]| (f.iter().map(|x| x * x).sum::<f64>() / 256.0).sqrt();
        let (most, total) =
            (|f: [f64; ROW]| f.into_iter().fold(0.0, f64::max), |f: [f64; ROW]| f.iter().sum::<f64>());
        let norm = rms(from_fn(|z| re[z].hypot(im[z])))
            + rms(rest)
            + rms(own[0]).min((most(own[1]) * 2.0 * kb.etot / 256.0).sqrt());
        let first = total(re).hypot(total(im))
            + total(rest)
            + total(own[0]).min((total(own[1]) * 2.0 * kb.etot).sqrt());
        [norm, norm.min(first / 256.0)]
    }

    /// Lean's Covers, with the lists of maps compared by their length and energy, and no more than a small room.
    fn is_covered_by(&self, x: &NoiseBound) -> bool {
        let near =
            |small: f64, big: f64, size: f64| small <= big && big <= small + 1e-6 * (small + size + 10.0);
        let (count, found) =
            x.foreign.as_ref().map_or((0, 0.0), |f| (f.counts.iter().sum(), energy(&f.counts)));
        let at = |j: usize| {
            near(self.e[j] + x.a[j].sub(self.a[j]).abs(), x.e[j], self.a[j].abs())
                && near(self.g[j] + x.b[j].sub(self.b[j]).abs(), x.g[j], self.b[j].abs())
                && near(self.f2[j], x.foreign.as_ref().map_or(0.0, |f| f.squares[j]), 0.0)
        };
        count as usize == self.maps.len()
            && (found - profile(&self.maps)).abs() <= 1e-9 * found
            && (0..H).all(at)
    }
}

/// Values that single precision holds exactly, with conjugate values at conjugate embeddings.
fn values(r: &mut Rng) -> Vec<Complex> {
    let mut part = || r.below(1 << 12) as f64 / 64.0 - 32.0;
    let kept = Vec::from_iter((0..H).map(|_| Complex::new(part(), part())));
    each(|j| if j < H { kept[j] } else { kept[after(j, [511, 2, 3, 5])].conj() })
}

fn sizes(r: &mut Rng) -> Vec<f64> {
    values(r).iter().map(|x| x.abs()).collect()
}

fn input(r: &mut Rng) -> (Claim, NoiseBound) {
    let x = Claim { b: values(r), g: sizes(r), e: sizes(r), ..Claim::known(values(r)) };
    let ([a, b], [g, e]) =
        ([&x.a, &x.b].map(|v| Buffer::copied(&v[..H])), [&x.g, &x.e].map(|v| Buffer::copied(&v[..H])));
    (x, NoiseBound { a, b, g, e, foreign: None, sub: false })
}

/// The value of an element of Z[zeta_5] at each embedding.
fn five(t: Cyclotomic5) -> Vec<Complex> {
    let term = |j: usize, a: usize| Complex::root((1 << (j / ROW / 60 + a)) % 5, 5).scale(t[a] as f64);
    each(|j| (0..4).fold(Complex::default(), |sum, a| sum.add(term(j, a))))
}

/// Lean's lam: the dual element of the weights over 385 and pi^4.
fn lam(w: &[i64], pi4: &[Complex]) -> Vec<Complex> {
    let less_one = |r: usize, g: usize, k: usize| {
        Complex::root(r - (0..k).fold(1, |x, _| x * g % r), r).sub(Complex::new(1.0, 0.0))
    };
    let term = |o: usize, t: usize| {
        let axes = [(5, 2, o / 60 + t / 60), (7, 3, o / 10 % 6 + t / 10 % 6), (11, 2, o % 10 + t % 10)];
        axes.iter().fold(Complex::new(w[t] as f64, 0.0), |x, &(r, g, k)| x.mul(less_one(r, g, k)))
    };
    let rows =
        Vec::from_iter((0..ROWS).map(|o| (0..ROWS).fold(Complex::default(), |x, t| x.add(term(o, t)))));
    each(|j| rows[j / ROW].mul(pi4[j].conj()).scale(1.0 / (385.0 * pi4[j].abs().powi(2))))
}

#[test]
fn each_rule_covers_the_rule_of_lean() {
    let mut r = Rng(61);
    let ((x, cx), (y, cy), pi) = (input(&mut r), input(&mut r), five([-9, 16, -9, 16]));
    let pi4 = each(|j| pi[j].mul(pi[j]).mul(pi[j].mul(pi[j])));
    let rotated = |x: &NoiseBound, h: Map| {
        let (index, mut source): (Vec<usize>, _) = ((0..DEGREE).collect(), vec![0; DEGREE]);
        Automorphism::new(h).apply_to(&index, &mut source, 0);
        x.rotated(&kept_permutation(|j| source[j]))
    };
    let mut down = |x: &Claim, cx: NoiseBound, m: f64, e: u32, sub: bool| {
        let (tau, key) = ([values(&mut r), values(&mut r)], sizes(&mut r));
        let single = tau.each_ref().map(|t| (Single::exact(&t[..H]), 0.0));
        (
            x.down(m, if e == 1 { &pi } else { &pi4 }, &tau, &key, sub),
            cx.moddown(m, e, &single, Some(&key), sub),
        )
    };

    // An image with its division, then sums with scalars and with plaintexts, which join lists of maps.
    let maps = [[5, 0, 0, 0], [257, 2, 3, 5], [5, 0, 0, 0], [511, 2, 3, 5], [1, 0, 2, 7]];
    let (u, cu) = down(&x.image(maps[0]), rotated(&cx, maps[0]), 1.0, 1, false);
    assert!(u.is_covered_by(&cu), "image and division");
    let (mut v, mut cv) = (u.clone(), cu.clone());
    for h in maps {
        let (k, k0) = ([[3, -1, 0, 2], [-7, -7, -7, -7]], [1, 0, -5, 0]);
        let (w, cw) = down(&v.image(h), rotated(&cv, h), 1.0, 1, false);
        v = w.scale(&five(k[0])).add(&u.scale(&five(k[1]))).add(&Claim::known(five(k0)));
        // The allowances for the error of a public factor are left out, so that the room stays small.
        cv = NoiseBound::lincomb(&[&cw, &cu], &k.map(|k| (scalar(k).0, 0.0)), scalar(k0).0).seal();
        assert!(v.is_covered_by(&cv), "sum after {h:?}");
    }
    let plains = [values(&mut Rng(62)), values(&mut Rng(63))];
    let s = v.scale(&plains[0]).add(&y.scale(&plains[1]));
    let [p, q] = plains.map(|p| (p[..H].to_vec(), 0.0));
    let cs = NoiseBound::ptdot(&[&cv, &cy], &[&p, &q], |j| j).seal();
    assert!(s.is_covered_by(&cs), "sum with plaintexts");
    assert!(!s.fold().is_covered_by(&cs) && !s.image(maps[0]).is_covered_by(&cs), "control: another rule");

    // A product folds its factors and its rest. The switch to the opening key charges its rounding to e.
    let z = s.fold().mul(&y).add(&x.mul(&u.fold())).add(&v.fold());
    assert!(z.is_covered_by(&NoiseBound::mul_sum(&[(&cs, &cy), (&cx, &cu)], Some(&cv))), "product");
    let (t, ct) = down(&s, cs.clone(), 230_039_041.0, 4, false);
    assert!(t.is_covered_by(&ct), "division by a prime, with foreign terms");
    for sub in [false, true] {
        let (t, ct) = down(&s.fold(), cs.fold().into_owned(), 230_039_041.0, 4, sub);
        assert!(t.is_covered_by(&ct), "fold and division");
        let w = Vec::from_iter((0..ROWS as i64).map(|i| i * 7_919 % 1_001 - 500));
        let (due, with_errors) = (t.read(&lam(&w, &pi4)), dual(&w, 4));
        let found = ct.readout(&Vec::from_iter(with_errors.iter().map(|l| (l.0, 0.0))));
        let near = |k: usize| due[k] <= found[k] && found[k] <= due[k] * (1.0 + 1e-6);
        assert!(near(0) && near(1), "{due:?} {found:?}");
        let with = ct.readout(&with_errors);
        assert!(found[0] < with[0] && found[1] < with[1], "errors raise both bounds: {found:?} {with:?}");
        assert!(t.read(&lam(&w, &pi))[0] > found[0], "control: the dual values over pi alone");
    }
}
