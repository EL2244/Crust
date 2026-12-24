//! The model's steps in long arithmetic, beside the replay.
//!
//! The Lean model expands each call of the list into steps on ciphertexts, and gives each step a rule on
//! bounds. This file writes these steps and rules out again from their definitions. Digits and roundings are
//! exact centred integers in mixed radix, maps act on coefficients, and the rules run in double precision with
//! no allowance. It shares with the engine the transforms, the double-precision embedding and the short
//! elements for constants, which a test here evaluates at all slots. The steps read no secret, so all rows of
//! the table are uniform. One block meets no near tie and no worst case of rounding, so a missing allowance
//! for floating point shows only if the other allowances do not cover the errors of this block.
use super::*;
use crate::bgv::places;
use crate::kernel::{entry, exponent, invm, power_of_generator};
use crate::noise::{Complex, H, conjugate};
use crate::plaintext::{ROWS, row};
use std::array::from_fn;

mod tests;

/// The map (m, a, b, c) sends X to X^m, and zeta_5, zeta_7 and zeta_11 to their powers 2^a, 3^b and 2^c.
type Move = [usize; 4];
/// An element modulo a list of primes, with one limb of slots or of coefficients for each.
type Residues = Vec<Vec<u32>>;
type Pair = [Residues; 2];

/// pi on the basis zeta_5^(2^a).
const PI: [i64; 4] = [-9, 16, -9, 16];
const EX: f64 = 2_255_000.0;
const ETOT: f64 = 230_680_000.0;
const S2MAX: f64 = 902.5;
const ONE: f64 = 175.28;
const PRF: f64 = 9_380.0 * 284.2;
const DEALT: f64 = 42_200.0;

/// The parts of the rules that a control changes.
#[derive(Clone, Copy)]
struct Rules {
    smax: f64,
    /// A factor on the error of each key.
    error: f64,
    folds: bool,
}
const RULES: Rules = Rules { smax: 643.8, error: 1.0, folds: true };

fn product_of(on: &[usize], q: u64) -> u64 {
    product(on.iter().map(|&i| PRIMES[i]), q)
}

/// The centred integers with given residues, by their digits in mixed radix. A marked one stands for its value
/// less the product of the primes.
struct Centred {
    primes: Vec<u64>,
    values: Vec<([u32; 11], bool)>,
}

impl Centred {
    fn new(residues: &[Vec<u32>], on: &[usize]) -> Self {
        let primes = Vec::from_iter(on.iter().map(|&i| PRIMES[i]));
        let inverse = Vec::from_iter(
            primes
                .iter()
                .enumerate()
                .map(|(i, &p)| Vec::from_iter(primes[..i].iter().map(|&q| invm(q % p, p)))),
        );
        let value = |n: usize| {
            let mut v = [0u32; 11];
            for (i, &p) in primes.iter().enumerate() {
                let less = |x: u64, j: usize| (x + p - v[j] as u64 % p) * inverse[i][j] % p;
                v[i] = (0..i).fold(residues[i][n] as u64, less) as u32;
            }
            // Half of the product less one has the digits (p - 1)/2.
            let top = (0..primes.len()).rev().find(|&i| v[i] as u64 != primes[i] / 2);
            (v, top.is_some_and(|i| v[i] as u64 > primes[i] / 2))
        };
        let values = (0..DEGREE).into_par_iter().with_min_len(512).map(value).collect();
        Self { primes, values }
    }

    fn modulo(&self, q: u64) -> Vec<u32> {
        let weights = Vec::from_iter((0..=self.primes.len()).map(|i| product(self.primes[..i].to_vec(), q)));
        let (whole, weights) = weights.split_last().expect("a product");
        let residue = |(v, marked): &([u32; 11], bool)| {
            let sum: u64 = v.iter().zip(weights).map(|(&v, w)| v as u64 * w).sum();
            ((sum + if *marked { q - whole } else { 0 }) % q) as u32
        };
        self.values.iter().map(residue).collect()
    }

    /// The values over a divisor.
    fn over(&self, divisor: f64) -> Vec<f64> {
        let value = |(v, marked): &([u32; 11], bool)| {
            let digit =
                |i: usize| if *marked { self.primes[i] - 1 - v[i] as u64 } else { v[i] as u64 } as f64;
            let size = (0..self.primes.len()).rev().fold(0.0, |x, i| x * self.primes[i] as f64 + digit(i));
            if *marked { -(size + 1.0) / divisor } else { size / divisor }
        };
        self.values.iter().map(value).collect()
    }
}

/// The coefficients of the image under a map.
fn moved<T: Copy + Default>(x: &[T], [m, a, b, c]: Move, negate: impl Fn(T) -> T) -> Vec<T> {
    let mut out = vec![T::default(); DEGREE];
    for (n, &v) in x.iter().enumerate() {
        let (r, e) = (n / ROW, n % ROW * m % 512);
        out[row(r / 60 + a, r / 10 + b, r + c) * ROW + e % ROW] = if e < ROW { v } else { negate(v) };
    }
    out
}

/// The embedding that reads the image under a map, for embedding j.
fn after(j: usize, [m, a, b, c]: Move) -> usize {
    let r = j / ROW;
    row(r / 60 + a, r / 10 + b, r + c) * ROW + entry(exponent(j % ROW) * m)
}

/// The map k and then the map h.
fn then(k: Move, h: Move) -> Move {
    [k[0] * h[0] % 512, k[1] + h[1], k[2] + h[2], k[3] + h[3]]
}

fn power_of(h: Move, n: usize) -> Move {
    (0..n).fold([1, 0, 0, 0], |k, _| then(k, h))
}

/// The kept embedding among j and its conjugate.
fn kept(j: usize) -> usize {
    if j < H { j } else { conjugate(j) }
}

/// The value of an element of Z[zeta_5] at embedding j.
fn five_at(t: [i64; 4], j: usize) -> Complex {
    let term = |a: usize| Complex::root(power_of_generator(5, a + j / PART), 5).scale(t[a] as f64);
    (0..4).fold(Complex::default(), |sum, a| sum.add(term(a)))
}

/// pi^e at each class of embeddings. pi is real.
fn pi_at(e: u32) -> [f64; 4] {
    from_fn(|class| five_at(PI, class * PART).re.powi(e as i32))
}

/// A claim at one embedding.
#[derive(Clone, Copy, Default)]
struct At {
    a: Complex,
    b: Complex,
    g: f64,
    e: f64,
    f2: f64,
}

impl At {
    fn own(&self) -> f64 {
        self.b.abs() + self.g
    }

    fn scale(&self, k: Complex) -> At {
        let size = k.abs();
        At {
            a: k.mul(self.a),
            b: k.mul(self.b),
            g: size * self.g,
            e: size * self.e,
            f2: size * size * self.f2,
        }
    }

    fn add(&self, y: At) -> At {
        At { a: self.a.add(y.a), b: self.b.add(y.b), g: self.g + y.g, e: self.e + y.e, f2: self.f2 + y.f2 }
    }

    fn mul(&self, y: At, smax: f64) -> At {
        let (x, xa, ya) = (self, self.a.abs(), y.a.abs());
        At {
            a: x.a.mul(y.a),
            b: x.a.mul(y.b).add(y.a.mul(x.b)),
            g: xa * y.g + ya * x.g + x.own() * smax * y.own() + x.e * y.own() + y.e * x.own(),
            e: xa * y.e + ya * x.e + x.e * y.e,
            f2: 0.0,
        }
    }
}

/// A claim at the kept embeddings, with the maps that its foreign term reads.
#[derive(Clone)]
struct Claim {
    at: Vec<At>,
    ms: Vec<Move>,
}

fn each_kept<T: Send>(f: impl Fn(usize) -> T + Sync + Send) -> Vec<T> {
    (0..H).into_par_iter().with_min_len(512).map(f).collect()
}

/// The share of a stored bound that a claim needs. It is infinite where either value is undefined or the bound is
/// negative, since a maximum of shares would pass over such a value.
fn share(need: f64, have: f64) -> f64 {
    let share = if need == 0.0 { 0.0 } else { need / have };
    if share.is_nan() || have.is_nan() || have < 0.0 { f64::INFINITY } else { share }
}

impl Claim {
    fn known(a: impl Fn(usize) -> Complex + Sync + Send, e: impl Fn(usize) -> f64 + Sync + Send) -> Claim {
        Claim { at: each_kept(|j| At { a: a(j), e: e(j), ..At::default() }), ms: vec![] }
    }

    fn zero() -> Claim {
        Claim { at: vec![At::default(); H], ms: vec![] }
    }

    /// The claim at any embedding.
    fn read(&self, j: usize) -> At {
        let x = self.at[kept(j)];
        if j < H { x } else { At { a: x.a.conj(), b: x.b.conj(), ..x } }
    }

    fn image(&self, h: Move) -> Claim {
        let at = each_kept(|j| {
            let x = self.read(after(j, h));
            At { a: x.a, e: x.e, f2: x.own() * x.own() + x.f2, ..At::default() }
        });
        Claim { at, ms: [h].into_iter().chain(self.ms.iter().map(|&k| then(k, h))).collect() }
    }

    /// How often each kept embedding or its conjugate occurs among those that the maps read at embedding 0.
    fn counts(&self) -> Vec<u32> {
        let mut counts = vec![0; H];
        self.ms.iter().for_each(|&h| counts[kept(after(0, h))] += 1);
        counts
    }

    fn profile(&self, smax: f64) -> f64 {
        let counts = self.counts();
        let row =
            |row: &[u32], l: u32| (row.iter().filter(|&&c| l <= c).count() as f64 * smax * smax).min(EX);
        let level = |l: u32| counts.chunks(ROW).map(|r| row(r, l)).sum::<f64>().min(ETOT);
        (1..=counts.iter().copied().max().unwrap_or(0)).map(level).sum()
    }

    fn fold(&self, rules: Rules) -> Claim {
        if !rules.folds {
            return self.clone();
        }
        let profile = self.profile(rules.smax);
        let at =
            each_kept(|j| At { e: self.at[j].e + (self.at[j].f2 * profile).sqrt(), f2: 0.0, ..self.at[j] });
        Claim { at, ms: vec![] }
    }

    /// The claim that the engine stores, on the maps of the rule's claim, with the largest share of a stored
    /// bound that the rule's claim needs. The stored claim covers the rule's if this share is at most 1.
    fn covered(&self, stored: &NoiseBound) -> Result<(Claim, f64), String> {
        let (none, counts) = (vec![0.0; H], self.counts());
        let squares = match &stored.foreign {
            None if self.ms.is_empty() => &none[..],
            Some(foreign) if foreign.parts().1 == counts => foreign.parts().0,
            _ => return Err("other maps in the foreign term".into()),
        };
        let at = each_kept(|j| At {
            a: stored.a[j],
            b: stored.b[j],
            g: stored.g[j],
            e: stored.e[j],
            f2: squares[j],
        });
        let shares = each_kept(|j| {
            let (small, big) = (self.at[j], at[j]);
            share(small.e + big.a.sub(small.a).abs(), big.e)
                .max(share(small.g + big.b.sub(small.b).abs(), big.g))
                .max(share(small.f2, big.f2))
        });
        let worst = shares.into_iter().fold(0.0, f64::max);
        Ok((Claim { at, ms: self.ms.clone() }, worst))
    }

    /// The bounds on the norm and on coefficient 0 of a read-out whose dual values over pi^4 are l, by row.
    fn read_out(&self, l: &[Complex], smax: f64) -> [f64; 2] {
        let profile = self.profile(smax);
        let above = |f: &dyn Fn(Complex, At) -> f64| -> [f64; ROW] {
            from_fn(|i| (0..ROWS).map(|r| f(l[r], self.read(r * ROW + i))).sum())
        };
        let (re, im) = (above(&|l, x| l.mul(x.a).re), above(&|l, x| l.mul(x.a).im));
        let rest = above(&|l, x| l.abs() * x.e);
        let own_sum = above(&|l, x| l.abs() * x.own() * smax);
        let own_squares = above(&|l, x| (l.abs() * x.own()).powi(2));
        let far_sum = above(&|l, x| l.abs() * (x.f2 * profile).sqrt());
        let far_squares = above(&|l, x| l.abs().powi(2) * x.f2);
        let rms = |f: [f64; ROW]| (f.iter().map(|x| x * x).sum::<f64>() / 256.0).sqrt();
        let most = |f: [f64; ROW]| f.into_iter().fold(0.0, f64::max);
        let total = |f: [f64; ROW]| f.iter().sum::<f64>();
        let count = self.ms.len() as f64;
        let norm = rms(from_fn(|i| re[i].hypot(im[i])))
            + rms(rest)
            + rms(own_sum).min((most(own_squares) * (2.0 * ETOT) / 256.0).sqrt())
            + rms(far_sum).min((most(far_squares) * count * (2.0 * ETOT) / 256.0).sqrt());
        let first = total(re).hypot(total(im))
            + total(rest)
            + total(own_sum).min((total(own_squares) * (2.0 * ETOT)).sqrt())
            + total(far_sum).min((total(far_squares) * count * (2.0 * ETOT)).sqrt());
        [norm, (first / 256.0).min(norm)]
    }
}

/// A wire of the model: its pair by slot on the primes of its level and its special primes, its claim, and the
/// bound on the term of a key's errors.
#[derive(Clone)]
struct Wire {
    level: usize,
    special: usize,
    e: u32,
    sub: bool,
    c: Arc<Pair>,
    claim: Claim,
    key: Vec<f64>,
}

/// A switching key of the list, with its rows by slot.
struct Key<'a> {
    line: &'a KeyLine,
    error: f64,
    rows: Vec<Pair>,
}

/// A public factor: an element of Z[zeta_5], or any element by its slots and its embeddings.
enum Factor {
    Five([i64; 4]),
    Whole(Residues, Vec<Complex>),
}

impl Factor {
    fn at(&self, j: usize) -> Complex {
        match self {
            Factor::Five(t) => five_at(*t, j),
            Factor::Whole(_, values) => values[j],
        }
    }
}

struct Model<'a> {
    cx: &'a Context,
    rules: Rules,
    /// For each prime, the value of zeta_5^(2^a) on each part of the slots.
    zeta: Vec<[[u64; 4]; 4]>,
}

impl<'a> Model<'a> {
    fn new(cx: &'a Context) -> Self {
        let mut this = Self { cx, rules: RULES, zeta: vec![] };
        let all = places(LEVELS, 5);
        // The bases of Z[zeta_7] and Z[zeta_11] each sum to -1.
        let unit = |a: usize| Vec::from_iter((0..DEGREE).map(|n| (n / PART == a && n % ROW == 0) as i64));
        let slots: [Residues; 4] = from_fn(|a| this.whole(&unit(a), &all));
        let value = |i: usize, part: usize, a: usize| {
            let part = &slots[a][i][part * PART..][..PART];
            assert!(part.iter().all(|&x| x == part[0]));
            part[0] as u64
        };
        this.zeta = (0..all.len()).map(|i| from_fn(|part| from_fn(|a| value(i, part, a)))).collect();
        this
    }

    /// Slots from coefficients, which limb(i) gives modulo prime i.
    fn slots(&self, on: &[usize], limb: impl Fn(usize) -> Vec<u32> + Sync + Send) -> Residues {
        let transform = |&i: &usize| {
            let mut x = limb(i);
            self.cx.kernels[i].ntt(&mut x);
            x
        };
        on.par_iter().map(transform).collect()
    }

    fn whole(&self, x: &[i64], on: &[usize]) -> Residues {
        self.slots(on, |i| x.iter().map(|x| x.rem_euclid(PRIMES[i] as i64) as u32).collect())
    }

    fn coefficients(&self, x: &[Vec<u32>], on: &[usize]) -> Residues {
        let back = |(x, &i): (&Vec<u32>, &usize)| {
            let mut x = x.clone();
            self.cx.kernels[i].intt(&mut x, 1);
            x
        };
        x.par_iter().zip(on).map(back).collect()
    }

    /// The slots of the engine's words, which carry the factor 2^32 and may be centred.
    fn plain(&self, c: &Halves, on: &[usize]) -> Pair {
        let limb = |(x, &i): (&[u32], &usize)| {
            let (p, over) = (PRIMES[i], invm((1 << 32) % PRIMES[i], PRIMES[i]));
            Vec::from_iter(x.iter().map(|&x| ((x as i32 as i64 + p as i64) as u64 * over % p) as u32))
        };
        c.each_ref().map(|half| half.slices().into_par_iter().zip(on).map(limb).collect())
    }

    /// The values of t on the four parts of the slots of prime i.
    fn five(&self, t: [i64; 4], i: usize) -> [u64; 4] {
        let p = PRIMES[i];
        self.zeta[i].map(|z| (0..4).map(|a| t[a].rem_euclid(p as i64) as u64 * z[a] % p).sum::<u64>() % p)
    }

    /// x times pi^e, for e of either sign, and times k(i) on prime i.
    fn scaled(
        &self,
        x: &[Vec<u32>],
        on: &[usize],
        e: i32,
        k: impl Fn(usize) -> u64 + Sync + Send,
    ) -> Residues {
        let limb = |(x, &i): (&Vec<u32>, &usize)| {
            let p = PRIMES[i];
            let pi = self.five(PI, i).map(|pi| if e < 0 { invm(pi, p) } else { pi });
            let k = pi.map(|pi| powm(pi, e.unsigned_abs() as u64, p) * k(i) % p);
            Vec::from_iter(x.iter().enumerate().map(|(n, &x)| (x as u64 * k[n / PART] % p) as u32))
        };
        x.par_iter().zip(on).map(limb).collect()
    }

    /// The sum of products of limbs modulo prime i.
    fn dot(terms: &[(&[u32], &[u32])], i: usize) -> Vec<u32> {
        let mut sum = vec![0u64; DEGREE];
        for terms in terms.chunks(15) {
            for (x, y) in terms {
                sum.iter_mut().zip(x.iter().zip(*y)).for_each(|(s, (&x, &y))| *s += x as u64 * y as u64);
            }
            sum.iter_mut().for_each(|s| *s %= PRIMES[i]);
        }
        sum.into_iter().map(|s| s as u32).collect()
    }

    fn sum(&self, terms: &[(&Wire, &Factor)], k0: &Factor, level: usize) -> Wire {
        let (special, e, sub) = (terms[0].0.special, terms[0].0.e, terms[0].0.sub);
        assert!(terms.iter().all(|(x, _)| level <= x.level && (x.special, x.e, x.sub) == (special, e, sub)));
        let on = places(level, special);
        let slots = |k: &Factor, j: usize| match k {
            Factor::Five(t) => self.five(*t, on[j]).into_iter().flat_map(|x| vec![x as u32; PART]).collect(),
            Factor::Whole(slots, _) => slots[j].clone(),
        };
        // pi^e y is the product of the special primes and k0.
        let y = Vec::from_iter((0..on.len()).map(|j| slots(k0, j)));
        let y = self.scaled(&y, &on, -(e as i32), |i| product_of(&on[level..], PRIMES[i]));
        let one = vec![1; DEGREE];
        let limb = |j: usize| -> [Vec<u32>; 2] {
            let k = Vec::from_iter(terms.iter().map(|(_, k)| slots(k, j)));
            from_fn(|s| {
                let at = |x: &Wire| if j < level { j } else { x.level + j - level };
                let all = terms.iter().zip(&k).map(|((x, _), k)| (&k[..], &x.c[s][at(x)][..]));
                Self::dot(&Vec::from_iter(all.chain((s == 0).then_some((&one[..], &y[j][..])))), on[j])
            })
        };
        let limbs: Vec<_> = (0..on.len()).into_par_iter().map(limb).collect();
        let (c0, c1) = limbs.into_iter().map(|[c0, c1]| (c0, c1)).unzip();
        let at = each_kept(|j| {
            let start = At { a: k0.at(j), ..At::default() };
            terms.iter().rev().fold(start, |sum, (x, k)| x.claim.at[j].scale(k.at(j)).add(sum))
        });
        let ms = terms.iter().flat_map(|(x, _)| x.claim.ms.clone()).collect();
        let key = each_kept(|j| terms.iter().map(|(x, k)| k.at(j).abs() * x.key[j]).sum());
        Wire { level, special, e, sub, c: Arc::new([c0, c1]), claim: Claim { at, ms }, key }
    }

    /// The special primes times kept, plus the digits of f times the key's rows, and the bound on the term of
    /// the key's errors. f comes by coefficient.
    fn gathered(&self, key: &Key, special: usize, kept: &Pair, f: &Residues) -> (Pair, Vec<f64>) {
        let (level, line) = (f.len(), key.line);
        assert!(level <= line.level && special <= line.special);
        let (on, unused) = (places(level, special), &places(0, line.special)[special..]);
        let ends = line.starts[1..].iter().chain([&line.level]);
        let digit = |(&a, &b): (&usize, &usize)| {
            let over = |i: usize| invm(product_of(unused, PRIMES[i]), PRIMES[i]);
            let residues = |i: usize| f[i].iter().map(|&x| (x as u64 * over(i) % PRIMES[i]) as u32).collect();
            let digit = Vec::from_iter(a..b.min(level));
            Centred::new(&Vec::from_iter(digit.iter().map(|&i| residues(i))), &digit)
        };
        let digits = Vec::from_iter(line.starts.iter().zip(ends).filter(|(a, _)| **a < level).map(digit));
        let limb = |j: usize| -> [Vec<u32>; 2] {
            let (i, at) = (on[j], if j < level { j } else { line.level + j - level });
            let slots =
                Vec::from_iter(digits.iter().map(|d| self.slots(&[i], |_| d.modulo(PRIMES[i])).remove(0)));
            let times = vec![product_of(&on[level..], PRIMES[i]) as u32; DEGREE];
            from_fn(|s| {
                let keyed = slots.iter().zip(&key.rows).map(|(d, row)| (&d[..], &row[s][at][..]));
                Self::dot(&Vec::from_iter(keyed.chain(kept[s].get(j).map(|k| (&times[..], &k[..])))), i)
            })
        };
        let limbs: Vec<_> = (0..on.len()).into_par_iter().map(limb).collect();
        let (c0, c1) = limbs.into_iter().map(|[c0, c1]| (c0, c1)).unzip();
        let sizes: Vec<_> = digits.par_iter().map(|d| self.cx.embedding.embed(&d.over(1.0)).0).collect();
        let factor = ONE * key.error * self.rules.error * (digits.len() as f64).sqrt();
        ([c0, c1], each_kept(|j| sizes.iter().map(|d| d[j].abs().powi(2)).sum::<f64>().sqrt() * factor))
    }

    fn image(&self, x: &Wire, key: &Key, special: usize) -> Wire {
        assert!(x.special == 0 && !x.sub);
        let (on, map) = (places(x.level, 0), key.line.map.unwrap_or([1, 0, 0, 0]));
        let [c0, c1] = x.c.each_ref().map(|half| {
            let image =
                |(x, &i): (&Vec<u32>, &usize)| moved(x, map, |v| (PRIMES[i] as u32 - v) % PRIMES[i] as u32);
            Vec::from_iter(self.coefficients(half, &on).iter().zip(&on).map(image))
        });
        let (c, term) = self.gathered(key, special, &[self.slots(&on, |i| c0[i].clone()), vec![]], &c1);
        let sub = key.line.kind == 1;
        let claim = if sub { x.claim.clone() } else { x.claim.image(map) };
        Wire { level: x.level, special, e: x.e, sub, c: Arc::new(c), claim, key: term }
    }

    fn product(&self, pairs: &[(Wire, Wire)], key: &Key, level: usize, special: usize) -> Wire {
        let (on, e) = (places(level, 0), pairs[0].0.e);
        let flat = |x: &Wire| x.special == 0 && !x.sub && level <= x.level && x.e == e;
        assert!(key.line.kind == 0 && pairs.iter().all(|(x, y)| flat(x) && flat(y)));
        let term = |halves: &[(usize, usize)]| {
            let limb = |i: usize| {
                let all = pairs
                    .iter()
                    .flat_map(|(x, y)| halves.iter().map(|&(s, t)| (&x.c[s][i][..], &y.c[t][i][..])));
                Self::dot(&Vec::from_iter(all), i)
            };
            let sum: Residues = (0..level).into_par_iter().map(limb).collect();
            self.scaled(&sum, &on, e as i32, |_| 1)
        };
        let f = self.coefficients(&term(&[(1, 1)]), &on);
        let (c, key) = self.gathered(key, special, &[term(&[(0, 0)]), term(&[(0, 1), (1, 0)])], &f);
        let one = |sum: At, (x, y): &(Wire, Wire), j: usize| {
            x.claim.at[j].mul(y.claim.at[j], self.rules.smax).add(sum)
        };
        let at = each_kept(|j| pairs.iter().rev().fold(At::default(), |sum, pair| one(sum, pair, j)));
        Wire { level, special, e, sub: false, c: Arc::new(c), claim: Claim { at, ms: vec![] }, key }
    }

    fn extend(&self, x: &Wire, special: usize) -> Wire {
        let on = places(x.level, special);
        let c = x.c.each_ref().map(|half| {
            let mut out = self.scaled(half, &on[..x.level], 0, |i| product_of(&on[x.level..], PRIMES[i]));
            out.resize(on.len(), vec![0; DEGREE]);
            out
        });
        Wire { special, c: Arc::new(c), ..x.clone() }
    }

    /// The quotient by the primes at the positions top, and the embeddings of the dropped part over their product.
    fn divide(&self, c: &Pair, on: &[usize], top: Range<usize>) -> (Pair, [Vec<Complex>; 2]) {
        let rest = Vec::from_iter((0..on.len()).filter(|j| !top.contains(j)));
        let half = |c: &Residues| {
            let r = Centred::new(&self.coefficients(&c[top.clone()], &on[top.clone()]), &on[top.clone()]);
            let limb = |&j: &usize| {
                let p = PRIMES[on[j]];
                let (r, over) =
                    (self.slots(&[on[j]], |_| r.modulo(p)), invm(product_of(&on[top.clone()], p), p));
                Vec::from_iter(
                    c[j].iter().zip(&r[0]).map(|(&x, &r)| ((x as u64 + p - r as u64) * over % p) as u32),
                )
            };
            let out: Residues = rest.par_iter().map(limb).collect();
            (out, self.cx.embedding.embed(&r.over(crate::bgv::size(&on[top.clone()]))).0)
        };
        let ((c0, t0), (c1, t1)) = join(|| half(&c[0]), || half(&c[1]));
        ([c0, c1], [t0, t1])
    }

    fn down(&self, x: &Wire, d: usize) -> Wire {
        let (on, low, pi) = (places(x.level, x.special), x.level - d, pi_at(x.e));
        let (c, [t0, t1]) = self.divide(&x.c, &on, low..on.len());
        let (m, top) = (crate::bgv::size(&on[low..x.level]), crate::bgv::size(&on[low..]));
        let at = each_kept(|j| {
            let (y, pi) = (x.claim.at[j].scale(Complex::new(1.0 / m, 0.0)), pi[j / PART]);
            let b = if x.sub { y.b } else { y.b.sub(t1[j].scale(pi)) };
            let opening = if x.sub { t1[j].abs() * S2MAX } else { 0.0 };
            At { a: y.a.sub(t0[j].scale(pi)), b, e: y.e + pi.abs() * (x.key[j] / top + opening), ..y }
        });
        let claim = Claim { at, ms: x.claim.ms.clone() };
        Wire { level: low, special: 0, c: Arc::new(c), claim, key: vec![0.0; H], ..*x }
    }

    fn fold(&self, x: &Wire) -> Wire {
        Wire { claim: x.claim.fold(self.rules), ..x.clone() }
    }

    fn raise(&self, x: &Wire) -> Wire {
        let pi = pi_at(3);
        let at = each_kept(|j| x.claim.at[j].scale(Complex::new(pi[j / PART], 0.0)));
        Wire { e: x.e + 3, claim: Claim { at, ms: x.claim.ms.clone() }, ..x.clone() }
    }

    fn widen(&self, x: &Wire) -> Wire {
        let c = x.c.each_ref().map(|half| self.scaled(half, &places(x.level, 0), -3, |_| 1));
        Wire { e: x.e + 3, c: Arc::new(c), ..x.clone() }
    }
}

/// A settled wire with this pair and claim.
fn settled(c: Pair, e: u32, claim: Claim) -> Wire {
    Wire { level: c[0].len(), special: 0, e, sub: false, c: Arc::new(c), claim, key: vec![0.0; H] }
}
