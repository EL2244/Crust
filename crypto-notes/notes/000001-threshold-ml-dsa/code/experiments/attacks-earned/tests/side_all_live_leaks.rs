//! The all-live signer: what responses without masks and bytes that some parties repeat show of a piece.
//! Honest parties run the crate on a message that they approve, and estimates use
//! messages, the keys of cheaters and the stated leak, except in the play that is named a model. The judge compares the
//! estimates with the dealt pieces, and forms the figures that are named a rule or a limit.
//! results/side-all-live-leaks.txt holds the lines of all plays but the first.
#[allow(dead_code)]
#[path = "common/side_all_live.rs"]
mod common;

use all_live::{Pieces, Row};
use attacks_earned::{compare, report, source};
use common::*;
use mldsa::{Poly, Q, SignedPoly, ring};
use num_bigint::BigInt;
use std::ops::{Add, Div, Mul, Sub};

type Real = [f64; 256];

#[derive(Clone, Copy, Default)]
struct C(f64, f64);
impl Add for C {
    type Output = C;
    fn add(self, b: C) -> C {
        C(self.0 + b.0, self.1 + b.1)
    }
}
impl Sub for C {
    type Output = C;
    fn sub(self, b: C) -> C {
        C(self.0 - b.0, self.1 - b.1)
    }
}
impl Mul for C {
    type Output = C;
    fn mul(self, b: C) -> C {
        C(self.0 * b.0 - self.1 * b.1, self.0 * b.1 + self.1 * b.0)
    }
}
impl Div for C {
    type Output = C;
    fn div(self, b: C) -> C {
        (self * b.bar()).by(1.0 / (b.0 * b.0 + b.1 * b.1))
    }
}
impl C {
    fn bar(self) -> C {
        C(self.0, -self.1)
    }
    fn by(self, x: f64) -> C {
        C(self.0 * x, self.1 * x)
    }
}

fn root(e: usize) -> C {
    static ALL: std::sync::LazyLock<Vec<C>> = std::sync::LazyLock::new(|| {
        (0..512).map(|e| f64::from(e) * std::f64::consts::PI / 256.0).map(|a| C(a.cos(), a.sin())).collect()
    });
    ALL[e % 512]
}

/// The values at 128 roots of X^256 + 1, one of each conjugate pair, and back.
fn values(x: &Real) -> Vec<C> {
    (0..128).map(|k| (0..256).fold(C::default(), |r, j| r + root((2 * k + 1) * j).by(x[j]))).collect()
}
fn terms(v: &[C]) -> Real {
    std::array::from_fn(|j| (0..128).map(|k| (v[k] * root((2 * k + 1) * j).bar()).0).sum::<f64>() / 128.0)
}
fn real(x: &Poly) -> Real {
    x.map(|v| f64::from(ring::centre(v)))
}
fn rms(a: &[Real], b: &[Real]) -> f64 {
    let all = a.as_flattened().iter().zip(b.as_flattened());
    (all.map(|(x, y)| (x - y).powi(2)).sum::<f64>() / (256 * a.len()) as f64).sqrt()
}
fn dot(a: &[Real], b: &[Real]) -> f64 {
    a.as_flattened().iter().zip(b.as_flattened()).map(|(x, y)| x * y).sum()
}
fn correlation(a: &[Real], b: &[Real]) -> f64 {
    dot(a, b) / (dot(a, a) * dot(b, b)).sqrt()
}

/// The product modulo X^n + 1.
fn product(a: &[BigInt], b: &[BigInt]) -> Vec<BigInt> {
    let (n, zero) = (a.len(), BigInt::from(0));
    let mut out = vec![zero.clone(); n];
    for i in (0..n).filter(|&i| a[i] != zero) {
        for j in 0..n {
            if i + j < n { out[i + j] += &a[i] * &b[j] } else { out[i + j - n] -= &a[i] * &b[j] }
        }
    }
    out
}

/// a and the norm r with a f = r.
fn adjoint(f: &[BigInt]) -> (Vec<BigInt>, BigInt) {
    if f.len() == 1 {
        return (vec![1.into()], f[0].clone());
    }
    let other: Vec<BigInt> =
        f.iter().enumerate().map(|(i, x)| if i % 2 == 1 { -x } else { x.clone() }).collect();
    let (a, r) = adjoint(&product(f, &other).into_iter().step_by(2).collect::<Vec<_>>());
    (product(&other, &a.into_iter().flat_map(|x| [x, 0.into()]).collect::<Vec<_>>()), r)
}

/// The u behind pairs (c, o) with o = c u + e modulo q and short e. Cross terms c_1 o_j - c_j o_1 do not wrap, so least
/// squares gives e_1 / c_1 over the reals. Two challenges of coprime norms give its class modulo the integers.
fn behind(seen: &[(Poly, Vec<Poly>)]) -> Vec<Poly> {
    let big = |x: &Poly| ring::centred(x).iter().map(|&v| BigInt::from(v)).collect::<Vec<_>>();
    let modulo = |x: &BigInt, m: &BigInt| (x % m + m) % m;
    let (c, o) = &seen[0];
    let ((a, r), (b, s), q) = (adjoint(&big(c)), adjoint(&big(&seen[1].0)), BigInt::from(Q));
    let (g, over) = (s.modinv(&r).unwrap(), r.modinv(&q).unwrap());
    let g: Vec<BigInt> = product(&a, &b).iter().map(|x| modulo(&(x * &g), &r)).collect();
    let cross: Vec<Vec<Poly>> = seen.iter().map(|(d, p)| less(&times(c, p), &times(d, o))).collect();
    let spectra: Vec<Vec<C>> = seen.iter().map(|x| values(&real(&x.0))).collect();
    let weight = |k: usize| spectra.iter().fold(C::default(), |r, x| r + x[k] * x[k].bar()) * spectra[0][k];
    let first = times(&attacks_earned::algebra::inverse(c).unwrap(), o);
    let one = |l: usize| {
        let add = |r: Vec<C>, (x, d): (&Vec<C>, &Vec<Poly>)| {
            let d = values(&real(&d[l]));
            (0..128).map(|k| r[k] - x[k].bar() * d[k]).collect()
        };
        let top = spectra.iter().zip(&cross).fold(vec![C::default(); 128], add);
        let eta = terms(&(0..128).map(|k| top[k] / weight(k)).collect::<Vec<_>>());
        let rest: Vec<BigInt> = product(&big(&cross[1][l]), &g).iter().map(|x| modulo(x, &r)).collect();
        std::array::from_fn(|i| {
            let part = u64::try_from((&rest[i] << 40) / &r).unwrap() as f64 / (1u64 << 40) as f64;
            let whole = ring::add(first[l][i], u32::try_from(&rest[i] * &over % &q).unwrap());
            ring::sub(whole, ring::reduce_signed((part + eta[i]).round() as i64))
        })
    };
    (0..o.len()).map(one).collect()
}

/// A coordinator leads sessions with party 1 alone and has read its pair keys, or all but one. A bare response z and
/// the opened cells w give A z - w, which is c times the image of the piece under the second part of the nonce. So the
/// image shows up to an error that falls with the root of the number of responses.
#[test]
fn bare_responses_show_the_image_of_a_piece() {
    let d = Dealt::new(Pieces::Narrow, 5, 9, "image");
    let (p, own, mut hosts) = (Public::read(&d.record), d.share(1), d.hosts([1], b"m"));
    let image = sum([&p.image(&own.one()), &own.two()]);
    let (mut all, mut lacking) = (vec![], vec![]);
    for number in 0..40 {
        let run = Run::flagged(&p, &mut hosts, b"m", source("call", 0, number), number, None).unwrap();
        let list: Vec<usize> = run.accepted().into_iter().take(2).collect();
        for (&k, z) in list.iter().zip(run.respond(&mut hosts, &list).unwrap()) {
            let pair = |from: usize| {
                let leaked: Vec<_> = (from..=9).map(|j| (j, own.key(j))).collect();
                let bare = run.unmasked(&p, 1, k, &z[0], &leaked);
                (*run.c(k), less(&p.image(&bare), &run.cells[0][6 * k..6 * k + 6]))
            };
            all.push(pair(2));
            lacking.push(pair(3));
        }
    }
    let error =
        |seen: &[_]| rms(&less(&behind(seen), &image).iter().map(real).collect::<Vec<_>>(), &[[0.0; 256]; 6]);
    for (m, expected) in [(4, [643, 621]), (16, [283, 278]), (64, [135, 136])] {
        let rule = ((p.variance + p.cell()) / 49.0 / (m - 1) as f64).sqrt();
        let case = format!("pair keys of one party read, narrow 5 of 9, {m} responses");
        report(
            format!(
                "{case}: error of the image {:.0}, rule {rule:.0}, with one key unread {:.1} million",
                error(&all[..m]),
                error(&lacking[..m]) / 1e6
            ),
            &format!(
                "{case}: error of the image {}, rule {}, with one key unread 2.4 million",
                expected[0], expected[1]
            ),
        );
    }
}

/// Sums over the sessions, for one attempt.
#[derive(Clone)]
struct Tally {
    /// Releases: their number, and the sums of c, of c* c, of the eleven polynomials u and of c* u.
    count: f64,
    c: Real,
    cc: Real,
    u: [Real; 11],
    cu: [Real; 11],
    /// Attempts with a pick: their number, the sums of c and of c* c and, for each honest party, its set bits and their
    /// sum of c.
    picked: f64,
    all: Real,
    spread: Real,
    set: Vec<(f64, Real)>,
}

fn grow(a: &mut Real, b: &Real) {
    a.iter_mut().zip(b).for_each(|(x, y)| *x += y);
}

/// c* x over the integers.
fn starred(c: &Poly, x: &Poly) -> Real {
    let star: Poly = std::array::from_fn(|i| if i == 0 { c[0] } else { ring::sub(0, c[256 - i]) });
    ring::challenge_times(&star, &ring::centred(x)).map(f64::from)
}

impl Tally {
    fn new(honest: usize) -> Tally {
        let (zero, set) = ([0.0; 256], vec![(0.0, [0.0; 256]); honest]);
        Tally {
            count: 0.0,
            c: zero,
            cc: zero,
            u: [zero; 11],
            cu: [zero; 11],
            picked: 0.0,
            all: zero,
            spread: zero,
            set,
        }
    }
    fn release(&mut self, c: &Poly, u: &[Poly]) {
        let by = |x: &Poly| starred(c, x);
        self.count += 1.0;
        grow(&mut self.c, &real(c));
        grow(&mut self.cc, &by(c));
        for l in 0..11 {
            grow(&mut self.u[l], &real(&u[l]));
            grow(&mut self.cu[l], &by(&u[l]));
        }
    }
    fn join(&mut self, b: &Tally) {
        (self.count, self.picked) = (self.count + b.count, self.picked + b.picked);
        for (x, y) in [
            (&mut self.c, &b.c),
            (&mut self.cc, &b.cc),
            (&mut self.all, &b.all),
            (&mut self.spread, &b.spread),
        ] {
            grow(x, y);
        }
        self.u.iter_mut().zip(&b.u).chain(self.cu.iter_mut().zip(&b.cu)).for_each(|(x, y)| grow(x, y));
        self.set.iter_mut().zip(&b.set).for_each(|(x, y)| (x.0 += y.0, grow(&mut x.1, &y.1)).0);
    }
}

/// Sessions of T - 1 cheaters with the honest parties 1 to h, of which the first repeat their bytes. A release shows
/// the first part of the sum of y + c x over the honest parties and, by c t - A z + w, its second part up to the cells.
fn sessions(d: &Dealt, h: usize, repeating: usize, numbers: std::ops::Range<u64>) -> Vec<Tally> {
    let (p, mut hosts) = (Public::read(&d.record), d.hosts(1..=h, b"m"));
    let cheats: Vec<_> = (h + 1..=p.n).map(|j| (j, d.share(j))).collect();
    let t = cheats.iter().fold(p.t.clone(), |t, x| less(&t, &sum([&p.image(&x.1.one()), &x.1.two()])));
    let mut out = vec![Tally::new(h); p.attempts];
    hosts[..repeating].iter_mut().for_each(|x| x.bytes = Bytes::Repeated);
    for number in numbers {
        hosts.iter_mut().for_each(|x| (x.drop_states(), x.draw = number).0);
        let run = Run::flagged(&p, &mut hosts, b"m", [7; 32], number, None).unwrap();
        for k in (0..p.attempts).filter(|&k| run.picks[k].is_some()) {
            let c = real(run.c(k));
            out[k].picked += 1.0;
            grow(&mut out[k].all, &c);
            grow(&mut out[k].spread, &starred(run.c(k), run.c(k)));
            for m in (0..h).filter(|&m| run.bits[m][k]) {
                out[k].set[m].0 += 1.0;
                grow(&mut out[k].set[m].1, &c);
            }
        }
        // Two of the accepted attempts, in turn over all attempts.
        let mut list = run.accepted();
        list.sort_by_key(|&k| (k + 2 * number as usize) % p.attempts);
        list.truncate(2);
        list.sort();
        for x in released(&p, &run, &mut hosts, &list, &cheats) {
            let second = less(&sum([&times(&x.c, &t), &x.w]), &p.image(&x.z));
            out[x.k].release(&x.c, &[x.z, second].concat());
        }
    }
    out
}

/// The tallies after each listed number of sessions, on four threads.
fn gathered(d: &Dealt, h: usize, repeating: usize, sizes: &[u64]) -> Vec<Vec<Tally>> {
    let (mut out, mut from): (Vec<Vec<Tally>>, u64) = (vec![], 0);
    for &to in sizes {
        let step = (to - from) / 4;
        let parts: Vec<Vec<Tally>> = std::thread::scope(|s| {
            let run =
                |m: u64| s.spawn(move || sessions(d, h, repeating, from + m * step..from + (m + 1) * step));
            (0..4).map(run).collect::<Vec<_>>().into_iter().map(|x| x.join().unwrap()).collect()
        });
        let join =
            |mut a: Vec<Tally>, b: &Vec<Tally>| (a.iter_mut().zip(b).for_each(|(x, y)| x.join(y)), a).1;
        out.push(parts[1..].iter().chain(out.last()).fold(parts[0].clone(), join));
        from = to;
    }
    out
}

/// Least squares of u on c, with a constant for each attempt.
fn averaged(all: &[Tally]) -> Vec<Real> {
    let (mut top, mut low) = (vec![vec![C::default(); 128]; 11], vec![C::default(); 128]);
    for x in all.iter().filter(|x| x.count > 0.0) {
        let (c, cc) = (values(&x.c), values(&x.cc));
        (0..128).for_each(|k| low[k] = low[k] + cc[k] - (c[k].bar() * c[k]).by(1.0 / x.count));
        for l in 0..11 {
            let (u, cu) = (values(&x.u[l]), values(&x.cu[l]));
            (0..128).for_each(|k| top[l][k] = top[l][k] + cu[k] - (c[k].bar() * u[k]).by(1.0 / x.count));
        }
    }
    top.iter().map(|t| terms(&(0..128).map(|k| t[k] / low[k]).collect::<Vec<_>>())).collect()
}

/// For each attempt, the estimate from the bits of the party at place m + 1 of the polynomial a with wt(y, c x) = <c, a>.
/// A bit is set with chance near p (1 - <c, a> / 32 V). The mean of c* c over all picks gives the spread of the challenges.
fn from_bits(all: &[Tally], m: usize, z: f64) -> Vec<Real> {
    let (mut spread, picked) = ([0.0; 256], all.iter().map(|x| x.picked).sum::<f64>());
    all.iter().for_each(|x| grow(&mut spread, &x.spread));
    let spread = values(&spread);
    let one = |x: &Tally| {
        let rate = x.set[m].0 / x.picked;
        let lean = values(&std::array::from_fn(|i| rate * x.all[i] - x.set[m].1[i]));
        let scale = z * 256.0 * picked / (rate * x.picked);
        terms(&(0..128).map(|k| lean[k].by(scale / spread[k].0)).collect::<Vec<_>>())
    };
    all.iter().map(one).collect()
}

const WEIGHT: [f64; 11] = [1.0, 1.0, 1.0, 1.0, 1.0, 32.0, 32.0, 32.0, 32.0, 32.0, 32.0];

/// The x with a_k = sum of weight y_k x* over the eleven polynomials, by least squares at each root. It gives x times
/// the root of its weight, so that all eleven polynomials have errors of one size.
fn from_products(y: &[Vec<Real>], a: &[Real]) -> Vec<Real> {
    let row = |(y, a): (&Vec<Real>, &Real)| -> Vec<Vec<C>> {
        (0..11).map(|l| values(&y[l].map(|v| v * WEIGHT[l].sqrt()))).chain([values(a)]).collect()
    };
    let (rows, mut out): (Vec<_>, _) =
        (y.iter().zip(a).map(row).collect(), vec![vec![C::default(); 128]; 11]);
    for at in 0..128 {
        let entry = |i: usize, j: usize| rows.iter().fold(C::default(), |r, x| r + x[i][at].bar() * x[j][at]);
        let mut m: Vec<Vec<C>> = (0..11).map(|i| (0..12).map(|j| entry(i, j)).collect()).collect();
        for j in 0..11 {
            let pivot = m[j].clone();
            for i in (0..11).filter(|&i| i != j) {
                let f = m[i][j] / pivot[j];
                (0..12).for_each(|s| m[i][s] = m[i][s] - f * pivot[s]);
            }
        }
        (0..11).for_each(|l| out[l][at] = (m[l][11] / m[l][l]).bar());
    }
    out.iter().map(|v| terms(v)).collect()
}

fn pieces(d: &Dealt, places: impl Iterator<Item = usize>) -> Vec<Real> {
    let mut out = vec![[0.0; 256]; 11];
    places.for_each(|i| out.iter_mut().zip(d.share(i).piece()).for_each(|(a, b)| grow(a, &b.map(f64::from))));
    out
}

fn weighed(x: &[Real]) -> Vec<Real> {
    (0..11).map(|l| x[l].map(|v| v * WEIGHT[l].sqrt())).collect()
}

/// The nonces that party i draws from the bytes that repeat, for the judge.
fn nonces(d: &Dealt, p: &Public, i: usize) -> Vec<Vec<SignedPoly>> {
    let token = h("token", &[&p.gid, &le(i), d.share(i).key(i), &Host::repeated(i)], 64);
    let shape = gauss::Shape::new((32 * p.variance as u64, 1), (p.variance as u64, 1), 5, 6);
    let one = |k| {
        let bytes = h("nonce", &[&token, &le(k)], 136 * shape.blocks());
        let blocks: Vec<[u8; 136]> = bytes.chunks(136).map(|b| b.try_into().unwrap()).collect();
        let (mut first, mut second) = (vec![[0; 256]; 5], vec![[0; 256]; 6]);
        assert!(shape.sample(&blocks, &mut first, &mut second));
        [first, second].concat()
    };
    (0..p.attempts).map(one).collect()
}

/// The a of from_bits, from the true nonce and piece.
fn true_product(y: &[SignedPoly], x: &[Real]) -> Real {
    let term = |l: usize| {
        values(&y[l].map(f64::from))
            .into_iter()
            .zip(values(&x[l]))
            .map(move |(a, b)| (a * b.bar()).by(WEIGHT[l]))
    };
    terms(
        &(0..11)
            .fold(vec![C::default(); 128], |r, l| r.into_iter().zip(term(l)).map(|(a, b)| a + b).collect()),
    )
}

const STORED: &str = include_str!("../results/side-all-live-leaks.txt");

/// Three of the four honest parties repeat their bytes, and the sums released to six cheaters show the sum of their
/// pieces. The slope of the estimate along a vector is 1 if it shows.
#[test]
#[ignore = "time"]
fn averaging_over_releases() {
    let d = Dealt::new(Pieces::Narrow, 7, 10, "average");
    let (p, three, fourth) = (Public::read(&d.record), pieces(&d, 1..=3), pieces(&d, 4..=4));
    let line = |all: &Vec<Tally>| {
        let (x, count) = (averaged(all), all.iter().map(|x| x.count).sum::<f64>());
        let rule = [32.0 * p.variance, p.variance + p.cell()].map(|v| (v / 49.0 / count).sqrt());
        let scaled =
            |v: &[Real]| (0..11).map(|l| v[l].map(|e| e / rule[usize::from(l > 4)])).collect::<Vec<_>>();
        let size = |v: &[Real]| dot(&scaled(v), &scaled(v));
        let slope = |v: &[Real]| (dot(&scaled(&x), &scaled(v)) / size(v), size(v).powf(-0.5));
        let ((a, b), (c, e)) = (slope(&three), slope(&fourth));
        format!(
            "narrow 7 of 10, 3 of 4 honest parties repeat, {count} releases: error {:.1} and {:.1} in the two parts, \
             rule {:.1} and {:.1}; slope along the sum of their pieces {a:.2} (error {b:.2}), along the other piece \
             {c:.2} (error {e:.2})",
            rms(&x[..5], &three[..5]),
            rms(&x[5..], &three[5..]),
            rule[0],
            rule[1]
        )
    };
    compare("averaging", &gathered(&d, 4, 3, &[2500, 10_000]).iter().map(line).collect::<Vec<_>>(), STORED);
}

/// The share of the variance of a second part that the cells leave to be read.
fn shrink(p: &Public) -> f64 {
    p.variance / (p.variance + p.cell())
}

/// The rule for the variance of the error of from_products after m sessions with two releases each, for a party that
/// accepts at this rate beside fresh honest parties. The bits and the means give terms that fall with m. The term of the
/// cells stays, for one repeated string of bytes.
fn rule(p: &Public, piece: &[Real], rate: f64, fresh: usize, m: f64) -> f64 {
    let (x, count) = (weighed(piece), 2.0 * m / p.attempts as f64);
    let (lost, energy) = (fresh as f64 / count, |v: &[Real]| dot(v, v) / 256.0);
    let noise = (1.0 - rate) / rate * 32.0 * p.variance / 49.0 / m + lost / (1.0 + lost) * energy(&x);
    let read = (5.0 + 6.0 / shrink(p)) / 11.0 * (1.0 + lost) / (p.attempts - 11) as f64;
    (noise + (1.0 - shrink(p)) * energy(&x[5..])) * read
}

/// The best guess of a nonce from the mean of count releases.
fn guessed(p: &Public, mean: &[Real], count: f64, fresh: usize) -> Vec<Real> {
    let kept = count / (count + fresh as f64);
    (0..11).map(|l| mean[l].map(|v| v * kept * if l < 5 { 1.0 } else { shrink(p) })).collect()
}

/// What means over endless releases show of the nonces of party 1: first parts, and second parts up to the cells.
fn shown(d: &Dealt, p: &Public, y: &[Vec<SignedPoly>]) -> Vec<Vec<Real>> {
    let mut hosts = d.hosts([1], b"m");
    hosts[0].bytes = Bytes::Repeated;
    let cells = Run::flagged(p, &mut hosts, b"m", [7; 32], 0, None).unwrap().cells.remove(0);
    let one = |(y, w): (&Vec<SignedPoly>, &[Poly])| {
        let second = less(w, &p.image(&y[..5].iter().map(ring::lifted).collect::<Vec<_>>()));
        y[..5].iter().map(|v| v.map(f64::from)).chain(second.iter().map(real)).collect()
    };
    y.iter().zip(cells.chunks(6)).map(one).collect()
}

fn rate(all: &[Tally]) -> f64 {
    all.iter().map(|x| x.set[0].0).sum::<f64>() / all.iter().map(|x| x.picked).sum::<f64>()
}

/// Party 1 alone repeats its bytes. Its bits show products of its nonces with its piece, and means of releases show
/// the nonces. With more than eleven attempts both give the piece. Party 2 is the control: it draws fresh bytes, and
/// is judged on its own piece and on the nonces that it would repeat.
fn one_repeats(t: u16, n: u16, sizes: &[u64]) {
    let d = Dealt::new(Pieces::Narrow, t, n, "bits");
    let (p, fresh, piece) = (Public::read(&d.record), usize::from(n - t), [1, 2].map(|i| pieces(&d, i..=i)));
    let truth =
        [0, 1].map(|m| nonces(&d, &p, m + 1).iter().map(|y| true_product(y, &piece[m])).collect::<Vec<_>>());
    let line = |(all, &m): (&Vec<Tally>, &u64)| {
        let means: Vec<_> =
            all.iter().map(|x| guessed(&p, &x.u.map(|u| u.map(|v| v / x.count)), x.count, fresh)).collect();
        let bits = [0, 1].map(|m| from_bits(all, m, 32.0 * p.variance));
        let joined = [0, 1].map(|m| from_products(&means, &bits[m]));
        format!(
            "{m} sessions: bits and products of nonce and piece correlate at {:.2} (party 2: {:.2}); joined with means of \
             releases, error {:.1}, rule {:.1}, correlation with the piece {:.2} (party 2: {:.2}; averaging alone: {:.2})",
            correlation(&bits[0], &truth[0]),
            correlation(&bits[1], &truth[1]),
            rms(&joined[0], &weighed(&piece[0])),
            rule(&p, &piece[0], rate(all), fresh, m as f64).sqrt(),
            correlation(&joined[0], &weighed(&piece[0])),
            correlation(&joined[1], &weighed(&piece[1])),
            correlation(&weighed(&averaged(all)), &weighed(&piece[0])),
        )
    };
    let mut lines: Vec<String> = gathered(&d, fresh + 1, 1, sizes).iter().zip(sizes).map(line).collect();
    let best: Vec<_> = shown(&d, &p, &nonces(&d, &p, 1)).iter().map(|y| guessed(&p, y, 1.0, 0)).collect();
    lines.push(format!(
        "the limit, with true products and no noise but the cells: error {:.2}, rule {:.2}",
        rms(&from_products(&best, &truth[0]), &weighed(&piece[0])),
        rule(&p, &piece[0], 1.0, 0, 1.0).sqrt(),
    ));
    compare(&format!("one party repeats, narrow {t} of {n}"), &lines, STORED);
}

#[test]
#[ignore = "time"]
fn bits_and_releases_at_17_attempts() {
    one_repeats(7, 10, &[2500, 10_000]);
}

#[test]
#[ignore = "time"]
fn bits_and_releases_at_63_attempts() {
    one_repeats(11, 15, &[1000]);
}

/// A fast source of numbers for the model.
struct Fast(u64);
impl Fast {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let x = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 31)
    }
    fn unit(&mut self) -> f64 {
        ((self.word() >> 11) as f64 + 0.5) / (1u64 << 53) as f64
    }
    fn normal(&mut self) -> f64 {
        (-2.0 * self.unit().ln()).sqrt() * (std::f64::consts::TAU * self.unit()).cos()
    }
}

/// f on four threads, for each number below count.
fn spread_out<T: Send>(count: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let (f, step) = (&f, count.div_ceil(4));
    std::thread::scope(|s| {
        let run =
            |m: usize| s.spawn(move || (m * step..count.min((m + 1) * step)).map(f).collect::<Vec<T>>());
        (0..4).map(run).collect::<Vec<_>>().into_iter().flat_map(|x| x.join().unwrap()).collect()
    })
}

/// A model of one_repeats on one key with 374 attempts, at counts of sessions that round to the piece. Key, nonces,
/// cells and table are the crate's. Challenges are 40,000 picks of Steer on uniform sums, each times a random power of X.
/// Scores are real numbers with a normal pad. Means of releases are the true values under normal noise: eight fresh
/// nonces over two releases a session, spread evenly over the attempts.
#[test]
#[ignore = "time"]
fn a_model_at_the_full_count() {
    let d = Dealt::new(Pieces::Narrow, 17, 25, "model");
    let (p, row, piece) =
        (Public::read(&d.record), Row::find(Pieces::Narrow, 17, 25).unwrap(), pieces(&d, 1..=1));
    let (z, y, x, [_, bound, unit, ..]) =
        (32.0 * p.variance, nonces(&d, &p, 1), d.share(1).piece(), row.numbers());
    let pick = |number: usize| {
        let mut r = Fast(number as u64);
        let w: Vec<Poly> =
            (0..6).map(|_| std::array::from_fn(|_| (r.word() % u64::from(Q)) as u32)).collect();
        let c = p.pick(b"m", &w)?.c;
        let energy = |l: usize| {
            ring::challenge_times(&c, &x[l]).iter().map(|&v| WEIGHT[l] * f64::from(v * v)).sum::<f64>()
        };
        let pad = ((bound as f64 / 1e4).powi(2) - (0..11).map(energy).sum::<f64>() / z).sqrt();
        // Place i + 256 stands for -X^i.
        let places: Vec<usize> =
            (0..256).filter(|&i| c[i] != 0).map(|i| i + 256 * usize::from(c[i] != 1)).collect();
        Some((places, pad, starred(&c, &c)))
    };
    let pool: Vec<_> = spread_out(40_000, pick).into_iter().flatten().collect();
    let mut spread = [0.0; 256];
    pool.iter().for_each(|c| grow(&mut spread, &c.2.map(|v| v / pool.len() as f64)));
    let sizes = [200_000, 800_000, 1_200_000];
    let attempt = |k: usize| {
        let (a, mut r) = (true_product(&y[k], &piece), Fast((k as u64 + 1) << 40));
        let turned: Vec<f64> =
            (0..1024).map(|i| if i / 256 % 2 == 0 { a[i % 256] } else { -a[i % 256] }).collect();
        let (mut sums, mut set, mut out) = ([[0i32; 1024]; 2], 0.0, vec![]);
        for number in 1..=sizes[2] {
            let (c, turn) = (&pool[r.word() as usize % pool.len()], r.word() as usize % 512);
            let product: f64 = c.0.iter().map(|i| turned[i + turn]).sum();
            let score = (product / z + c.1 * r.normal()) * 1e4 / bound as f64;
            let cell =
                (((score + 10.0) * unit as f64).floor() + 1.0).clamp(0.0, (row.table().len() - 1) as f64);
            let bit = usize::from(r.word() >> 1 < row.table()[cell as usize]);
            c.0.iter().for_each(|i| sums[bit][i + turn] += 1);
            set += bit as f64;
            if sizes.contains(&number) {
                let fold = |v: [i32; 1024]| -> Real {
                    std::array::from_fn(|i| f64::from(v[i] - v[256 + i] + v[512 + i] - v[768 + i]))
                };
                let (picked, mut all) = (f64::from(number), fold(sums[0]));
                grow(&mut all, &fold(sums[1]));
                let (spread, set) = (spread.map(|v| v * picked), vec![(set, fold(sums[1]))]);
                out.push(Tally { picked, all, spread, set, ..Tally::new(0) });
            }
        }
        out
    };
    let (tallies, limit, mut r) = (spread_out(p.attempts, attempt), shown(&d, &p, &y), Fast(1 << 60));
    let mut line = |at: usize| {
        let (all, m): (Vec<Tally>, _) =
            (tallies.iter().map(|x| x[at].clone()).collect(), f64::from(sizes[at]));
        let count = 2.0 * m / p.attempts as f64;
        let noise = [z, p.variance + p.cell()].map(|v| (8.0 * v / count).sqrt());
        let mut mean = |y: &Vec<Real>| {
            let seen: Vec<Real> =
                (0..11).map(|l| y[l].map(|v| v + noise[usize::from(l > 4)] * r.normal())).collect();
            guessed(&p, &seen, count, 8)
        };
        let got = from_products(&limit.iter().map(&mut mean).collect::<Vec<_>>(), &from_bits(&all, 0, z));
        let wrong =
            |l: usize| (0..256).filter(|&i| (got[l][i] / WEIGHT[l].sqrt()).round() != piece[l][i]).count();
        format!(
            "{m} sessions: error {:.3}, rule {:.3}, values wrong {} of 1280 and {} of 1536",
            rms(&got, &weighed(&piece)),
            rule(&p, &piece, rate(&all), 8, m).sqrt(),
            (0..5).map(wrong).sum::<usize>(),
            (5..11).map(wrong).sum::<usize>(),
        )
    };
    compare("model, one party repeats, narrow 17 of 25", &[line(0), line(1), line(2)], STORED);
}

/// The chance that a normal error of this deviation passes 1/2 in size.
fn beyond(deviation: f64) -> f64 {
    let density = |x: f64| (-x * x / 2.0).exp() / std::f64::consts::TAU.sqrt();
    (0..12_000).map(|e| density(0.5 / deviation + (f64::from(e) + 0.5) / 1000.0) / 500.0).sum()
}

/// The rules at all rows, for an error of 1/7, at which 1,280 values all round to the true ones with chance 0.55. One
/// party repeats one string of bytes, and the other N - T honest parties draw fresh ones. The rates of acceptance are
/// those of specs/all-live.md, section 3.
#[test]
fn counts_by_the_rules() {
    use Pieces::{Narrow, Stock};
    let rows = [(5, 9, 0.8060), (7, 10, 0.7701), (11, 15, 0.7743), (13, 19, 0.7983), (17, 25, 0.8056)]
        .map(|r| (Narrow, r));
    let more = [(3, 5, 0.6211), (4, 7, 0.6130), (5, 9, 0.6066), (7, 10, 0.5397)].map(|r| (Stock, r));
    let line = |(kind, (t, n, rate)): (Pieces, (u16, u16, f64))| {
        let d = Dealt::new(kind, t, n, "rules");
        let (p, fresh, piece) = (Public::read(&d.record), usize::from(n - t), pieces(&d, 1..=1));
        let enough = |m: &f64| rule(&p, &piece, rate, fresh, *m) < 1.0 / 49.0;
        let joined = match (p.attempts > 11)
            .then(|| (500..1200).map(|e| 10f64.powf(f64::from(e) / 100.0)).find(enough))
        {
            Some(Some(m)) => format!("{m:.0e} sessions"),
            Some(None) => {
                let least = rule(&p, &piece, 1.0, 0, 1.0).sqrt();
                let wrong = [1280.0 * beyond(least), 1536.0 * beyond(least / 32f64.sqrt())];
                format!("at best about {:.0} of 1280 and {:.0} of 1536 values stay wrong", wrong[0], wrong[1])
            }
            None => "it needs more than 11 attempts".to_string(),
        };
        format!(
            "{kind:?} {t} of {n}: averaging takes {:.0e} releases for the first part and {:.0e} for the second; \
             the read by bits and means of releases, on one repeated string: {joined}",
            fresh as f64 * 32.0 * p.variance,
            fresh as f64 * (p.variance + p.cell())
        )
    };
    compare("scaled", &rows.into_iter().chain(more).map(line).collect::<Vec<_>>(), STORED);
}
