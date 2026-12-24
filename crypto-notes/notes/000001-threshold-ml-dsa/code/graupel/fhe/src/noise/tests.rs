//! Each rule of the certificate, term by term and with no ciphertext: true values inside the premises, the
//! true result, and the rule's bound. Each check takes the worst alignment of one term and wants true/bound
//! in (0.9, 1].
use super::*;
use crate::bgv::Automorphism;
use crate::plaintext::DEGREE;
use crate::testing::{Rng, basis_at};
use std::array::from_fn;

const ZERO: Complex = Complex { re: 0.0, im: 0.0 };
const ONE: Complex = Complex { re: 1.0, im: 0.0 };

/// A key of the largest size at each embedding, with random phases.
fn secret() -> Vec<Complex> {
    let mut r = Rng(11);
    (0..H).map(|_| Complex::root(r.below(1 << 20) as usize, 1 << 20).scale(KEY_BOUNDS.smax)).collect()
}

fn ratio(x: &NoiseBound, v: &[Complex], s: &[Complex]) -> f64 {
    let x = x.fold();
    let at = |j: usize| v[j].sub(x.a[j]).sub(x.b[j].mul(s[j])).abs() / (x.g[j] * KEY_BOUNDS.smax + x.e[j]);
    (0..H).map(at).fold(0.0, f64::max)
}

/// The true values are in floating point too, so equality has a slack of 2^-40.
fn check(name: &str, q: f64) {
    assert!(q > 0.9 && q <= 1.0 + 2f64.powi(-40), "{name}: true/bound is {q}");
}

/// An input with these parts at each index, and its true value, whose d and r have the given phase.
fn input(
    s: &[Complex],
    (a, b, g, e): (Complex, Complex, f64, f64),
    phase: Complex,
) -> (NoiseBound, Vec<Complex>) {
    let (pair, sizes) = ([a, b].map(Buffer::filled), [g, e].map(Buffer::filled));
    let ([xa, xb], [xg, xe]) = (pair, sizes);
    let x = NoiseBound { a: xa, b: xb, g: xg, e: xe, foreign: None, sub: false };
    (x.seal(), s.iter().map(|s| a.add(b.add(phase.scale(g)).mul(*s)).add(phase.scale(e))).collect())
}

/// The zero bound with one change.
fn with(change: impl FnOnce(&mut NoiseBound)) -> NoiseBound {
    let mut x = NoiseBound::zero();
    change(&mut x);
    x
}

fn foreign(squares: Vec<f64>, counts: &[(usize, u32)]) -> NoiseBound {
    let mut all = vec![0; H];
    counts.iter().for_each(|&(j, count)| all[j] = count);
    with(|x| x.foreign = Some(Foreign { squares: Buffer::copied(&squares), counts: Arc::new(all) }))
}

fn values(f: impl Fn(usize) -> Complex) -> Vec<Complex> {
    (0..H).map(f).collect()
}

/// One row of values for each class.
fn by_class(k: [Complex; 2]) -> Vec<Complex> {
    (0..2 * ROW).map(|j| k[j / ROW]).collect()
}

/// The values at all indices.
fn full(v: &[Complex]) -> Vec<Complex> {
    (0..DEGREE).map(|j| if j < H { v[j] } else { v[conjugate(j)].conj() }).collect()
}

#[test]
fn products() {
    let (s, a, b, u) = (secret(), Complex::new(3.0, -4.0), Complex::new(-2.0, 7.0), Complex::new(0.6, 0.8));
    let [public, own, slack, rest] =
        [(a, ZERO, 0.0, 0.0), (ZERO, b, 0.0, 0.0), (ZERO, ZERO, 5.0, 0.0), (ZERO, ZERO, 0.0, 9.0)];
    let pairs = [(own, own), (public, slack), (rest, own), (slack, slack), (public, rest), (rest, rest)];
    let exact = ((a, b, 0.0, 0.0), (b, a, 0.0, 0.0));
    for (i, (p, q)) in pairs.into_iter().flat_map(|(p, q)| [(p, q), (q, p)]).chain([exact]).enumerate() {
        let ((x, vx), (y, vy)) = (input(&s, p, u), input(&s, q, u));
        check(
            &format!("product {i}"),
            ratio(&NoiseBound::mul_sum(&[(&x, &y)], None), &values(|j| vx[j].mul(vy[j])), &s),
        );
    }
    let ((x, vx), (z, vz)) = (input(&s, own, u), input(&s, (a, ZERO, 0.0, 4.0), u));
    let sum = values(|j| vx[j].mul(vx[j]).scale(2.0).add(vz[j]));
    check("two pairs and a rest", ratio(&NoiseBound::mul_sum(&[(&x, &x), (&x, &x)], Some(&z)), &sum, &s));
    let ((x, _), (z, vz)) = (input(&s, (ZERO, ZERO, 0.0, 0.0), u), input(&s, slack, u));
    check("the slack of the rest", ratio(&NoiseBound::mul_sum(&[(&x, &x)], Some(&z)), &vz, &s));
}

#[test]
fn linear_rules() {
    let s = secret();
    let (k1, k2) = (
        [Complex::new(2.0, -1.0), Complex::new(-3.0, 0.5)],
        [Complex::new(0.0, 4.0), Complex::new(1.0, 1.0)],
    );
    let k0 = [Complex::new(7.0, 1.0), Complex::new(-7.0, 2.0)];
    // The rests of both inputs are turned so that they add up after the scalars of one class.
    let turn = |k: Complex| k.conj().scale(1.0 / k.abs());
    for (c, g, e) in [(0, 3.0, 0.0), (0, 0.0, 7.0), (1, 3.0, 0.0), (1, 0.0, 7.0)] {
        let (x, vx) = input(&s, (Complex::new(1.0, 2.0), Complex::new(-1.0, 1.0), g, e), turn(k1[c]));
        let (y, vy) = input(&s, (Complex::new(5.0, 0.0), Complex::new(0.0, 3.0), g, e), turn(k2[c]));
        let sum = values(|j| vx[j].mul(k1[class(j)]).add(vy[j].mul(k2[class(j)])));
        let with = values(|j| sum[j].add(k0[class(j)]));
        let on_class = |mut x: NoiseBound, v: &[Complex]| {
            (0..H).filter(|&j| class(j) != c).for_each(|j| x.e[j] = 1e300);
            ratio(&x, v, &s)
        };
        let k = vec![(k1, 0.0), (k2, 0.0)];
        check("lincomb", on_class(NoiseBound::lincomb(&[&x, &y], &k, k0), &with));
        check(
            "lincomb_many",
            on_class(NoiseBound::lincomb_many(&[&x, &y], &[(k, (k0, 0.0))]).remove(0), &with),
        );
        let plains = [k1, k2].map(|k| (values(|j| k[class(j)]), 0.0));
        check("ptdot", on_class(NoiseBound::ptdot(&[&x, &y], &[&plains[0], &plains[1]], |j| j), &sum));
        let short = [k1, k2].map(|k| (by_class(k), 0.0));
        check(
            "ptdot by class",
            on_class(NoiseBound::ptdot(&[&x, &y], &[&short[0], &short[1]], |r| r / 60), &sum),
        );
    }
    let (x, k) = (foreign(vec![4.0; H], &[(7, 1)]), [Complex::new(0.0, 3.0), Complex::new(-3.0, 0.0)]);
    let v = values(|j| k[class(j)].scale(2.0 * KEY_BOUNDS.smax));
    check("foreign terms in lincomb", ratio(&NoiseBound::lincomb(&[&x], &[(k, 0.0)], [ZERO; 2]), &v, &s));
    check(
        "foreign terms in ptdot",
        ratio(&NoiseBound::ptdot(&[&x], &[&(by_class(k), 0.0)], |r| r / 60), &v, &s),
    );
    // An error on a scalar is paid on the public part through the slack of the seal.
    let ((x, vx), eps) = (input(&s, (Complex::new(1e3, 0.0), ZERO, 0.0, 0.0), ONE), 1e-3);
    let v = values(|j| vx[j].scale(2.0 + eps));
    check(
        "an error on a scalar",
        ratio(&NoiseBound::lincomb(&[&x], &[([ONE.scale(2.0); 2], eps)], [ZERO; 2]), &v, &s),
    );
}

#[test]
fn rotations() {
    let s = secret();
    for map in [[5, 0, 0, 0], [257, 2, 3, 5], [1, 0, 1, 0], [511, 2, 0, 7]].map(Automorphism::new) {
        let (index, mut source): (Vec<usize>, _) = ((0..DEGREE).collect(), vec![0; DEGREE]);
        map.apply_to(&index, &mut source, 0);
        let kept = kept_permutation(|j| source[j]);
        let (x, vx) = input(&s, (Complex::new(3.0, 4.0), Complex::new(-1.0, 2.0), 0.0, 0.0), ONE);
        let all = full(&vx);
        check("the own term turns foreign", ratio(&x.rotated(&kept), &values(|j| all[source[j]]), &s));
        let y = with(|y| (0..H).for_each(|j| y.e[j] = 1.0 + (j % 17) as f64));
        let all = full(&values(|j| ONE.scale(y.e[j])));
        check("e moves with the values", ratio(&y.rotated(&kept), &values(|j| all[source[j]]), &s));
        assert!(ratio(&y, &values(|j| all[source[j]]), &s) > 1.0, "control: e must move");
    }
}

#[test]
fn the_energy_is_tight_on_a_row() {
    let (kb, mut counts) = (&KEY_BOUNDS, vec![0; H]);
    counts[..ROW].fill(1);
    assert_eq!(energy(&counts), kb.ex);
    counts[..3].fill(2);
    assert_eq!(energy(&counts), kb.ex + 3.0 * kb.smax * kb.smax);
    assert_eq!(energy(&vec![1; H]), kb.etot);
    // The key has the energy ex on row 0, and the factors of the foreign terms follow its conjugate.
    let x = foreign(vec![1e-6 * kb.ex; H], &(0..ROW).map(|j| (j, 1)).collect::<Vec<_>>());
    check("the fold", 1e-3 * kb.ex / x.fold().e[0]);
}

fn at(x: &Single, j: usize) -> Complex {
    let [re, im] = x.at(j, 1);
    Complex::new(re[0] as f64, im[0] as f64)
}

#[test]
fn divisions() {
    let (s, m, nothing) = (secret(), 2f64.powi(30), vec![ZERO; H]);
    let (a, b) = (Complex::new(3e9, 1e9), Complex::new(-2e9, 4e9));
    for e in [1, 4] {
        let (t, none) = (values(|j| pi_power(e)[class(j)]), [(); 2].map(|()| (Single::exact(&nothing), 0.0)));
        let (x, vx) = input(&s, (a, b, 1e11, 0.0), ONE);
        check("division", ratio(&x.moddown(m, e, &none, None, false), &values(|j| vx[j].scale(1.0 / m)), &s));
        let (x, vx) = input(&s, (a, b, 1e7, 0.0), ONE);
        let tau = [(997, 40.0), (991, 55.0)]
            .map(|(n, size)| (Single::exact(&values(|j| Complex::root(j % n, n).scale(size))), 0.0));
        let v =
            values(|j| vx[j].scale(1.0 / m).sub(t[j].mul(at(&tau[0].0, j).add(at(&tau[1].0, j).mul(s[j])))));
        assert!(ratio(&x.clone().moddown(m, e, &tau, None, false), &v, &s) <= 1.0);
        assert!(
            ratio(&x.moddown(m, e, &none, None, false), &v, &s) > 1.0,
            "control: the fractions are needed"
        );
        let key: Vec<f64> = (0..H).map(|j| 100.0 + (j % 7) as f64).collect();
        let v = values(|j| ONE.scale(t[j].abs() * key[j]));
        check("the key's term", ratio(&NoiseBound::zero().moddown(m, e, &none, Some(&key), false), &v, &s));
        let [_, tau1] = tau;
        let v = values(|j| t[j].mul(at(&tau1.0, j)).scale(KEY_BOUNDS.s2max));
        let down = NoiseBound::zero().moddown(1.0, e, &[(Single::exact(&nothing), 0.0), tau1], None, true);
        check("the term under the opening key", ratio(&down, &v, &s));
        assert!(down.sub);
        // At a near tie the kernel's integer may differ by one at a coefficient, whose embeddings have size
        // 1.
        let tie = [(Single::exact(&nothing), 1.0), (Single::exact(&nothing), 0.0)];
        check("a near tie", ratio(&NoiseBound::zero().moddown(1.0, e, &tie, None, false), &t, &s));
    }
}

#[test]
fn read_outs() {
    let (kb, mut dual) = (&KEY_BOUNDS, vec![(ZERO, 0.0); ROWS]);
    for o in 0..KEPT_ROWS {
        let l = Complex::root(13 * o + 1, 240).scale(1.0 + (o % 5) as f64);
        (dual[o], dual[conjugate(o * ROW) / ROW]) = ((l, 0.0), (l.conj(), 0.0));
    }
    let both = |name: &str, x: &NoiseBound, v: &[Complex], tight: &[usize]| {
        let all = full(v);
        let n: Vec<Complex> =
            (0..ROW).map(|i| (0..ROWS).fold(ZERO, |a, o| a.add(dual[o].0.mul(all[o * ROW + i])))).collect();
        let norm = (n.iter().map(|c| c.abs().powi(2)).sum::<f64>() / ROW as f64).sqrt();
        let (truth, bound) =
            ([norm, n.iter().fold(ZERO, |a, c| a.add(*c)).abs() / ROW as f64], x.readout(&dual));
        assert!(truth[0] <= bound[0] && truth[1] <= bound[1]);
        tight.iter().for_each(|&k| check(name, truth[k] / bound[k]));
    };
    let aligned = |j: usize, size: f64| dual[j / ROW].0.conj().scale(size / dual[j / ROW].0.abs());
    let public = values(|j| Complex::root(j % 31, 31).scale(5.0));
    both("the public part", &with(|x| x.a.copy_from_slice(&public)), &public, &[0, 1]);
    both("e", &with(|x| x.e.fill(3.0)), &values(|j| aligned(j, 3.0)), &[0, 1]);
    // The key has its largest size on one fibre and its conjugate, or its whole energy spread evenly.
    let on = |j: usize| (j % ROW == 5 || j % ROW == conjugate(5) % ROW) as u8 as f64;
    let (peak, even) = (
        values(|j| aligned(j, 2.0 * kb.smax * on(j))),
        values(|j| aligned(j, 2.0 * (kb.etot / H as f64).sqrt())),
    );
    both(
        "own term at a peak",
        &with(|x| (0..H).for_each(|j| x.b[j] = ONE.scale(2.0 * on(j)))),
        &peak,
        &[0, 1],
    );
    both("own term spread", &with(|x| x.b.fill(ONE.scale(2.0))), &even, &[0]);
    assert_eq!(with(|x| x.e.fill(f64::NAN)).readout(&dual), [f64::INFINITY; 2]);
}

#[test]
#[should_panic(expected = "folds its foreign term")]
fn a_read_out_refuses_a_foreign_term() {
    // An output's last drop of a prime folds its foreign term, and no map follows; a term left is a fault.
    let dual = vec![(ZERO, 0.0); ROWS];
    foreign(vec![4.0; H], &[(1, 1)]).readout(&dual);
}

#[test]
fn embeddings_are_values_within_their_errors() {
    let (embedding, mut r) = (Embedding::new(), Rng(3));
    let x: Vec<f32> = (0..DEGREE).map(|_| r.below(1 << 20) as f32 / (1 << 20) as f32 - 0.5).collect();
    let (double, error) = embedding.embed(&x.iter().map(|&v| v as f64).collect::<Vec<_>>());
    let direct = |j: usize| basis_at(j).iter().zip(&x).fold(ZERO, |sum, (b, &x)| sum.add(b.scale(x as f64)));
    assert!([0, 1, 257, 12_345, H - 1].iter().all(|&j| direct(j).sub(double[j]).abs() <= error));
    assert!(direct(1).sub(double[2]).abs() > error, "control: another embedding");
    let single = embedding.embed_fractions(&x);
    assert!((0..H).all(|j| at(&single, j).sub(double[j]).abs() <= single.err));
    for (k, m) in [(1, 512), (77, 512), (3, 5), (4, 7), (10, 11), (511, 512)] {
        let (c, z) = (Complex::root(k, m), std::f64::consts::TAU * k as f64 / m as f64);
        assert!(c.sub(Complex::new(z.cos(), z.sin())).abs() < 2e-15);
    }
    // The worst case that a skipped digit takes is nearly met by a digit that leans toward one embedding.
    let leaning: Vec<f64> = basis_at(4_321).iter().map(|b| 0.5f64.copysign(b.re)).collect();
    let top = embedding.embed(&leaning).0.iter().map(|c| c.abs()).fold(0.0, f64::max);
    check("a skipped digit", top / ((DEGREE as f64 / 2.0).sqrt() * (DEGREE as f64).sqrt() * 0.5));
}

#[test]
fn the_constants_cover_their_sources() {
    assert!(KEY_BOUNDS.one.powi(2) >= H as f64);
    // The largest singular value of the product by pi, by the power method.
    let m = PiPower::new(1).matrix;
    let mut v = [1.0, 0.3, -0.7, 0.2];
    let mut size = 0.0;
    for _ in 0..200 {
        let u: [f64; 4] = from_fn(|i| (0..4).map(|j| m[i][j] as f64 * v[j]).sum());
        v = from_fn(|j| (0..4).map(|i| m[i][j] as f64 * u[i]).sum());
        size = v.iter().map(|x| x * x).sum::<f64>().sqrt();
        v = v.map(|x| x / size);
    }
    assert!((4.53 * size.sqrt() / SEED_WIDTH - 1.0).abs() < 1e-14);
}
