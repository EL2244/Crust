//! Helpers whose build expands A otherwise than the build that made the key, beside honest signers on the key's
//! matrix. The batch, the tags and the test all hold, so each lock opens on true claims. A pass then shows the
//! coordinator alone u = m' + c w, with m' on [-9, 8] and w = (A - A') s1, and a few passes give w. The test deals
//! these batches itself, since such a build loads no key (tests/stored.rs).
mod common;
#[path = "support/solve.rs"]
mod solve;
use common::*;
use gyre_helped::field::{centre, of_signed, sub};
use gyre_helped::finish::Session;
use gyre_helped::key::{Public, SET, poly_of};
use gyre_helped::public_test::{response, w1_of};
use gyre_helped::sign::{digits_of, formatted};
use mldsa::ring::{Poly, intt, ntt, product, sub_product};
use num_bigint::BigInt;
use solve::solve;
use std::ops::{AddAssign, Mul, SubAssign};

const GAMMA2: i64 = 261888;
const PASSES: usize = 12;

/// What a pass shows: the transforms of c and of the six rows of u.
struct Pass {
    c: Poly,
    shown: [Poly; 6],
    signed: bool,
}

/// The public data as the helpers read it, with another seed for another expansion: they read it for A alone.
fn other_matrix(public: &Public) -> Public {
    let mut rho = *public.rho();
    rho[0] ^= 1;
    Public::new(&rho, public.t(), &public.kid(), public.shape()).unwrap()
}

/// Honest attempts of holders 0 and 1 on batches under the helpers' matrix, up to a count of passes. It gives the
/// passes and the count of attempts.
fn passes(dealt: &mut Dealt, mut helpers: Public, count: usize) -> (Vec<Pass>, usize) {
    let (mut signers, ids) = (dealt.signers(), [0u32, 1]);
    let m = formatted(b"", b"one approved message").unwrap();
    let (mut out, mut attempts) = (Vec::new(), 0);
    while out.len() < count {
        std::mem::swap(&mut dealt.public, &mut helpers);
        let mut batch = prepare(dealt, &format!("batch {attempts}"), 64);
        std::mem::swap(&mut dealt.public, &mut helpers);
        let (mut send, public) = (senders(dealt, &mut batch), &dealt.public);
        for g in 0..64 {
            if out.len() == count {
                break;
            }
            attempts += 1;
            let req = request(dealt, &mut signers, &[g], &ids, &[0, 1, 2], "r", attempts as u64);
            let handed = hand_off(dealt, &batch, &mut send, &mut signers, &req).unwrap().0;
            let (mut s, one) = Session::open(public, &handed, 0, 0, &m).unwrap();
            let r1 = round(&mut signers, &ids, |p| p.round1_among(public, &ids, &m, &one)).unwrap();
            let e = s.sum_one(&r1).unwrap();
            let two = s.claim_one(&e).unwrap();
            let r2 = round(&mut signers, &ids, |p| p.round2(public, &two)).unwrap();
            let (psi, psi2) = s.sum_two(public, &r2).unwrap();
            let three = s.claim_two(public, &psi, &psi2).unwrap().0;
            let replies: Vec<_> = ids.iter().map(|&j| signers[j as usize].round3(public, &three)).collect();
            let Ok(r3) = replies.into_iter().collect::<Result<Vec<_>, _>>() else { continue };
            let z: Vec<u32> =
                response(&psi, &s.unlock(&r3).unwrap()).iter().map(|&v| of_signed(v as i64)).collect();
            let mut az = [[0u32; 256]; 6];
            helpers.stock().a.times(&[0, 1, 2, 3, 4].map(|i| poly_of(&z, i)), &mut az);
            let mut c = mldsa::sample::challenge(SET, &s.c_tilde());
            ntt(&mut c);
            // By Lemma 3 of the proof file, A' y - c s2 = 2 gamma2 w1 + v - m', and z = y + c s1.
            let (w1, ct) = (w1_of(&handed.d_low[0][0], &digits_of(&e)), public.ct(&c));
            let mut shown = [[0u32; 256]; 6];
            for r in 0..6 {
                for j in 0..256 {
                    let (at, high) = (256 * r + j, w1[256 * r + j] as i64);
                    let v = (psi2[at] as i64 + high) / 16 - GAMMA2;
                    shown[r][j] = of_signed(v + 2 * GAMMA2 * high - az[r][j] as i64 + ct[at] as i64);
                }
                ntt(&mut shown[r]);
            }
            out.push(Pass { c, shown, signed: s.finish(public, &r3).is_ok() });
        }
    }
    (out, attempts)
}

/// The centred coefficients of a transform.
fn coefficients(mut hat: Poly) -> Vec<i64> {
    intt(&mut hat);
    hat.iter().map(|&v| centre(v)).collect()
}

/// Whether w explains row r of a pass: what is left lies in the range of m'.
fn explains(w: &Poly, pass: &Pass, r: usize) -> bool {
    let mut left = pass.shown[r];
    sub_product(&mut left, &pass.c, w);
    coefficients(left).iter().all(|v| (-9..=8).contains(v))
}

/// The product modulo X^n + 1, over integers, large integers or reals.
fn times<T: Clone + Default + PartialEq + AddAssign + SubAssign>(a: &[T], b: &[T]) -> Vec<T>
where
    for<'x> &'x T: Mul<&'x T, Output = T>,
{
    let (n, zero) = (a.len(), T::default());
    let mut out = vec![zero.clone(); n];
    for i in (0..n).filter(|&i| a[i] != zero) {
        for j in 0..n {
            if i + j < n { out[i + j] += &a[i] * &b[j] } else { out[i + j - n] -= &a[i] * &b[j] }
        }
    }
    out
}

/// Large F and G with f G - g F = 1, by descent through the norms f(X) f(-X), or None if the last norms share a factor.
fn bezout(f: &[BigInt], g: &[BigInt]) -> Option<[Vec<BigInt>; 2]> {
    if f.len() == 1 {
        let (one, zero) = (BigInt::from(1), BigInt::ZERO);
        let (mut a, mut b) = ([f[0].clone(), one.clone(), zero.clone()], [g[0].clone(), zero, one.clone()]);
        while b[0] != BigInt::ZERO {
            let k = &a[0] / &b[0];
            let next = std::array::from_fn(|i| &a[i] - &k * &b[i]);
            a = std::mem::replace(&mut b, next);
        }
        return (a[0] == one).then(|| [vec![-&a[2]], vec![a[1].clone()]]);
    }
    let flip = |a: &[BigInt]| -> Vec<BigInt> {
        (0..a.len()).map(|j| if j % 2 == 0 { a[j].clone() } else { -&a[j] }).collect()
    };
    let norm = |a: &[BigInt]| -> Vec<BigInt> { times(a, &flip(a)).into_iter().step_by(2).collect() };
    let lift = |a: &[BigInt]| -> Vec<BigInt> { a.iter().flat_map(|v| [v.clone(), BigInt::ZERO]).collect() };
    let [low_f, low_g] = bezout(&norm(f), &norm(g))?;
    Some([times(&lift(&low_f), &flip(g)), times(&lift(&low_g), &flip(f))])
}

/// Least squares over the reals on the multiples of some polynomials c_i.
struct Fit {
    adjoints: Vec<Vec<f64>>,
    inverse: Vec<f64>,
}

impl Fit {
    fn new(c: &[Vec<i64>]) -> Fit {
        let adjoint =
            |c: &Vec<i64>| (0..256).map(|j| if j == 0 { c[0] } else { -c[256 - j] } as f64).collect();
        let mut fit = Fit { adjoints: c.iter().map(adjoint).collect(), inverse: vec![0.0; 256] };
        fit.inverse[0] = 1.0;
        // The sum of each c_i times its adjoint is real at each root of X^256 + 1, where it is inverted.
        let d = fit.nearest(&c.iter().map(|c| c.iter().map(|&v| v as f64).collect()).collect::<Vec<_>>());
        let cos = |k: usize, j: usize| (std::f64::consts::PI * ((2 * k + 1) * j % 512) as f64 / 256.0).cos();
        let at: Vec<f64> = (0..256).map(|k| (0..256).map(|j| d[j] * cos(k, j)).sum()).collect();
        fit.inverse = (0..256).map(|j| (0..256).map(|k| cos(k, j) / at[k]).sum::<f64>() / 256.0).collect();
        fit
    }

    /// The k whose multiples c_i k lie nearest to the targets.
    fn nearest(&self, targets: &[Vec<f64>]) -> Vec<f64> {
        let mut sum = vec![0.0; 256];
        for (adjoint, target) in self.adjoints.iter().zip(targets) {
            sum.iter_mut().zip(times(adjoint, target)).for_each(|(s, v)| *s += v);
        }
        times(&sum, &self.inverse)
    }
}

/// The transform of a polynomial with small coefficients.
fn transform(a: &[i64]) -> Poly {
    let mut hat = std::array::from_fn(|j| of_signed(a[j]));
    ntt(&mut hat);
    hat
}

/// The transforms of small F and G with c_0 G - c_1 F = 1: multiples of (c_0, c_1) leave the large pair, top bits first.
fn small_bezout(c: &[Vec<i64>]) -> [Poly; 2] {
    let big = |a: &[i64]| -> Vec<BigInt> { a.iter().map(|&v| BigInt::from(v)).collect() };
    let (mut pair, fit) = (bezout(&big(&c[0]), &big(&c[1])).unwrap(), Fit::new(&c[..2]));
    let small = |a: &[BigInt], shift: u64| -> Vec<i64> {
        a.iter().map(|v| i64::try_from(v >> shift).unwrap()).collect()
    };
    loop {
        let shift = pair.iter().flatten().map(|v| v.bits()).max().unwrap().saturating_sub(40);
        let top = pair.each_ref().map(|a| small(a, shift).iter().map(|&v| v as f64).collect());
        let k: Vec<i64> = fit.nearest(&top).iter().map(|v| v.round() as i64).collect();
        if k.iter().all(|&v| v == 0) {
            return pair.map(|a| transform(&small(&a, 0)));
        }
        for i in 0..2 {
            pair[i].iter_mut().zip(times(&c[i], &k)).for_each(|(a, v)| *a -= BigInt::from(v) << shift);
        }
    }
}

/// The transform of row r of w. G u_0 - F u_1 is w + k for a small k, so each u_i - c_i (w + k) = m'_i - c_i k holds
/// over the integers. Least squares give k nearly, and steps toward the range of m' give the rest.
fn row_of(passes: &[Pass], c: &[Vec<i64>], [f, g]: &[Poly; 2], r: usize) -> Option<Poly> {
    let mut near = product(g, &passes[0].shown[r]);
    sub_product(&mut near, f, &passes[1].shown[r]);
    let left = |pass: &Pass| {
        let mut left = pass.shown[r];
        sub_product(&mut left, &pass.c, &near);
        coefficients(left).iter().map(|&v| v as f64).collect()
    };
    let (mut m, fit): (Vec<Vec<f64>>, Fit) = (passes.iter().map(left).collect(), Fit::new(c));
    let mut k = vec![0.0; 256];
    for step in 0..100 {
        let beyond = |v: &f64| if step == 0 { v + 0.5 } else { 8.0 * (v - v.clamp(-9.0, 8.0)) };
        let by = fit.nearest(&m.iter().map(|m| m.iter().map(beyond).collect()).collect::<Vec<_>>());
        for i in 0..passes.len() {
            let real: Vec<f64> = c[i].iter().map(|&v| v as f64).collect();
            m[i].iter_mut().zip(times(&real, &by)).for_each(|(m, v)| *m -= v);
        }
        k.iter_mut().zip(&by).for_each(|(k, v)| *k -= v);
        let whole = transform(&k.iter().map(|v| v.round() as i64).collect::<Vec<_>>());
        let w = std::array::from_fn(|p| sub(near[p], whole[p]));
        if passes.iter().all(|pass| explains(&w, pass, r)) {
            return Some(w);
        }
    }
    None
}

fn key() -> Dealt {
    deal(Shape { t: 2, n: 3, m: 3, h: 1, k: 1, same: false }, "true")
}

#[test]
fn helpers_on_another_matrix_give_the_key_to_the_coordinator() {
    let mut dealt = key();
    let other = other_matrix(&dealt.public);
    let (seen, attempts) = passes(&mut dealt, other, PASSES);
    assert!(attempts <= 70 && seen.iter().all(|pass| !pass.signed));
    let c: Vec<Vec<i64>> = seen.iter().map(|pass| coefficients(pass.c)).collect();
    let pair = small_bezout(&c);
    let rows: Vec<Poly> = (0..6).map(|r| row_of(&seen, &c, &pair, r).unwrap()).collect();
    let other = other_matrix(&dealt.public);
    let (a, b) = (&dealt.public.stock().a.rows, &other.stock().a.rows);
    let mut hat = [[0u32; 256]; 5];
    for p in 0..256 {
        let row = |r: usize| (0..5).map(|i| sub(a[r][i][p], b[r][i][p])).chain([rows[r][p]]).collect();
        let s = solve((0..6).map(row).collect(), 5).unwrap();
        (0..5).for_each(|i| hat[i][p] = s[i][0]);
    }
    hat.iter_mut().for_each(intt);
    assert!(hat.concat() == dealt.s1);
}

// The twin: on the key's own matrix each pass signs and shows m' alone, which another matrix never does.
#[test]
fn on_one_matrix_a_pass_shows_the_small_mask_alone() {
    let mut dealt = key();
    let p = &dealt.public;
    let (same, other) = (Public::new(p.rho(), p.t(), &p.kid(), p.shape()).unwrap(), other_matrix(p));
    let small = |pass: &Pass| (0..6).filter(|&r| explains(&[0; 256], pass, r)).count();
    assert!(passes(&mut dealt, same, 20).0.iter().all(|pass| pass.signed && small(pass) == 6));
    assert!(passes(&mut dealt, other, 20).0.iter().all(|pass| small(pass) == 0));
}
