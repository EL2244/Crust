//! The prover's steps 10 and 11, and P0 to P2 at a pinned last level.
use crate::channel::*;
use crate::commit::*;
use crate::prove::{Fault, Laps};
use crate::shape::*;
use crate::verify::{basis_change, coordinates, query_bits};
use prover::field::*;
use prover::hash::{grind, h};
use prover::pcs::{columns, omega_fast, tensor, weights};
use prover::verify::dot;
use std::arch::x86_64::*;

/// The seeds (y_j, a_j) and the polynomial g.
pub struct Pinned {
    seeds: Vec<u64>,
    pub g: Vec<u64>,
}
impl Pinned {
    /// the coefficients y_j a_j^i of the multipliers, at j w + i
    fn multipliers(seeds: &[u64], w: usize, slack: usize) -> Vec<u64> {
        let mut z = vec![0; (w << lg(seeds.len() / 2)) + slack];
        for (o, s) in z.chunks_mut(w).zip(seeds.chunks(2)) {
            o[0] = s[0];
            for i in 1..w {
                o[i] = kmul(o[i - 1], s[1]);
            }
        }
        z
    }
}
/// values on the first 2^m points of a polynomial with n roots, spread evenly over the strata of the last level
fn vanishing(sh: &Shape, m: usize, n: usize) -> Vec<u64> {
    let v = sh.lv[sh.last()];
    let root = |i: usize| ((i % v.t << v.d) + (i / v.t * 11 + 5) % (1 << v.d)) as u64;
    (0..1 << m).map(|x| (0..n).fold(1, |s, i| kmul(s, omega_fast(x ^ root(i))))).collect()
}
/// Step P0 for the table msg, whose positions have stride words: the rows, then U_0 if there is one more.
pub fn pin(ch: &mut Channel, sh: &Shape, msg: &[u64], stride: usize) -> Pinned {
    let (rho, w, m) = (sh.pin.unwrap().rho, sh.pw(), lg(sh.len_g()));
    let seeds: Vec<u64> = ch.tr.squeeze(&mut ch.c, 2 * rho).iter().take(2 * rho).map(|x| x.v()).collect();
    let (z, u) = (values(&Pinned::multipliers(&seeds, w, 0), w, m), values(msg, stride, m));
    let at = |(a, b): (&[u64], &[u64])| unsafe {
        kred(a.iter().zip(b).fold(_mm_setzero_si128(), |s, (x, y)| _mm_xor_si128(s, kwide(*x, *y)))) ^ b.get(w).unwrap_or(&0)
    };
    let mut g: Vec<u64> = z.chunks(w).zip(u.chunks(stride)).map(at).collect();
    if ch.hooks.fault == Fault::FalsePin {
        g.iter_mut().zip(vanishing(sh, m, sh.len_g() - 1)).for_each(|(a, b)| *a ^= b);
    }
    interpolate(&mut g, 0);
    g.truncate(sh.len_g());
    Pinned { seeds, g }
}
fn tensor_at(mut s: F, m: usize) -> Vec<F> {
    let mut t = vec![F::ONE; 1 << m];
    for b in 0..m {
        for i in 0..1 << b {
            t[i + (1 << b)] = t[i] * s;
        }
        s = s * s + s;
    }
    t
}

/// Proves <f, a> = c, where f is the fold of the table msg under the commitment cm.
pub fn run(
    ch: &mut Channel,
    sh: &Shape,
    level: u64,
    mut f: Vec<F>,
    mut a: Vec<F>,
    mut cm: Commit,
    mut msg: Vec<u64>,
    mut dim: usize,
    mut hide: Hiding,
    mut pinned: Option<Pinned>,
    laps: &mut Laps,
) -> Option<()> {
    for (l, lv) in sh.lv.iter().enumerate() {
        let (m, format) = (sh.m(l), Format::of(sh, l, level));
        let flat: Vec<u64> = f.iter().flat_map(|x| x.0).chain([0; 8]).collect();
        let (mut next, mut sample) = (None, vec![]);
        let w = if l < sh.last() {
            let c = commit(&flat, Format::of(sh, l + 1, level), sh.m(l + 1), sh.dim(l + 1), &Hiding::none());
            ch.words(&c.root);
            next = Some(c);
            if sh.pinned(l + 1).is_some() {
                pinned.insert(pin(ch, sh, &flat, sh.pw())).g.clone()
            } else {
                sample = tensor_at(ch.challenge(), m);
                dot(&f, &sample).0.to_vec()
            }
        } else if let Some(p) = sh.pin {
            // step P1
            let u: Vec<F> = ch.plain_rounds(&mut a, &mut f, p.mm, true)?.iter().map(|r| (F::ONE + *r).inv()).collect();
            let n = sh.nfin >> p.mm;
            if let Fault::FalseFold(_) = ch.hooks.fault {
                (f[n - 2], f[n - 1]) = (f[n - 2] + a[n - 1], f[n - 1] + a[n - 2]);
            }
            let zeta = ch.send(&f[..n]);
            (zeta.0[2] != 0).then_some(())?;
            let change = basis_change(zeta);
            let at = |(x, v): (usize, &[u64])| {
                let e = coordinates(
                    &change,
                    u.iter().enumerate().fold(F([v[0], v[1], v[2]]), |s, (b, i)| s * (*i + F::k(omega_fast(x as u64 >> b)))),
                );
                let y = omega_fast(x as u64 >> p.mm);
                e[0] ^ kmul(y, e[1] ^ kmul(y, e[2]))
            };
            let mut g2: Vec<u64> = values(&flat, 3, sh.mp()).chunks(3).enumerate().map(at).collect();
            if ch.hooks.fault == Fault::WrongSecondPolynomial {
                g2.iter_mut().zip(vanishing(sh, sh.mp(), sh.len_g2() - 1)).for_each(|(a, b)| *a ^= b);
            }
            interpolate(&mut g2, 0);
            g2.truncate(sh.len_g2());
            if ch.hooks.fault == Fault::FalseFold(true) {
                let t = tensor_at(zeta, lg(n));
                let e = coordinates(&change, u.iter().fold(a[n - 1] * t[n - 2] + a[n - 2] * t[n - 1], |s, x| s * *x));
                [e[0], e[1] ^ e[2], e[2]].iter().enumerate().for_each(|(i, e)| g2[(i + 1 << p.mm) - 1] ^= e);
            }
            g2
        } else {
            flat[..3 * sh.nfin].to_vec()
        };
        laps.lap("commit");
        let cut = w.len() - w.len() % 8;
        ch.words(&w[..cut]);
        let mut block: [u64; 8] = std::array::from_fn(|i| *w.get(cut + i).unwrap_or(&0));
        let (t, st) = (ch.tr.next_tweak(), std::array::from_fn(|i| ch.tr.st[i].v()));
        block[7] = grind(t, &st, &block, lv.g)?;
        while ch.hooks.fault == Fault::NoGrinding(l) && h(t, &st, &block)[0].trailing_zeros() != lv.g - 1 {
            block[7] += 1;
        }
        ch.proof.extend(w[cut..].iter().chain([&block[7]]));
        if let Some(r) = ch.hooks.replay.get(ch.proof.len() - 1 - (w.len() - cut)..ch.proof.len()) {
            block[..r.len() - 1].copy_from_slice(&r[..r.len() - 1]);
            block[7] = r[r.len() - 1];
        }
        ch.tr.fresh(&mut ch.c, &block);
        laps.lap("grind");
        let (bits, gamma) = query_bits(&mut ch.c, &mut ch.tr, lv);
        let xs: Vec<u64> = (0..lv.t).map(|j| (0..lv.d).fold((j as u64) << lv.d, |s, i| s | bits[j * lv.d + i].v() << i)).collect();
        let opened = cm.columns(&msg, m, dim, &xs);
        let start = ch.proof.len();
        for (x, column) in xs.iter().zip(&opened) {
            ch.proof.extend(hide.opened(format, *x, column));
            cm.path(*x, &mut ch.proof);
        }
        if l == 0 {
            (ch.hooks.points, ch.hooks.columns, ch.hooks.opening) = (xs.clone(), opened.clone(), (start, ch.proof.len()));
        }
        let gamma = &powers_of(gamma.v, lv.t + 1)[1..];
        if let Some(p) = sh.pinned(l) {
            // step P2: rounds over the rows i, then over the entries of h and of the components of g, g2 and the folded multiplier
            let (pin, pw, mp) = (pinned.as_ref().unwrap(), sh.pw(), sh.mp());
            let (lw, na) = (lg(pw), mp - p.mm);
            let points: Vec<Vec<u64>> = xs.iter().map(|&x| tensor(x, lg(p.rho))).collect();
            let z = columns(
                &Pinned::multipliers(&pin.seeds, 1 << lw, 8),
                1 << lw,
                &points.iter().map(|t| &t[..]).collect::<Vec<_>>(),
                1 << lg(p.rho),
            );
            let entry = |i: usize| {
                (gamma[i >> lw].mulk(if i % (1 << lw) < pw { opened[i >> lw][i % (1 << lw)] } else { 0 }), F::k(z[i >> lw][i % (1 << lw)]))
            };
            let (mut u, mut z): (Vec<F>, Vec<F>) = (0..lv.t << lw).map(entry).unzip();
            let over_rows = ch.plain_rounds(&mut u, &mut z, lw, false)?;
            let scale = over_rows.iter().fold(F::ONE, |s, x| s * *x);
            let folded = |s: &[u64]| over_rows.iter().fold((F::k(s[0]), s[1]), |(v, a), r| (v * (F::ONE + *r + r.mulk(a)), kmul(a, a))).0;
            let c: Vec<F> = pin.seeds.chunks(2).map(folded).collect();
            let (t1, t2) = (weights(&xs, &gamma[..lv.t], mp, lv.d), weights(&xs, &u, mp, lv.d));
            a.resize(1 << na, F::ZERO);
            f.resize(1 << na, F::ZERO);
            f.iter_mut().for_each(|e| *e = *e * scale);
            let by_component = (0..1usize << mp).map(|i| (i >> na) + ((i & ((1 << na) - 1)) << p.mm));
            for i in by_component.clone() {
                a.push(t1[i]);
                f.push(scale * F([*pin.g.get(i).unwrap_or(&0), *w.get(i).unwrap_or(&0), 0]));
            }
            for i in by_component {
                a.push(t2[i]);
                f.push(*c.get(i).unwrap_or(&F::ZERO));
            }
            ch.plain_rounds(&mut a, &mut f, na, false)?;
        } else {
            let sampled = !sample.is_empty() as usize;
            a.iter_mut().zip(weights(&xs, &gamma[sampled..sampled + lv.t], m, lv.d)).for_each(|(e, u)| *e += u);
            a.iter_mut().zip(&sample).for_each(|(e, t)| *e += gamma[0] * *t);
            ch.plain_rounds(&mut a, &mut f, if l < sh.last() { sh.lv[l + 1].k } else { m }, false)?;
        }
        if let Some(c) = next {
            (cm, msg, dim, hide) = (c, flat, sh.dim(l + 1), Hiding::none());
        }
        laps.lap("open");
    }
    Some(())
}
