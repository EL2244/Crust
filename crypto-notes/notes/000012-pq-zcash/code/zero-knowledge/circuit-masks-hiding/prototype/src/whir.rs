//! WHIR for a vector of 2^m cells, whose last K index bits pick the words.
use crate::field::*;
use crate::hash::*;
use crate::ntt::*;

pub const K: usize = 7;
const FOLD: usize = 4; // folds in each later phase
pub const SAMPLES: usize = 2;
const LOG_RATE: [usize; 3] = [3, 5, 7];
pub const QUERIES: [usize; 3] = [80, 47, 33];
/// Bits of proof of work before each fold and before the queries; see params.py.
const GRIND_FOLD: usize = 4;
const GRIND_QUERY: usize = 16;
pub fn leaves0(m: usize) -> usize {
    1 << (m - K + LOG_RATE[0])
}
pub fn commit(cells: &[F], rng: Option<&mut Rng>, ch: Option<&mut Prover>) -> Tree {
    let m = cells.len().trailing_zeros() as usize;
    Tree::commit(encode(1 << K, cells.len() >> K, |c, j| cells[j << K | c], leaves0(m), F::ONE), rng, ch)
}
/// The value of a column, or of its next view, at a suffix of r.
pub struct Claim {
    pub offset: usize,
    pub logh: usize,
    pub next: bool,
}
/// The point (..., xi^4, xi^2, xi).
pub fn sample_point(xi: E, m: usize) -> Vec<E> {
    let mut v = vec![xi];
    for i in 1..m {
        v.push(v[i - 1] * v[i - 1])
    }
    v.reverse();
    v
}
/// The batched weight of cell (block b, residue j) is the sum over these pairs of a[b] u[j]. The pairs are: values, the
/// three parts of next views (the same block, the block before, the repeated last row), and the samples.
pub fn weights(m: usize, claims: &[Claim], r: &[E], samples: &[E], gamma: E) -> Vec<(Vec<E>, Vec<E>)> {
    let low = eq_table(&r[r.len() - K..]);
    let (last, only) = (low.len() - 1, |j: usize| {
        let mut u = vec![E::ZERO; 1 << K];
        u[j] = low[low.len() - 1];
        u
    });
    let mut w: Vec<_> = [low.clone(), [&[E::ZERO], &low[..last]].concat(), only(0), only(last)]
        .into_iter()
        .map(|u| (vec![E::ZERO; 1 << (m - K)], u))
        .collect();
    let g = powers(gamma, claims.len() + samples.len());
    let mut high = std::collections::BTreeMap::new();
    for (c, &g) in claims.iter().zip(&g) {
        let h = high.entry(c.logh).or_insert_with(|| eq_table(&r[r.len() - c.logh..r.len() - K]));
        let b = c.offset >> K;
        for (i, &x) in h.iter().enumerate() {
            let y = x * g;
            if !c.next {
                w[0].0[b + i] = y
            } else {
                w[1].0[b + i] = y;
                if i + 1 < h.len() { w[2].0[b + i + 1] = y } else { w[3].0[b + i] = y }
            }
        }
    }
    for (&xi, &g) in samples.iter().zip(&g[claims.len()..]) {
        let p = sample_point(xi, m);
        w.push((eq_table(&p[..m - K]).iter().map(|&x| x * g).collect(), eq_table(&p[m - K..])))
    }
    w
}
/// The sum of the blocks under the weights a.
pub fn add_blocks(cells: &[F], a: &[E]) -> Vec<E> {
    let mut s = [EV::zero(); 1 << (K - 4)];
    for (block, &x) in cells.chunks(1 << K).zip(a) {
        if x != E::ZERO {
            let x = x.wide();
            for (s, c) in s.iter_mut().zip(block.chunks(16)) {
                *s = *s + x.times(V::from(|k| c[k]))
            }
        }
    }
    s.iter().flat_map(|x| (0..16).map(|k| x.lane(k))).collect()
}
/// k rounds of the sumcheck for the sum of the inner products, binding the top bit of each run of 2^k entries first.
fn fold_rounds(pairs: &mut [(Vec<E>, Vec<E>)], k: usize, grind: usize, ch: &mut Prover) -> Vec<E> {
    (0..k)
        .map(|i| {
            let h = 1 << (k - 1 - i);
            let mut s = [E::ZERO; 2];
            for (a, b) in pairs.iter() {
                for (a, b) in a.chunks(2 * h).zip(b.chunks(2 * h)) {
                    for j in 0..h {
                        s[0] = s[0] + a[j] * b[j];
                        s[1] = s[1] + (a[j + h] + a[j + h] - a[j]) * (b[j + h] + b[j + h] - b[j])
                    }
                }
            }
            ch.send_ext(&s);
            ch.grind(grind);
            let z = ch.challenge();
            for (a, b) in pairs.iter_mut() {
                for v in [a, b] {
                    *v = v.chunks(2 * h).flat_map(|c| (0..h).map(move |j| c[j] + z * (c[j + h] - c[j]))).collect()
                }
            }
            z
        })
        .collect()
}
fn check_rounds(claim: &mut E, k: usize, grind: usize, ch: &mut Verifier) -> Check<Vec<E>> {
    (0..k)
        .map(|_| {
            let s = ch.recv_ext(2)?;
            ch.grind(grind)?;
            let (z, a, b, c) = (ch.challenge(), s[0], *claim - s[0], s[1]);
            *claim = a + z * (b - a) + (z * (z - E::ONE) * (a + c - b - b)).halve(1);
            Ok(z)
        })
        .collect()
}
pub struct Opening {
    pub samples: Vec<E>,
    pub gamma: E,
    pub rho: Vec<E>,
    pub queries: Vec<F>,
    pub folded: Vec<E>,
}
fn point(n: usize, x: usize) -> F {
    pow(F::root(n.trailing_zeros() as usize), x as u64)
}

pub fn open(cells: &[F], tree: &Tree, claims: &[Claim], r: &[E], ch: &mut Prover) -> Opening {
    let m = cells.len().trailing_zeros() as usize;
    let samples = ch.challenges(SAMPLES);
    for &xi in &samples {
        let p = sample_point(xi, m);
        ch.send_ext(&[dot(&add_blocks(cells, &eq_table(&p[..m - K])), &eq_table(&p[m - K..]))])
    }
    let gamma = ch.challenge();
    let w = weights(m, claims, r, &samples, gamma);
    let mut pairs: Vec<_> = w.iter().map(|(a, u)| (add_blocks(cells, a), u.clone())).collect();
    let rho = fold_rounds(&mut pairs, K, GRIND_FOLD, ch);
    let e: Vec<EV> = eq_table(&rho).chunks(16).map(|c| EV::from(|k| c[k])).collect();
    let y: Vec<E> = cells
        .chunks(1 << K)
        .map(|b| b.chunks(16).zip(&e).fold(EV::zero(), |s, (c, &x)| s + x.times(V::from(|k| c[k]))).sum())
        .collect();
    let weight = (0..y.len())
        .map(|b| {
            w.iter().zip(&pairs).fold(E::ZERO, |s, ((a, _), u)| if a[b] == E::ZERO { s } else { s + a[b] * u.1[0] })
        })
        .collect();
    let mut out = Opening { samples, gamma, rho, queries: vec![], folded: y.clone() };
    let (mut pair, mut previous) = ([(y, weight)], None);
    for phase in 0.. {
        let (y, weight): &mut (Vec<E>, Vec<E>) = &mut pair[0];
        let (old, m): (&Tree, usize) = (previous.as_ref().unwrap_or(tree), y.len().trailing_zeros() as usize);
        let last = m <= 2 * FOLD;
        let (mut new, mut samples) = (None, vec![]);
        if last {
            ch.send_ext(y)
        } else {
            new = Some(Tree::commit(
                encode(
                    D << FOLD,
                    y.len() >> FOLD,
                    |c, j| y[(j << FOLD) + c / D].0[c % D],
                    1 << (m - FOLD + LOG_RATE[phase + 1]),
                    F::ONE,
                ),
                None,
                Some(ch),
            ));
            for _ in 0..SAMPLES {
                let e = eq_table(&sample_point(ch.challenge(), m));
                ch.send_ext(&[dot(y, &e)]);
                samples.push(e)
            }
        }
        ch.grind(GRIND_QUERY);
        let q = ch.queries(QUERIES[phase], old.code.n);
        let xs: Vec<F> = q.iter().map(|&x| point(old.code.n, x)).collect();
        old.open(&q, ch);
        if phase == 0 {
            out.queries = xs.clone()
        }
        if last {
            fold_rounds(&mut pair, m, 0, ch);
            break;
        }
        let g = powers(ch.challenge(), 1 + SAMPLES + q.len());
        for (e, &g) in samples.iter().zip(&g[1..]) {
            for (w, &e) in weight.iter_mut().zip(e) {
                *w = *w + g * e
            }
        }
        let mut lanes: Vec<EV> = weight.chunks(16).map(|c| EV::from(|k| c[k])).collect();
        for (&x, g) in xs.iter().zip(&g[1 + SAMPLES..]) {
            let (mut p, step, g) = (V::from(|k| pow(x, k as u64)), pow(x, 16), g.wide());
            for w in &mut lanes {
                *w = *w + g.times(p);
                p = p.scale(step)
            }
        }
        *weight = lanes.iter().flat_map(|w| (0..16).map(|k| w.lane(k))).collect();
        fold_rounds(&mut pair, FOLD, GRIND_FOLD, ch);
        previous = new
    }
    out
}

pub fn check(first: &Commitment, m0: usize, claims: &[Claim], values: &[E], r: &[E], ch: &mut Verifier) -> Check<()> {
    let samples = ch.challenges(SAMPLES);
    let answers = ch.recv_ext(SAMPLES)?;
    let g0 = powers(ch.challenge(), claims.len() + SAMPLES);
    let mut claim = dot(&g0, &[values, &answers].concat());
    let mut points: Vec<(E, Vec<E>)> =
        samples.iter().zip(&g0[claims.len()..]).map(|(&xi, &g)| (g, sample_point(xi, m0))).collect();
    let mut queries: Vec<(E, F, usize)> = vec![];
    let mut rho = check_rounds(&mut claim, K, GRIND_FOLD, ch)?;
    let (mut at, mut m, mut previous) = (rho.clone(), m0 - K, None);
    for phase in 0.. {
        let (old, last): (&Commitment, bool) = (previous.as_ref().unwrap_or(first), m <= 2 * FOLD);
        let (mut y, mut new, mut samples) = (vec![], None, vec![]);
        if last {
            y = ch.recv_ext(1 << m)?
        } else {
            new = Some(Commitment::receive(false, D << FOLD, 1 << (m - FOLD + LOG_RATE[phase + 1]), ch)?);
            for _ in 0..SAMPLES {
                let p = sample_point(ch.challenge(), m);
                samples.push((p, ch.recv_ext(1)?[0]))
            }
        }
        ch.grind(GRIND_QUERY)?;
        let q = ch.queries(QUERIES[phase], old.n);
        let e = eq_table(&rho);
        let folded: Vec<E> = old
            .open(&q, ch)?
            .iter()
            .map(|leaf| {
                if phase == 0 {
                    leaf.iter().zip(&e).fold(E::ZERO, |s, (&x, w)| s + w.scale(x))
                } else {
                    dot(&words(leaf), &e)
                }
            })
            .collect();
        if last {
            ensure(
                q.iter().zip(&folded).all(|(&x, &v)| horner::<E, E>(&y, E::lift(point(old.n, x))) == v),
                "last word",
            )?;
            let top = check_rounds(&mut claim, m, 0, ch)?;
            at = [top.clone(), at].concat();
            let mut w = points.iter().fold(E::ZERO, |s, (g, p)| s + *g * eq(p, &at[..p.len()]));
            for &(g, x, len) in &queries {
                let mut x = x;
                w = w + at[..len].iter().rev().fold(g, |a, &y| {
                    let f = E::ONE + y.scale(x - F::ONE);
                    x = x * x;
                    a * f
                })
            }
            let mut shared = std::collections::BTreeMap::new();
            for (c, &g) in claims.iter().zip(&g0) {
                let (head, tail) = at.split_at(m0 - c.logh);
                let s = *shared.entry((c.logh, c.next)).or_insert_with(|| {
                    let r = &r[r.len() - c.logh..];
                    if c.next { shifted_eq(r, tail) } else { eq(r, tail) }
                });
                w = w + head
                    .iter()
                    .enumerate()
                    .fold(g * s, |a, (i, &y)| a * if c.offset >> (m0 - 1 - i) & 1 == 1 { y } else { E::ONE - y })
            }
            return ensure(w * dot(&y, &eq_table(&top)) == claim, "last claim");
        }
        let g = powers(ch.challenge(), 1 + SAMPLES + q.len());
        for ((p, v), &g) in samples.into_iter().zip(&g[1..]) {
            claim = claim + g * v;
            points.push((g, p))
        }
        for ((&x, &v), &g) in q.iter().zip(&folded).zip(&g[1 + SAMPLES..]) {
            claim = claim + g * v;
            queries.push((g, point(old.n, x), m))
        }
        rho = check_rounds(&mut claim, FOLD, GRIND_FOLD, ch)?;
        at = [rho.clone(), at].concat();
        m -= FOLD;
        previous = new
    }
    unreachable!()
}
/// The extension, at y, of the weights that give a next view at r.
fn shifted_eq(r: &[E], y: &[E]) -> E {
    let mut s = r.iter().zip(y).fold(E::ONE, |a, (&r, &y)| a * r * y);
    for k in 0..r.len() {
        s = s + eq(&r[..k], &y[..k])
            * (E::ONE - r[k])
            * y[k]
            * (k + 1..r.len()).fold(E::ONE, |a, i| a * r[i] * (E::ONE - y[i]))
    }
    s
}
