//! End batching (Lemma B11): six claims with eight terms become the incoming claim of the switch.
use crate::field::*;
use crate::layout::*;
use crate::oracle::*;
use base::need;

/// The claim for the switch: the weights nu^m w_m eq(xi, .), and the 32 sums.
pub struct Switch {
    pub weights: Vec<(K, Weight)>,
    pub xi: [K; 6],
    pub sums: Vec<K>,
}

fn halve(v: &mut Vec<K>, r: K) {
    let h = v.len() / 2;
    for i in 0..h {
        let d = v[i] + v[i + h];
        v[i] += r * d;
    }
    v.truncate(h);
}
fn split(r: &[K]) -> ([K; 6], [K; 5]) {
    ([r[7], r[6], r[5], r[2], r[1], r[0]], [r[3], r[4], r[8], r[9], r[10]])
}

pub fn check(t: &mut Reader, claims: Vec<Pending>) -> Option<Switch> {
    let mu = powers(t.coin(3), claims.len());
    let mut r = vec![];
    let v = rounds(t, 11, claims.iter().zip(&mu).map(|(c, m)| c.v * *m).sum(), &mut r);
    let terms: Vec<(K, Term)> =
        claims.into_iter().zip(mu).flat_map(|(c, m)| c.terms.into_iter().map(move |x| (m, x))).collect();
    let (a, e) = (t.read(terms.len()), eq_top(&r));
    if !need("seal.batch", terms.iter().zip(&a).map(|((m, x), a)| *m * *a * dot(&x.u, &e)).sum::<K>() == v) {
        return None;
    }
    let nu = powers(t.coin(3), a.len());
    let (xi, c) = split(&r);
    let sums = t.read(32);
    if !need("seal.switch", dot(&eq_top(&c), &sums) == dot(&nu, &a)) {
        return None;
    }
    Some(Switch { weights: nu.into_iter().zip(terms).map(|(n, x)| (n, x.1.w)).collect(), xi, sums })
}

/// claims: for each claim, its terms as (weights on the cube, fold of the table). Returns nu, xi and the combined fold,
/// which refold may replace (tests).
pub fn prove(
    t: &mut impl Channel,
    claims: Vec<Vec<(Vec<K>, Vec<K>)>>,
    refold: impl FnOnce(K) -> Option<Vec<K>>,
) -> (K, [K; 6], Vec<K>) {
    let mu = powers(t.coin(3), claims.len());
    let mut p: Vec<(Vec<K>, Vec<K>)> = claims
        .into_iter()
        .zip(mu)
        .flat_map(|(c, m)| c.into_iter().map(move |(u, s)| (u.iter().map(|x| *x * m).collect(), s)))
        .collect();
    let folds: Vec<Vec<K>> = p.iter().map(|x| x.1.clone()).collect();
    let mut r = vec![];
    for i in 0..11 {
        let (h, mut m) = (CUBE >> (i + 1), [K::ZERO; 2]);
        for (u, s) in &p {
            for j in 0..h {
                m[0] += u[j] * s[j];
                m[1] += (u[j] + u[j + h]) * (s[j] + s[j + h]);
            }
        }
        t.send(&mut m);
        r.push(t.coin(1));
        for (u, s) in &mut p {
            halve(u, r[i]);
            halve(s, r[i]);
        }
    }
    t.send(&mut p.iter().map(|x| x.1[0]).collect::<Vec<_>>());
    let nu = t.coin(3);
    let mut s = vec![K::ZERO; CUBE];
    for (f, n) in folds.iter().zip(powers(nu, p.len())) {
        for (o, x) in s.iter_mut().zip(f) {
            *o += n * *x;
        }
    }
    let s = refold(nu).unwrap_or(s);
    let (xi, _) = split(&r);
    let e = eq_low(&xi);
    t.send(
        &mut (0..32)
            .map(|c| (0..64).map(|g| e[g] * s[64 * (g / 8 * 4 + c / 8) + g % 8 * 8 + c % 8]).sum())
            .collect::<Vec<K>>(),
    );
    (nu, xi, s)
}
