//! What a batch sends, on polynomials that vanish at the points, lies in the span of what the coins alone give.
#![allow(missing_docs, dead_code)]
mod common;
use common::Rng;
use glaze_proof::hash::{Hasher, Transcript};
use glaze_proof::poly::from_roots;
use glaze_proof::{Fp, pcs};
fn reduce(basis: &[(usize, Vec<Fp>)], mut v: Vec<Fp>) -> Vec<Fp> {
    for (c, b) in basis {
        let f = v[*c];
        if f != Fp::ZERO {
            for t in 0..v.len() {
                v[t] -= f * b[t];
            }
        }
    }
    v
}
#[test]
fn rank() {
    let mut r = Rng(9);
    let (mut good, mut bad) = (0, 0);
    for it in 0..40u64 {
        let (mu, beta) = (2 + r.below(5) as usize, 1 + r.below(4) as usize);
        let lp = 1 + r.below(mu as u64) as usize;
        let (q, eta) = (1 + r.below(5) as usize, 1 + r.below(6) as usize);
        let degs: Vec<usize> = (0..1 + r.below(7))
            .map(|_| if r.below(2) == 0 { mu + lp - 1 } else { mu + lp + r.below(14) as usize })
            .collect();
        let sh = pcs::Shape::new(&degs, mu, beta, lp, q, eta, 6);
        let hs = pcs::Hashers {
            leaf: Hasher::new(b"l", 32),
            node: Hasher::new(b"n", 32),
            salt: (it % 2 * 8) as usize,
        };
        let pts: Vec<Fp> = (0..lp).map(|_| r.fp()).collect();
        let g: Vec<Vec<Fp>> = (0..eta).map(|_| (0..sh.nr).map(|_| r.fp()).collect()).collect();
        let pos: Vec<usize> = (0..q).map(|i| 11 * i + it as usize % 7).collect();
        let send = |polys: &[Vec<Fp>], n: u64| {
            let mut t = Transcript::new(b"c");
            t.absorb_number(b"i", n);
            let mut b = pcs::commit(&sh, polys, &mut t.stream(b"s"), &hs);
            b.set_test(&sh, &g);
            let ((v, vbar), (cols, _, _)) = (b.evals(&sh, &pts), b.open(&sh, &pos, &hs));
            [b.test.clone(), v, vbar, cols].concat()
        };
        let zero = vec![Vec::new(); degs.len()];
        let dim = send(&zero, 0).len();
        let mut basis: Vec<(usize, Vec<Fp>)> = vec![];
        for n in 0..dim as u64 + 4 {
            let v = reduce(&basis, send(&zero, n));
            if let Some(c) = v.iter().position(|x| *x != Fp::ZERO) {
                let i = v[c].inverse();
                basis.push((c, v.iter().map(|x| *x * i).collect()));
            }
        }
        let z = from_roots(&pts);
        let polys: Vec<Vec<Fp>> = degs
            .iter()
            .map(|&d| {
                let mut o = vec![Fp::ZERO; d + 1];
                for i in 0..=d - lp {
                    let a = r.fp();
                    for j in 0..=lp {
                        o[i + j] += a * z[j];
                    }
                }
                o
            })
            .collect();
        if reduce(&basis, send(&polys, 77777)).iter().all(|x| *x == Fp::ZERO) { good += 1 } else { bad += 1 }
    }
    assert_eq!((good, bad), (40, 0));
}
