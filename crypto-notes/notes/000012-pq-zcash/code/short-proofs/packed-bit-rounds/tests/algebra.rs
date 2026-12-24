//! Sections A to C against their definitions.
use prover::{block::*, field::*, hash::*, verify::dot};
use skew::{conj::*, twist::*};

fn rnd(s: u64, n: usize) -> Vec<F> {
    prg(&[s, 1, 2, 3], 0, 3 * n).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect()
}
fn slow(x: F, e: i32) -> F {
    x.frob(e.rem_euclid(192) as usize)
}
/// The twisted sum by Lemma 1(a).
fn twisted(s: &[i32], tau: &[F], u: &[F]) -> F {
    if s.is_empty() {
        return u[0];
    }
    let half = |e: usize| twisted(&s[1..], &tau[1..], &u.iter().skip(e).step_by(2).cloned().collect::<Vec<_>>());
    half(0) + tau[0] * slow(half(1), s[0])
}

#[test]
fn frobenius_tables() {
    let x = rnd(1, 1)[0];
    for e in -200..200 {
        assert_eq!(frob(x, e), slow(x, e));
    }
    for j in 0..64 {
        assert_eq!(conjugates(x)[j], slow(x, j as i32));
        assert_eq!(inverse_conjugates(x)[j], slow(x, -(j as i32)));
    }
}

#[test]
fn bits_from_conjugates() {
    // Lemma 3(e)
    let w = rnd(2, 1)[0].0[0];
    for i in 0..64 {
        assert_eq!(conjugates(F::k(kmul(dual_basis()[i], w))).iter().fold(F::ZERO, |s, x| s + *x), F::k(w >> i & 1));
    }
}

#[test]
fn conjugate_transform() {
    // Lemma 4
    let a = rnd(3, 1 << 14);
    for dual in [false, true] {
        let t = transform(&a, 11, dual);
        for w in [0, 10] {
            for j in 0..64 {
                assert_eq!(
                    t[w][j],
                    (0..64).fold(F::ZERO, |s, i| s + slow(a[256 * i + w], -(j as i32)).mulk(if dual {
                        dual_basis()[i]
                    } else {
                        1 << i
                    }))
                );
            }
        }
    }
}

#[test]
fn rounds_and_duality() {
    // Lemma 1
    let (u, tau, lam) = (rnd(4, 64), rnd(5, 6), rnd(6, 6));
    let mut t = Twisted::down(&tau, &u);
    assert_eq!(t.sum(), twisted(&DOWN, &tau, &u));
    for l in &lam {
        let (a, b) = t.halves();
        assert_eq!(t.sum(), a + t.tau[0] * slow(b, t.s[0]));
        t.fold(*l);
        assert_eq!(t.sum(), a + *l * b);
    }
    assert_eq!(t.v[0], dot(&phi(&lam), &u));
    let mut dual = vec![F::ZERO; 64];
    for j in 0..64 {
        dual[star(j)] = slow(u[j], j as i32);
    }
    let rev = |v: &[F]| v.iter().rev().cloned().collect::<Vec<_>>();
    assert_eq!(t.v[0], twisted(&UP, &rev(&lam), &dual));
    let mut t = Twisted::up(&lam, &u);
    for x in rev(&tau) {
        t.fold(x);
    }
    assert_eq!(t.v[0], twisted(&DOWN, &tau, &u));
}

#[test]
fn block_matrix() {
    // a weighted sum of rows of A z, B z, C z is the twisted sum of the table B
    let (sel, xi, xw, w) = (rnd(7, 3), rnd(8, 6), rnd(9, 8), prg(&[9; 4], 0, 256));
    let sel = [sel[0], sel[1], sel[2]];
    let m = left_mul(sel, &eq_table(&xi, F::ONE), &eq_table(&xw, F::ONE));
    let bits = (0..1 << 14).fold(F::ZERO, |s, y| if w[y & 255] >> (y >> 8) & 1 == 1 { s + m[y] } else { s });
    let b = contract(&m_hat(sel, &xi, &xw), &w.iter().map(|x| F::k(*x)).collect::<Vec<_>>());
    assert_eq!(bits, Twisted::down(&[F::ONE; 6], &b).sum());
}

#[test]
fn sums_over_blocks() {
    let (x, c) = (rnd(10, 7), rnd(11, 9));
    let (ex, ec) = (eq_table(&x, F::ONE), eq_table(&c, F::ONE));
    for zone in [None, Some(3)] {
        let f = block_factor(&x, zone, &c);
        for j in [0, 1, 37] {
            assert_eq!(
                f[j],
                (zone.map_or(0, |k| 1 << k)..128).fold(F::ZERO, |s, b| s + slow(ex[b], -(j as i32)) * ec[b])
            );
        }
    }
}

#[test]
fn each_skew_message_has_one_pad() {
    // Theorem 3
    let (pi, lam) = (rnd(12, 6), rnd(13, 6));
    let mut u = [F::ZERO; 64];
    for t in 0..6 {
        u[1 << t] = pi[t];
    }
    let mut tw = Twisted::down(&[F::ONE; 6], &u);
    for t in 0..6 {
        assert_eq!(tw.halves().1, pi[t]);
        tw.fold(lam[t]);
    }
    assert_eq!(tw.v[0], dot(&pi, &lam));
}

#[test]
fn misuses() {
    // the first two of Section F
    let img: Vec<F> = (0..192)
        .map(|i| {
            let mut e = F::ZERO;
            e.0[i / 64] = 1 << (i % 64);
            frob(e, 1) + frob(e, -32)
        })
        .collect();
    assert_eq!(rank_f2(&img), 189);
    let (r, _) = skew::zerocheck::point(6, rnd(14, 1)[0], |x| x.sq(), |x| x);
    let (ei, ew) = (eq_table(&r[6..12], F::ONE), eq_table(&r[12..], F::ONE));
    assert_eq!(ew[5] + ew[5 + 64] + ew[5 + 192], F::ZERO);
    assert_eq!(ei[1], ei[0].mulk(2));
    assert_eq!(rank_f2(&(0..192).map(|k| ei[k % 64] * ew[64 * (k / 64)]).collect::<Vec<_>>()), 192);
}
