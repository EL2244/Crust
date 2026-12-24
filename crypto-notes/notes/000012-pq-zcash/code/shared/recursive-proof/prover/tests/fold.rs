//! The decider against plain sums, and the fold against its verifier, on random matrices.
use prover::{field::*, fold::Folder, hash::prg, matrix::*, node::*, registry::*, shape::Shape};

fn random(id: u64, sh: Shape, kb: usize, tb: usize, rows: usize, seed: u64) -> Circuit {
    let (mut c, r) = (Circuit::empty(id, &sh), prg(&[seed; 4], 0, 1 << 20));
    (c.kb, c.tb) = (kb, tb);
    let mut r = r.into_iter();
    for s in (0..4).chain([8]).chain(16..32) {
        for n in 0..rows + rows / 4 * (kb > 0) as usize {
            let rep = kb > 0 && n < rows;
            let mut entry = |_| {
                let (x, k) = (r.next().unwrap() as usize, r.next().unwrap());
                let u = sh.zb() + (x >> 8) % (sh.cap() - sh.zb());
                let col = (if rep && u >= tb { u >> kb << kb } else { u } * 256 + 166 + x % 40) as u32;
                match x >> 40 & 3 {
                    0 => vec![(col, F::ONE), (col + 1, F::Y), (col + 2, F::Y2)],
                    1 => vec![(col, F::k(k % 5)), (col + 1, F([0, k % 5, 0])), (col + 2, F([0, 0, k % 5]))],
                    2 => vec![(col, F([k, 1, 0]))],
                    _ => vec![(col, F::Y2)],
                }
            };
            let row: Vec<_> = (0..n % 4).flat_map(&mut entry).collect();
            if rep { &mut c.rep[s] } else { &mut c.top[s] }.push(&row);
        }
    }
    c
}
fn point(n: usize, seed: u64) -> Vec<F> {
    elems(&prg(&[seed; 4], 1, 3 * n))
}
/// The weight of a claim at a point of M.
fn weight(c: &Claim, d: Dims, p: &[F]) -> F {
    let (o, mle) = (d.ng + d.nb, |t: &[F], p: &[F]| dot(t, &eq_prefix(p, F::ONE, t.len())));
    let (r, b, w, s) = (&p[..d.ng], &p[d.ng..o], &p[o..o + 8], &p[o + 8..]);
    match c {
        Claim::Point(e, q) => {
            let u = e.ng + e.nb;
            eq_points(&q[..e.ng], r) * eq_points(&q[e.ng..u], b) * eq_points(&q[u..u + 8], w) * eq_points(&q[u + 8..], s)
        }
        Claim::Bits { wide, rows, z, alpha, ell, s: t } => {
            let row = if *wide { eq_points(rows, r) } else { eq_points(rows, &r[..8]) * mle(&lagrange(*z, 6), &r[8..]) };
            row * mle(t, b)
                * eq_points(ell, w)
                * mle(&[&vec![F::ZERO; 3 * *wide as usize][..], &[*alpha, *alpha * *alpha, F::ONE]].concat(), s)
        }
        Claim::Glue { id, coef, rows, cols } => {
            eq_points(rows, r)
                * eq_points(&cols[8..], b)
                * eq_points(&cols[..8], w)
                * mle(coef, &s[..5])
                * eq_at(&s[5..], *id as usize)
        }
    }
}
#[test]
fn fold_and_decide() {
    let cs = [
        random(1, Shape::pool(), 0, 0, 900, 1),
        random(2, Shape::pool(), 1, 100, 500, 2),
        random(5, Shape::pool(), 0, 0, 1000, 1),
        random(6, Shape::pool(), 1, 100, 400, 2),
        random(4, Shape::pool(), 1, 104, 400, 6),
        random(8, Shape::pool(), 1, 104, 400, 6),
        random(16, Shape::big(), 6, 2048, 1100, 3),
        random(18, Shape::mid(), 0, 0, 700, 4),
        random(65, Shape::seal(), 0, 0, 300, 5),
    ];
    let reg = Registry::from_words(&Registry::new(&cs.iter().collect::<Vec<_>>()).to_words());
    let (small, large) = (Dims { ng: 14, nb: 12, ib: 3 }, Dims { ng: 19, nb: 17, ib: 5 });
    let glue = |c: &Circuit, seed| Claim::Glue {
        id: c.id,
        coef: point(32, seed),
        rows: point(c.sh.ng(), seed + 1),
        cols: point(8 + c.sh.nb, seed + 2),
    };
    for c in &cs {
        let Claim::Glue { coef, rows, cols, .. } = &glue(c, 7) else { panic!() };
        let (er, ec, mut t) = (eq_table(rows, F::ONE), eq_table(cols, F::ONE), F::ZERO);
        (0..NS).for_each(|s| c.entries(s, |r, c, v| t += coef[s] * er[r] * *v * ec[(c as usize & 255) + (c as usize >> 8 << 8)]));
        assert_eq!(reg.value(&glue(c, 7)), t, "id {}", c.id);
    }
    let bits = |wide, seed| Claim::Bits {
        wide,
        rows: point(if wide { 14 } else { 8 }, seed),
        z: F::Y,
        alpha: F::Y2 + F::k(seed),
        ell: point(8, seed + 1),
        s: point(64, seed + 2),
    };
    let acc = |d: Dims, seed| Claim::Point(d, point(d.point(), seed));
    let many: Vec<Claim> =
        (0..11).flat_map(|i| [acc(large, 50 + i % 10), bits(false, 70 + i), glue(&cs[2 + i as usize / 8], 90 + i)]).collect();
    for (d, claims) in [
        (
            small,
            vec![
                acc(small, 11),
                bits(false, 12),
                glue(&cs[0], 13),
                Claim::Point(small, vec![F::ZERO; 42]),
                bits(false, 15),
                glue(&cs[1], 16),
            ],
        ),
        (large, vec![acc(small, 21), bits(false, 22), glue(&cs[1], 23)]),
        (large, vec![acc(large, 31), bits(true, 32), glue(&cs[6], 33), acc(large, 34), bits(true, 35), glue(&cs[7], 36)]),
        (large, many),
    ] {
        let (mut f, mu, mut p) = (Folder::new(&reg), powers(F([3, 4, 5]), claims.len()), vec![]);
        let mut c = claims.iter().zip(&mu).fold(F::ZERO, |s, (c, m)| s + *m * reg.value(c));
        assert_eq!(f.value(&claims[2]), reg.value(&claims[2]));
        let v = f.fold(d, &claims, &mu[..claims.len()], &mut |h| {
            let x = point(1, 1000 + p.len() as u64)[0];
            c = h[0] + x * (c + h[1]) + x * x * h[1];
            p.push(x);
            x
        });
        assert_eq!(v, reg.eval(d, &p));
        assert_eq!(c, v * claims.iter().zip(&mu).fold(F::ZERO, |s, (c, m)| s + *m * weight(c, d, &p)));
        assert!(reg.decide(d, &[words_of(&p), &v.0].concat()));
    }
}
