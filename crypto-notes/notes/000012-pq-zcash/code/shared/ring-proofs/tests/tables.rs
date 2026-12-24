//! The evaluators of the two tables against sums over their entries, and the fold's prover against its verifier.
use prover::{field::*, hash::prg, product::Leaf, region::Region, rings::*, verify::RingClaim};
use ring_proofs::regions::*;
use shifted_keys::{signer::*, words::Chain};

fn point(n: usize, seed: u64) -> Vec<F> {
    elems(&prg(&[seed; 4], 1, 3 * n))
}
/// The value of a claim, from the definitions of the region's text and of the lane's.
fn plain(q: &Region, c: &RingClaim) -> F {
    let (er, ec, [lr, lc], mut s) = (eq_table(&c.rows, F::ONE), eq_table(&c.cols, F::ONE), &c.lanes, F::ZERO);
    let mut by_lane = vec![Wide::zero(); 4096];
    q.entries(|k, row, rl, col, cl| by_lane[rl + 64 * cl].acc((c.coef[k] * er[row]).wide(&ec[col])));
    (0..4096).for_each(|i| s += by_lane[i].red() * lr[i % 64] * lc[i / 64]);
    let (x, bit) = (q.x.as_ref().unwrap(), |w: u32, i: usize| ec[q.pos[w as usize] as usize] * lc[i]);
    let power = |b: usize| (0..64).fold(F::ZERO, |s, i| s + lc[i].mulk(kfrob(1 << i, b)));
    let power: Vec<F> = (0..24).map(power).collect();
    for (g, row) in x.rows.iter().enumerate() {
        for (gate, slot) in (0..144).map(|i| (i / 9, i % 9)) {
            let form = |l: usize| match row[if gate < 8 { gate } else { 8 + gate % 2 }][slot] {
                Leaf::Z => F::ZERO,
                Leaf::D(class, w) => {
                    let (k, (grp, i, t)) = (&x.cls[class as usize], x.cls[class as usize].l[l]);
                    let [a, b] = w[grp as usize];
                    let words = [0, a, a + 1, b, a + 2, b + 1, b + 2, b + 3];
                    (0..1 << k.n)
                        .fold(F::ZERO, |s, m| s + x.tab[t as usize].a[m] * bit(words[m], if m == 0 { 0 } else { i as usize }))
                }
                Leaf::Fr(w, b, o) => ec[q.pos[w as usize + l] as usize] * power[b as usize] + if o { bit(0, 0) } else { F::ZERO },
                Leaf::Fw(w) => (0..3)
                    .fold(F::ZERO, |s, k| s + [F::ONE, F::Y, F::Y2][k] * ec[q.pos[w as usize + 64 * k + l] as usize] * power[0]),
            };
            s += c.coef[3] * er[slot + 16 * gate + 256 * g] * (0..64).fold(F::ZERO, |s, l| s + lr[l] * form(l));
        }
    }
    s
}
#[test]
fn values_and_fold() {
    let p = Params::new(Scheme::Twice, Chain { net: 1, id: [0x11; 32] });
    for (q, bits) in [(LinkRegion::new(&p).g.r, 44), (RowRegion::new(&p).g.r, 46)] {
        let g = q.ring(0, 0);
        assert_eq!(g.bits(), bits);
        let general = |seed, rows, coef| RingClaim {
            table: 0,
            lanes: [point(64, seed), point(64, seed + 1)],
            rows: point(rows, seed + 2),
            cols: point(8 + g.s, seed + 3),
            coef,
        };
        let (z, a) = (F::ZERO, point(4, 5));
        let claims = [
            at_point(&g, &point(54, 1)),
            general(10, 8 + g.s, [a[0], a[1], a[2], z]),
            general(20, g.e + 2, [z, z, z, a[3]]),
            at_point(&g, &[z; 54]),
        ];
        for c in &claims[..3] {
            let mut full = c.clone();
            full.rows.resize(g.nr(), z);
            assert_eq!(value(&q, c), plain(&q, &full));
        }
        let mu = point(4, 30);
        let mut t = claims.iter().zip(&mu).fold(z, |s, (c, m)| s + *m * value(&q, c));
        let (mut f, r) = (Folding::new(&q, g, &claims.iter().cloned().zip(mu.clone()).collect::<Vec<_>>()), point(54, 40));
        for x in &r {
            let h = f.msg();
            t = h[0] + *x * (t + h[1]) + *x * *x * h[1];
            f.bind(*x, &mut Default::default());
        }
        let at = at_point(&g, &r);
        let weight = |c: &RingClaim| {
            dot(&c.lanes[0], &at.lanes[0])
                * dot(&c.lanes[1], &at.lanes[1])
                * eq_points(&c.rows, &at.rows)
                * eq_points(&c.cols, &at.cols)
                * dot(&c.coef, &at.coef)
        };
        assert_eq!(f.value(), value(&q, &at));
        assert_eq!(t, f.value() * eq_points(&r[bits..], &[]) * claims.iter().zip(&mu).fold(z, |s, (c, m)| s + *m * weight(c)));
    }
}
