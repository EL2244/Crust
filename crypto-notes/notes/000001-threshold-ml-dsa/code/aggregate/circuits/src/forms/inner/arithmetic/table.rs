//! R6's table claim (aggregate-inner-proof.md, section 6): the value at the claim's point of the leaf table
//! of the tree over V1, computed in closed form by the kind of each group of entries.

use super::*;

/// The leaf table's value at the table claim's point: the sum over the groups of eq(tau_hi, r_hi; g) S(kind
/// of g), where S = e0 sum_p eq2(p) + sum over the nibbles p that hold a base of eq2(p) (prod_b (1 + rb_b
/// lf_(4p+b)) + e0), with e0 = prod_b (1 + rb_b). A lane's field starts on a nibble (TAU's lane t at nibble 8
/// t, KP's at KS t / 4), so each lane is one loop over its nibbles, an absent bit counting as lf = 1.
#[expect(clippy::needless_range_loop, reason = "v also gives the group number (2 << hb) + v - 1")]
pub(super) fn table_value<C: Ctx>(
    c: &mut C,
    sh: &XTab,
    eta: &[C::V],
    tc: &TableClaim<C::V>,
    cut: usize,
) -> C::V {
    let lo = 4 + LTW;
    let kb = crate::outer::exponent::kb(sh.nkeys);
    let l = ladders(c, eta, kb);
    let one = c.one();
    let pair: Vec<(C::V, C::V)> = c.each("table pair", lo, |c, j| {
        let o = c.mul(&tc.tau[j], &tc.r[j]);
        (c.sum(&[one.clone(), tc.tau[j].clone(), tc.r[j].clone(), o.clone()]), o)
    });
    let (en, ew) = (tensor(c, &pair[..4]), tensor(c, &pair[4..]));
    let e2: Vec<C::V> = c.each("table eq2", 16 << LTW, |c, p| c.mul(&en[p & 15], &ew[p >> 4]));
    let nrs: Vec<C::V> = tc.rs.iter().map(|x| not(c, x)).collect();
    let e0 = c.prod(&nrs);
    let kk = KS / 4;
    // The nibble values of the ladders, padded with ones to whole nibbles: prod_b (1 + rb_b g_b) + e0.
    let nibbles = |c: &mut C, site: &'static str, lads: &[&Vec<C::V>], bits: usize| -> Vec<Vec<C::V>> {
        let k = bits.div_ceil(4);
        c.each(site, lads.len(), |c, t| {
            let g: Vec<C::V> =
                (0..4 * k).map(|i| if i < bits { lads[t][i].clone() } else { one.clone() }).collect();
            c.each("table nibble", k, |c, i| {
                let f: Vec<C::V> = c.each("table factor", 4, |c, b| fma(c, &tc.rs[b], &g[4 * i + b], &one));
                let p = c.prod(&f);
                c.add(&p, &e0)
            })
        })
    };
    // B_v's lane t reads ladder t + v, or the Frobenius ladder t + v - 9 where t + v >= 9; Rt is B_0.
    let te: Vec<&Vec<C::V>> = l.eta.iter().chain(l.etacf[..DF - 1].iter()).collect();
    let ns = nibbles(c, "table ladder", &te, LIMB);
    let nk = nibbles(c, "table KP ladder", &l.etaq.iter().collect::<Vec<_>>(), kb);
    let k6 = LIMB.div_ceil(4);
    let lane: Vec<C::V> = c.each("table lane", DF * DF, |c, i| {
        let (v, t) = (i / DF, i % DF);
        c.dot(&e2[8 * t..8 * t + k6], &ns[t + v][..k6])
    });
    let s_b: Vec<C::V> = (0..DF).map(|v| c.sum(&lane[DF * v..DF * v + DF])).collect();
    let kl: Vec<C::V> = c.each("table KP lane", nk.len(), |c, t| {
        let p = kk * (t % DF);
        c.dot(&e2[p..p + nk[t].len()], &nk[t])
    });
    let s_k: Vec<C::V> = kl.chunks(DF).map(|x| c.sum(x)).collect();
    // The sums by kind of group: all groups with the empty value e0, then Rt, Rk and each B_v.
    let hb = sh.lr - sh.lm;
    let o: Vec<C::V> = (lo..lo + cut).map(|j| c.mul(&tc.tau[j], &tc.r[j])).collect();
    let f: Vec<C::V> =
        (lo..lo + cut).map(|j| c.sum(&[one.clone(), tc.tau[j].clone(), tc.r[j].clone()])).collect();
    let z: Vec<C::V> = (0..cut).map(|j| c.add(&f[j], &o[j])).collect();
    let all: Vec<C::V> = pair.iter().map(|x| c.add(&x.0, &x.1)).chain(f.iter().cloned()).collect();
    let total = c.prod(&all);
    let low = c.prod(&f[..hb]);
    let a = c.prod(&[&[low][..], &z[hb + 1..]].concat());
    let (mut wt, mut sv) =
        (vec![total, c.mul(&a, &z[hb]), c.mul(&a, &o[hb])], vec![e0, s_b[0].clone(), s_k[0].clone()]);
    for v in 1..DF {
        let g = (2 << hb) + v - 1;
        let fg: Vec<C::V> =
            (0..cut).map(|j| if g >> j & 1 == 1 { o[j].clone() } else { z[j].clone() }).collect();
        wt.push(c.prod(&fg));
        sv.push(s_b[v].clone())
    }
    let first = c.dot(&wt, &sv);
    // The halves differ in the Rk groups alone: half 0's table in both halves, plus the difference in half 1.
    let (x, y) = (&tc.tau[lo + cut], &tc.r[lo + cut]);
    let (both, second) = (c.eq1(x, y), c.mul(x, y));
    let at = c.mul(&wt[2], &second);
    let diff = c.add(&s_k[0], &s_k[1]);
    c.dot(&[both, at], &[first, diff])
}
