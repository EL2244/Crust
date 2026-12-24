//! The link's verifier (aggregate-inner-proof.md, section 7), generic over the context. It runs on R1's point
//! and values (xi'[0..11] with the half, LL0 and NL0) and returns the claims that leave: on the plane block
//! to link 0, on O2 to group 1, on the bases of WE and WK to R5, and on omega to the claims of section 10.

use super::arithmetic::Wire;
use super::rounds;
use super::rounds::BitClaim;
use super::rounds::Level;
use super::rounds::eq_rounds_d;
use super::rounds::fma;
use super::rounds::mle;
use super::rounds::not;
use super::rounds::plain_rounds;
use crate::lattice::inner::link::GD;
use crate::lattice::inner::link::LOG_F;
use crate::lattice::inner::link::LOG_SEG;
use crate::lattice::inner::link::NE;
use crate::lattice::inner::link::NPOS;
use crate::lattice::inner::link::Shape;
use crate::lattice::inner::link::TWIST_ORDER;
use crate::lattice::inner::link::arrange;
use crate::lattice::inner::link::bot_order;
use crate::lattice::inner::link::ex;
use crate::lattice::inner::link::lane_points;
use crate::lattice::inner::link::points_of;
use crate::lattice::inner::link::table_coords;
use crate::outer::context::Ctx;
use crate::outer::field::E;
use crate::outer::opening::fold_list;
use crate::outer::transcript::Verifier;

/// The claims that leave the link.
#[derive(Clone, Debug)]
pub struct Out<V> {
    /// Link 0's claim on the plane block, with value VL.
    pub l: BitClaim<V>,
    /// The claim on O2: its point over the key.
    pub k_key: Vec<V>,
    /// Its point over l.
    pub k_u: Vec<V>,
    /// Its point over pi.
    pub k_pi: Vec<V>,
    /// Its value VK.
    pub k_value: V,
    /// The point gp on the bases of WE, with the half last.
    pub g_pt: Vec<V>,
    /// Gv.
    pub g_value: V,
    /// The point kp on the bases of WK, with the half last.
    pub gk_pt: Vec<V>,
    /// Kv.
    pub gk_value: V,
    /// The half coordinate of the claim on O2.
    pub k_half: V,
    /// The claim on the wiring omega: row (position, class), column (plane, side).
    pub omega: Wire<V>,
    /// With unregistered keys, the claim on lane 31.
    pub a: Option<BitClaim<V>>,
    /// With unregistered keys, the claim on the bases of WA, whose point ends with the half coordinate 0.
    pub ga: Option<(Vec<V>, V)>,
}

/// The square root of x, a hint checked by one squaring. Squaring is a bijection of E.
fn root<C: Ctx>(c: &mut C, x: &C::V, hint: E) -> C::V {
    let s = c.hint_e(hint);
    c.assert_mul(&s, &s, x, "square root");
    s
}
/// x, sqrt(x), ..., sqrt^(n-1)(x).
fn ladder<C: Ctx>(c: &mut C, x: &C::V, n: usize) -> Vec<C::V> {
    let mut h = vec![c.val(x).frob(64 * crate::outer::field::ED - (n - 1)); n];
    for e in (0..n - 1).rev() {
        h[e] = h[e + 1] * h[e + 1]
    }
    let mut v = vec![x.clone()];
    for e in 1..n {
        let s = root(c, &v[e - 1], h[e]);
        v.push(s)
    }
    v
}
/// The values fv_o of the 25 positions, as many to a call as a call holds.
fn read_slots<C: Ctx>(c: &mut C, tr: &mut Verifier<C>) -> Vec<C::V> {
    let k = crate::outer::hash::MSG / crate::outer::field::ED;
    c.each("slot values", NPOS.div_ceil(k), |c, i| tr.read_es(c, k.min(NPOS - i * k))).concat()
}
/// sum_(o<25) eq(p, o) v_o.
fn slots<C: Ctx>(c: &mut C, v: &[C::V], p: &[C::V]) -> C::V {
    let mut v = v.to_vec();
    v.resize(1 << LOG_F, c.zero());
    fold_list(c, &v, p)
}
/// The split (1 + side) eq(p0, 0) v0 + side eq(p1, 0) v1 = want.
#[expect(
    clippy::too_many_arguments,
    reason = "the terms of the equation above, named as it names them, and the check's name"
)]
fn sides<C: Ctx>(
    c: &mut C,
    side: &C::V,
    p0: &[C::V],
    v0: &C::V,
    p1: &[C::V],
    v1: &C::V,
    want: &C::V,
    what: &'static str,
) {
    let f = |c: &mut C, p: &[C::V], v: &C::V| {
        let t: Vec<C::V> = p.iter().map(|x| not(c, x)).chain([v.clone()]).collect();
        c.prod(&t)
    };
    let (a, b) = (f(c, p0, v0), f(c, p1, v1));
    let (d, r) = (c.add(&a, &b), c.add(want, &a));
    c.assert_mul(side, &d, &r, what)
}

/// The split with unregistered keys, (1 + s1) ((1 + s0) eq(p0, 0) v0 + s0 eq(p1, 0) v1) + s1 (1 + half) v2 =
/// want, for s = (s0, s1, half). Lane 31's words and leaves are zero in half 1.
fn sides_any<C: Ctx>(c: &mut C, s: &[C::V], p: [&[C::V]; 2], v: &[C::V], want: &C::V, what: &'static str) {
    let [a, b] = [0, 1].map(|i| {
        let t: Vec<C::V> = p[i].iter().map(|x| not(c, x)).chain([v[i].clone()]).collect();
        c.prod(&t)
    });
    let old = fma(c, &s[0], &c.add(&a, &b), &a);
    let new = fma(c, &s[2], &v[2], &v[2]);
    c.assert_mul(&s[1], &c.add(&old, &new), &c.add(want, &old), what)
}

/// Verifies the link from R1's point xi (11 coordinates, or 12 with unregistered keys, then the half
/// coordinate) and the two values LL0 and NL0 that the caller has read.
pub fn verify<C: Ctx>(
    c: &mut C,
    tr: &mut Verifier<C>,
    sh: Shape,
    xi: &[C::V],
    ll: &C::V,
    nl: &C::V,
) -> Out<C::V> {
    let form = sh.form();
    assert_eq!(xi.len(), form.lk() + 1);
    let (wl, lw, log_pr, reads) = (sh.wl(), sh.log_words(), form.log_pr(), 1 + form.side_bits());
    // Steps 1 and 2: one claim over the product rows (l, then the class and the half), and the dense tree
    // over the positions of their factors.
    let om = tr.chal(c);
    let v = fma(c, &om, &c.add(ll, nl), ll);
    let lc = rounds::dense(
        c,
        tr,
        LOG_F,
        Level { row: xi[..6].to_vec(), pos: [&xi[6..10], &[om][..], &xi[10..]].concat(), value: v },
    );
    let (r, fs) = ([&lc.row[..], &lc.pos[LOG_F..]].concat(), &lc.pos[..LOG_F]);
    // Step 3 reads the values fv_o. Its equation, value + 1 = sum_o eq(o1, o) fv_o, is a row after step 5's rounds.
    let y0 = read_slots(c, tr);
    let mut y = y0.clone();
    // Step 4: the twist, claim = fv_0 + g sqrt(fv_1 + g sqrt(fv_2 + ...)), position 24 joined to its exponent
    // through h.
    let (g, h) = (tr.chal(c), tr.chal(c));
    let x = ex(24);
    let mut hh = h.clone();
    for _ in 0..x {
        hh = c.sq(&hh)
    }
    let t = c.mul(&hh, &y[24]);
    y[x] = c.add(&y[x], &t);
    let mut claim = y[NE - 1].clone();
    c.each("twist horner", NE - 1, |c, i| {
        let s = root(c, &claim, c.val(&claim).sqrt());
        claim = fma(c, &g, &s, &y[NE - 2 - i])
    });
    // Step 5: the rounds over (l, cs, half), the positions and (pi, side), and claim = Av (P0 + 1) sum_o
    // eq(o2, o) gw_o eq(sqrt^ex(o)(pr), pt).
    let (pt, sp, pp) = points_of(form, &plain_rounds(c, tr, form.twist_rounds() + 1, &mut claim));
    let (pv, av) = (tr.read_e(c), tr.read_e(c));
    tr.boundary(c);
    let mut w: Vec<C::V> = vec![];
    // One iteration a coordinate, in the order of the rounds, each with its ladder and its factor for every
    // exponent. Iteration 0 makes the gw_o from the ladder of g; the others use sqrt^e(1 + r_k) = 1 +
    // sqrt^e(r_k).
    c.each("twist ladder", pt.len() + 1, |c, i| {
        if i == 0 {
            let l = ladder(c, &g, NE);
            let one = c.one();
            w.push(c.mul(&one, &one));
            for e in 1..NE {
                let t = c.mul(&w[e - 1], &l[e - 1]);
                w.push(t)
            }
        } else {
            let k = TWIST_ORDER[i - 1];
            let l = ladder(c, &not(c, &r[k]), NE);
            w = (0..NE).map(|e| c.mul(&w[e], &c.add(&l[e], &pt[k]))).collect()
        }
    });
    let t = c.mul(&h, &w[x]);
    w.push(t);
    let two = c.each("slots", 2, |c, i| if i == 0 { slots(c, &y0, fs) } else { slots(c, &w, &sp) });
    c.assert_eq(&two[0], &not(c, &lc.value), "link: slots");
    let t = c.mul(&two[1], &av);
    c.assert_mul(&t, &not(c, &pv), &claim, "link: twist");
    let omega = Wire { row: [&sp[..], &pt[6..log_pr]].concat(), col: pp.clone(), value: av };
    // Step 6: the trees and their bottom, with Bottom's word coordinates in bot_order.
    let mut l = rounds::dense(
        c,
        tr,
        wl + 4,
        Level {
            row: [&pt[..6], &pp[..8 - LOG_SEG]].concat(),
            pos: [&pp[8 - LOG_SEG..], &pt[log_pr..]].concat(),
            value: pv,
        },
    );
    let ord = bot_order(sh);
    l.pos = [l.pos[..4].to_vec(), ord.iter().map(|k| l.pos[4 + k].clone()).collect()].concat();
    let (mut bc, mut tc) = rounds::bot(c, tr, lw, l);
    bc.word = arrange(&bc.word, &ord);
    for p in [&mut tc.tau, &mut tc.r] {
        *p = [p[..4].to_vec(), arrange(&p[4..], &ord)].concat()
    }
    // Step 7: the split between the plane block, O2 and lane 31.
    let v = tr.read_es(c, reads);
    tr.boundary(c);
    let wlow = &bc.word[..wl];
    if sh.any {
        sides_any(
            c,
            &bc.word[sh.side()..],
            [&wlow[sh.n - 4..], &wlow[sh.n - 6..]],
            &v,
            &bc.value,
            "link: split",
        )
    } else {
        sides(
            c,
            &bc.word[sh.side()],
            &wlow[sh.n - 4..],
            &v[0],
            &wlow[sh.n - 6..],
            &v[1],
            &bc.value,
            "link: split",
        )
    }
    // Step 8: the table claim. eq(tp, p) eq(rt, p) = K eq(tp', p) with tp' (1 + tp + rt) = tp rt, and K must
    // not be zero. The coordinates of seg sum out, since the table is the same in every segment of a side.
    let mut k = c.one();
    let tp = c.each("merged eq", tc.tau.len(), |c, i| {
        let (m, e) = (c.mul(&tc.tau[i], &tc.r[i]), c.eq1(&tc.tau[i], &tc.r[i]));
        let o = c.hint_e_as(c.val(&m) * c.val(&e).inv(), "quotient");
        c.assert_mul(&o, &e, &m, "link: merged eq");
        k = c.mul(&k, &e);
        o
    });
    super::arithmetic::no_pole(c, &k);
    let mut claim = c.hint_e_as(c.val(&tc.value) * c.val(&k).inv(), "quotient");
    c.assert_mul(&claim, &k, &tc.value, "link: merged eq");
    let tp: Vec<C::V> = table_coords(sh).iter().map(|i| tp[*i].clone()).collect();
    let ps = eq_rounds_d(c, tr, &tp, &mut claim, GD);
    let xb = tr.read_es(c, 4);
    let one = c.one();
    let f: Vec<C::V> = (0..4).map(|b| fma(c, &tc.rs[b], &xb[b], &one)).collect();
    let (a, b) = (c.mul(&f[0], &f[1]), c.mul(&f[2], &f[3]));
    c.assert_mul(&a, &b, &claim, "link: group table");
    let nu = tr.chals(c, 2);
    let gk = tr.read_es(c, reads);
    let (t, low) = (&ps[..4], &ps[4..4 + wl]);
    let xv = mle(c, xb, &nu);
    if sh.any {
        sides_any(c, &ps[4 + wl..], [&low[sh.n - 4..], &low[sh.n - 6..]], &gk, &xv, "link: bases")
    } else {
        sides(c, &ps[4 + wl], &low[sh.n - 4..], &gk[0], &low[sh.n - 6..], &gk[1], &xv, "link: bases")
    }
    let half = &ps[4 + wl + form.side_bits()..];
    let a = sh.any.then(|| {
        let [row, word, bit] = lane_points(sh, &bc.row, &bc.word, &bc.bit);
        BitClaim { row, word, bit, value: v[2].clone() }
    });
    let ga = sh.any.then(|| ([&nu[..], t, low, &[c.zero()]].concat(), gk[2].clone()));
    let (row, b) = ([&bc.row[..], &bc.word[wl..sh.side()]].concat(), &bc.bit);
    Out {
        l: BitClaim {
            row: [&b[2..6], &wlow[..sh.n - 4]].concat(),
            word: [&row[4..6], &b[..2], &row[8..14]].concat(),
            bit: [&row[6..8], &row[..4]].concat(),
            value: v[0].clone(),
        },
        k_key: [&b[..], &wlow[..sh.n - 6]].concat(),
        k_u: row[..6].to_vec(),
        k_pi: row[6..14].to_vec(),
        k_value: v[1].clone(),
        g_pt: [&nu[..], t, &low[..sh.n - 4], half].concat(),
        g_value: gk[0].clone(),
        gk_pt: [&nu[..], t, &low[..sh.n - 6], half].concat(),
        gk_value: gk[1].clone(),
        k_half: bc.word[sh.half()].clone(),
        omega,
        a,
        ga,
    }
}
