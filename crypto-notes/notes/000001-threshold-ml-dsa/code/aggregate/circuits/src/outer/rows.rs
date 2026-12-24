//! The rows and the statement in the inner format (moraine-tree.md, section 2, steps 3 to 5).
//!
//! A row address is `xl + 16 xg + 32 xh`. Rows with `xg = 0` hold one product each, and the 16 rows with `xg
//! = 1` hold one sum of products.
use super::context::Ctx;
use super::layout::Layout;
use super::ledger::Ledger;
use super::transcript::Verifier;
use crate::outer::field::*;

/// The claim that the rows leave.
#[derive(Clone, Debug)]
pub struct RowClaim<V> {
    /// The row point.
    pub rx: Vec<V>,
    /// The point that selects among the four matrices.
    pub rs: Vec<V>,
    /// `T_rows`.
    pub target: V,
}

/// Bits of `xl` and `xg`.
pub const LOW: usize = 5;

/// One draw and its repeated squares, `n` in all.
pub fn power_point_v<C: Ctx>(c: &mut C, tr: &mut Verifier<C>, n: usize) -> Vec<C::V> {
    let mut p = vec![tr.chal(c)];
    while p.len() < n {
        let t = c.sq(&p[p.len() - 1]);
        p.push(t)
    }
    p
}

/// The weight `wl` at the low coordinates `x`.
pub fn wl_v<C: Ctx>(c: &mut C, tau: &[C::V], x: &[C::V]) -> C::V {
    let f: Vec<C::V> = (0..4).map(|k| c.eq1(&tau[k], &x[k])).collect();
    let er = c.prod(&f);
    let one = c.one();
    let x1 = c.add(&x[4], &one);
    let a = c.mul(&x1, &er);
    let t1 = c.add(&tau[4], &one);
    let a = c.mul(&t1, &a);
    let b = c.mul(&tau[4], &x[4]);
    c.add(&a, &b)
}

/// Step 3, for `m` row coordinates.
pub fn verify<C: Ctx>(m: usize, c: &mut C, tr: &mut Verifier<C>) -> RowClaim<C::V> {
    c.scope("rows", |c| {
        let tau = power_point_v(c, tr, m);
        let mut rx = vec![c.zero(); m];
        let mut claim = c.zero();
        let one = c.one();
        let lw = LOW;
        c.each("row round", m - lw, |c, i| {
            let k = m - 1 - i;
            let (ds, c2) = (tr.read_e(c), tr.read_e(c));
            let r = tr.chal(c);
            let x = c.mul(&c.add(&r, &one), &c2);
            // claim + r x + (r + tau_k) ds with x = (r + 1) c2, as one group.
            let next =
                c.hint_e(c.val(&claim) + c.val(&r) * c.val(&x) + (c.val(&r) + c.val(&tau[k])) * c.val(&ds));
            c.assert_group(&[r.clone(), c.add(&r, &tau[k])], &[x, ds], &c.add(&next, &claim), "row round");
            claim = next;
            rx[k] = r;
        });
        c.each("row round 3", lw, |c, i| {
            let cf = tr.read_es(c, 3);
            let r = tr.chal(c);
            let h = c.mul(&r, &cf[2]);
            let h = c.mul(&r, &c.add(&h, &cf[1]));
            let h = c.mul(&r, &c.sum(&[h, claim.clone(), cf[1].clone(), cf[2].clone()]));
            claim = c.add(&h, &cf[0]);
            rx[lw - 1 - i] = r;
        });
        let v = tr.read_es(c, 3);
        let ab = c.mul(&v[0], &v[1]);
        let abc = c.add(&ab, &v[2]);
        let wx = wl_v(c, &tau[..LOW], &rx[..LOW]);
        c.assert_mul(&wx, &abc, &claim, "rows");
        let rs = tr.chals(c, 2);
        let lo = c.lerp(&v[0], &v[1], &rs[0]);
        let z = c.zero();
        let hi = c.lerp(&v[2], &z, &rs[0]);
        let target = c.lerp(&lo, &hi, &rs[1]);
        RowClaim { rx, rs, target }
    })
}

/// Coordinates of `ts`.
pub fn stmt_chals(lay: &Layout) -> usize {
    lay.sl - 1
}
/// The statement's weight at a physical point: the factor of `m2` in step 5.
pub fn stmt_weight_at<C: Ctx>(lay: &Layout, c: &mut C, tau: &[C::V], p: &[C::V]) -> C::V {
    let p = lay.logical(p);
    let mut e = vec![c.one()];
    for x in &p[..3] {
        for i in 0..e.len() {
            let h = if e.len() == 1 { x.clone() } else { c.mul(&e[i], x) };
            e[i] = c.add(&e[i], &h);
            e.push(h);
        }
    }
    let part =
        |c: &C, s: &[C::V]| (0..s.len()).fold(c.zero(), |a, i| c.add(&a, &c.scale(&s[i], E::basis(i))));
    let g: Vec<_> = e
        .chunks(ED)
        .enumerate()
        .map(|(j, s)| {
            let x = part(c, s);
            if j == 0 { x } else { c.mul(&x, &tau[j - 1]) }
        })
        .collect();
    let mut f = vec![c.sum(&g)];
    f.extend((3..lay.sl).map(|k| c.eq1(&tau[k - 1], &p[k])));
    f.extend(
        (lay.sl..lay.mu).map(
            |k| {
                if lay.stmt(0) >> k & 1 == 1 { p[k].clone() } else { c.add(&p[k], &c.one()) }
            },
        ),
    );
    c.prod(&f)
}
/// `T_st`. Sixteen words take one group, and the groups' values are then folded.
pub fn stmt_eval<C: Ctx>(c: &mut C, words: &[C::V], tau: &[C::V]) -> C::V {
    assert!(!words.is_empty() && words.len() <= 2 << tau.len());
    const PARTS: usize = 8usize.div_ceil(ED);
    let mut wt: Vec<C::V> = Vec::new();
    let hi: Vec<C::V> =
        (0..PARTS).map(|j| if j == 0 { tau[2].clone() } else { c.mul(&tau[j - 1], &tau[2]) }).collect();
    for j in 0..PARTS {
        wt.push(c.add(&if j == 0 { c.one() } else { tau[j - 1].clone() }, &hi[j]))
    }
    wt.extend(hi);
    let mut v = c.each("statement words", words.len().div_ceil(16), |c, n| {
        let ws = &words[16 * n..words.len().min(16 * n + 16)];
        let (mut a, mut b) = (Vec::new(), Vec::new());
        for (blk, g) in ws.chunks(8).enumerate() {
            for (j, part) in g.chunks(ED).enumerate() {
                a.push(c.join(part));
                b.push(wt[PARTS * blk + j].clone())
            }
        }
        c.dot(&a, &b)
    });
    for t in &tau[3..] {
        let z = c.zero();
        v = c.each("statement fold", v.len().div_ceil(2), |c, i| {
            c.lerp(&v[2 * i], v.get(2 * i + 1).unwrap_or(&z), t)
        });
    }
    v.pop().unwrap()
}

/// The round errors of steps 3 and 4.
pub fn ledger(l: &mut Ledger, lay: &Layout) {
    l.round("row point", 2f64.powi(lay.m() as i32) - 1.0);
    // One degree more in each round for the linear rows, whose sum must not vanish at the row point.
    for k in (0..lay.m()).rev() {
        l.round(format!("row round {k}"), if k >= LOW { 3.0 } else { 4.0 })
    }
    for k in 0..2 {
        l.round(format!("selector {k}"), 1.0)
    }
    l.round("statement point", 2f64.powi(lay.sl as i32 - 1) + 2.0);
    for k in 1..3 {
        l.round(format!("opening batch m{k}"), 1.0)
    }
}
