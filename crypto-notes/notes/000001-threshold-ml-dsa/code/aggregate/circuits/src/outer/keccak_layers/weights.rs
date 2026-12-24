//! The weights and claims of the six layers (aggregate-proof-system.md, section 7.1), which the verifier
//! computes in any context and the prover natively.
use super::Carried;
use super::LayerClaim;
use super::Src;
use super::kind_j;
use crate::outer::context::Ctx;
use crate::outer::keccak::RC;
use crate::outer::layout::ANDS;
use crate::outer::layout::COL_CAP_OUT;
use crate::outer::layout::COL_MID;
use crate::outer::layout::COL_OUT;
use crate::outer::layout::Layout;
use crate::outer::layout::OUTS;
use crate::outer::layout::STRIDE;
#[cfg(all(feature = "wide", not(feature = "small")))]
mod check;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub use check::*;

/// Class 0, first half.
pub const N0: u8 = 0;
/// Calls, first half.
pub const A0: u8 = 1;
/// ANDs.
pub const AND0: u8 = 2;
/// Class 0, second half.
pub const N1: u8 = 4;
/// Calls, second half.
pub const A1: u8 = 5;
/// Coordinates of a front row: `fv`.
pub fn row_vars(lay: &Layout) -> usize {
    lay.lu + 1 + lay.lb_front()
}
/// The bit of the front row that round `k` binds, in the round order.
pub fn row_bit(v: usize, k: usize) -> usize {
    (k + 3) % v
}
/// A point in round order, indexed by bit.
pub fn by_bit<T: Clone>(p: &[T]) -> Vec<T> {
    let v = p.len();
    (0..v).map(|b| p[(b + v - 3) % v].clone()).collect()
}
/// A point indexed by bit, in round order.
pub fn by_round<T: Clone>(p: &[T]) -> Vec<T> {
    let v = p.len();
    (0..v).map(|k| p[row_bit(v, k)].clone()).collect()
}
/// `RC(j, i)` for the half of a kind.
pub fn rc_kind(kind: usize, i: usize) -> u64 {
    RC[12 + STRIDE * kind_j(kind) + i]
}

/// `lin + a b` as a new element, in one row.
pub fn mul_add<C: Ctx>(c: &mut C, a: &C::V, b: &C::V, lin: &C::V) -> C::V {
    let w = c.hint_e(c.val(a) * c.val(b) + c.val(lin));
    let r = c.add(&w, lin);
    c.assert_mul(a, b, &r, "mul_add");
    w
}
/// `lin + sum a_i b_i` as a new element.
fn dot_add<C: Ctx>(c: &mut C, p: &[(C::V, C::V)], lin: &C::V) -> C::V {
    let w = c.hint_e(p.iter().fold(c.val(lin), |s, (a, b)| s + c.val(a) * c.val(b)));
    let r = c.add(&w, lin);
    let (a, b): (Vec<_>, Vec<_>) = p.iter().cloned().unzip();
    c.assert_dot(&a, &b, &r, "dot_add");
    w
}
fn not<C: Ctx>(c: &C, a: &C::V) -> C::V {
    c.add(a, &c.one())
}

/// `pl_y` for `y < n`, each a single element.
pub fn plane_table<C: Ctx>(c: &mut C, ry: &[C::V], n: usize) -> Vec<C::V> {
    let p = c.mul(&ry[0], &ry[1]);
    let q =
        [c.sum(&[c.one(), ry[0].clone(), ry[1].clone(), p.clone()]), c.add(&ry[0], &p), c.add(&ry[1], &p), p];
    (0..n).map(|y| if y < 4 { mul_add(c, &q[y], &ry[2], &q[y]) } else { c.mul(&q[y - 4], &ry[2]) }).collect()
}
/// `eta` to `eta^5`.
pub fn powers<C: Ctx>(c: &mut C, eta: &C::V) -> Vec<C::V> {
    let mut p = vec![eta.clone()];
    for k in 0..4 {
        let n = c.mul(&p[k], eta);
        p.push(n)
    }
    p
}
/// A value, plus 1 if the flag is set, so that rows need not read the constant.
#[derive(Clone)]
pub struct One<V>(pub bool, pub V);
impl<V: Clone> One<V> {
    /// The value as an expression.
    pub fn value<C: Ctx<V = V>>(&self, c: &C) -> V {
        if self.0 { not(c, &self.1) } else { self.1.clone() }
    }
}
fn times<C: Ctx>(c: &mut C, a: &One<C::V>, b: &One<C::V>, lin: Option<&C::V>) -> One<C::V> {
    let mut l = lin.cloned().unwrap_or_else(|| c.zero());
    if a.0 {
        l = c.add(&l, &b.1)
    }
    if b.0 {
        l = c.add(&l, &a.1)
    }
    One(a.0 && b.0, mul_add(c, &a.1, &b.1, &l))
}
/// The sum of `eq(r, b)` over `b < n`.
pub fn below<C: Ctx>(c: &mut C, r: &[C::V], n: usize) -> C::V {
    if n >> r.len() != 0 {
        return c.one();
    }
    let mut lt: Option<C::V> = None;
    for (k, x) in r.iter().enumerate() {
        let nx = not(c, x);
        lt = match (n >> k & 1, lt) {
            (1, None) => Some(nx),
            (1, Some(p)) => Some(mul_add(c, x, &p, &nx)),
            (_, None) => None,
            (_, Some(p)) => Some(c.mul(&nx, &p)),
        };
    }
    lt.unwrap_or_else(|| c.zero())
}
/// `w_x` of the top layer.
pub fn top_weights<C: Ctx>(
    c: &mut C,
    lay: &Layout,
    a: &C::V,
    ey: &[C::V],
    rj: &C::V,
    rb: &[C::V],
) -> Vec<C::V> {
    let cls = below(c, rb, lay.nb);
    let m: Vec<_> = (0..2)
        .map(|s| {
            let (u, d) = (c.sum(&ey[2 - s..5]), c.sum(&ey[4 - s..5]));
            let t = mul_add(c, &cls, &d, &u);
            One(true, c.mul(rj, &t))
        })
        .collect();
    let mut ap = vec![a.clone()];
    for k in 0..3 {
        let n = c.mul(&ap[k], a);
        ap.push(n)
    }
    let mut w = vec![m[0].value(c)];
    for k in 0..4 {
        w.push(times(c, &One(false, ap[k].clone()), &m[(k >= 1) as usize], None).1)
    }
    w
}
/// The claim after `Close`.
pub fn close<C: Ctx>(c: &mut C, claim: &C::V, w: &[C::V], b: &[C::V], ep: &[C::V]) -> C::V {
    let chi: Vec<_> = (0..5)
        .map(|x| {
            let l = c.add(&b[x], &b[(x + 2) % 5]);
            mul_add(c, &b[(x + 1) % 5], &b[(x + 2) % 5], &l)
        })
        .collect();
    let p: Vec<_> = (0..5)
        .map(|x| (w[x].clone(), chi[x].clone()))
        .chain((0..5).map(|x| (ep[x].clone(), b[x].clone())))
        .collect();
    dot_add(c, &p, claim)
}
fn constants<V: Clone>(i: usize, cc: &V) -> Vec<Carried<V>> {
    [N0, A0, N1, A1]
        .iter()
        .map(|&kind| Carried {
            kind,
            src: Src::Const(rc_kind(kind as usize, i)),
            cc: cc.clone(),
            origin: i as u8,
        })
        .collect()
}
/// The words that the top layer carries down.
#[expect(
    clippy::needless_range_loop,
    reason = "l also gives each word's column (COL_MID + l, COL_OUT + l or COL_CAP_OUT + l - 17)"
)]
pub fn top_carried<C: Ctx>(
    c: &mut C,
    lay: &Layout,
    w: &[C::V],
    ey: &[C::V],
    ep: &[C::V],
) -> Vec<Carried<C::V>> {
    c.scope("carried", |c| {
        let origin = STRIDE as u8 - 1;
        let cc: Vec<_> = (0..25).map(|l| c.mul(&w[l % 5], &ey[l / 5])).collect();
        let mut v = Vec::new();
        let mut put = |kind: u8, col: usize, cc: &C::V| {
            v.push(Carried { kind, src: Src::Col(col as u8), cc: cc.clone(), origin })
        };
        for l in 0..25 {
            for k in [N0, A0] {
                put(k, COL_MID + l, &cc[l])
            }
        }
        for l in 0..OUTS {
            for k in [N1, A1] {
                put(k, COL_OUT + l, &cc[l])
            }
        }
        for l in 17..25 {
            put(A1, COL_CAP_OUT + l - 17, &cc[l])
        }
        if lay.na > 0 {
            let (ka, kb) = (c.add(&w[1], &w[4]), c.add(&w[0], &w[2]));
            let (ka, kb) = (c.add(&ka, &ep[1]), c.add(&kb, &ep[2]));
            let k = [ka, kb, w[0].clone()];
            let t: Vec<_> = (0..3 * ANDS)
                .map(|i| {
                    if i >= 2 * ANDS && i % ANDS < 5 {
                        cc[5 * (i % ANDS)].clone()
                    } else {
                        c.mul(&k[i / ANDS], &ey[i % ANDS])
                    }
                })
                .collect();
            for (i, x) in t.iter().enumerate() {
                put(AND0, i, x)
            }
        }
        v.extend(constants(STRIDE - 1, &cc[0]));
        v
    })
}
/// What one layer hands to the next.
#[derive(Clone, Debug)]
pub struct Step<V> {
    /// `eta` to `eta^5`.
    pub ep: Vec<V>,
    /// `pl_y`.
    pub ey: Vec<V>,
    /// The point on `z`.
    pub rz: Vec<V>,
    /// The point on the front row, in round order.
    pub rt: Vec<V>,
    /// The claim.
    pub claim: V,
}
/// The claim for the linear check. `k0[i]` is `kf_i`, and `rw[i]` the coefficient of layer `i`'s round
/// constant.
pub fn last_form<C: Ctx>(
    c: &mut C,
    s: Step<C::V>,
    mut carried: Vec<Carried<C::V>>,
    k0: &[C::V],
    rw: &[C::V],
) -> LayerClaim<C::V> {
    c.scope("form", |c| {
        let gam: Vec<_> = (0..25).map(|l| c.mul(&s.ep[l % 5], &s.ey[l / 5])).collect();
        let mut scale = vec![c.one(), k0[0].clone()];
        for k in 1..STRIDE - 1 {
            let n = c.mul(&scale[k], &k0[k]);
            scale.push(n)
        }
        for i in (0..STRIDE - 1).rev() {
            carried.extend(constants(i, &rw[i]))
        }
        LayerClaim { gam, rz: s.rz, rho: by_bit(&s.rt), carried, scale, claim: s.claim }
    })
}
/// Elements that the six layers read.
pub fn elements(lay: &Layout) -> usize {
    let v = row_vars(lay);
    (12 + 9 + 2 * lay.lu + 3 * (v - lay.lu) + 5) + (STRIDE - 1) * (27 + 2 * v + 5)
}
