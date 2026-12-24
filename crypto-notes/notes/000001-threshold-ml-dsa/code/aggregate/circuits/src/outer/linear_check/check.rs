//! The linear check and the ring switch on the verifier's side.
use super::super::context::Ctx;
use super::super::keccak_layers::Carried;
use super::super::keccak_layers::LayerClaim;
use super::super::keccak_layers::Src;
use super::super::keccak_layers::weights::mul_add;
use super::super::ledger::Ledger;
use super::super::transcript::Verifier;
use super::*;
use crate::outer::keccak::RHO;
use crate::outer::keccak::pi;

/// The sum of `lam_z` over the set bits of `w`.
pub(super) fn lam_bits<C: Ctx>(c: &C, lam: &[C::V], w: u64) -> C::V {
    let t: Vec<C::V> = (0..64).filter(|z| w >> z & 1 == 1).map(|z| lam[z].clone()).collect();
    c.sum(&t)
}

/// `lin + sum a_i b_i` as a new element.
pub(super) fn dot_add<C: Ctx>(c: &mut C, a: &[C::V], b: &[C::V], lin: &C::V) -> C::V {
    if a.len() == 1 {
        return mul_add(c, &a[0], &b[0], lin);
    }
    let w = c.hint_e(a.iter().zip(b).fold(c.val(lin), |s, (x, y)| s + c.val(x) * c.val(y)));
    let r = c.add(&w, lin);
    c.assert_dot(a, b, &r, "dot_add");
    w
}
/// `(1 + a) b`, from a row that does not read the constant.
pub(super) fn not_mul<C: Ctx>(c: &mut C, a: &C::V, b: &C::V) -> C::V {
    mul_add(c, a, b, b)
}
pub(super) fn dot1<C: Ctx>(c: &mut C, a: &[C::V], b: &[C::V]) -> C::V {
    if a.len() == 1 { c.mul(&a[0], &b[0]) } else { c.dot(a, b) }
}
/// The carried words with the set of kinds in which each holds. Two in a row that differ in class 0 or 1
/// alone count as one. The rule reads the shape alone, so each context makes the same circuit.
pub(super) fn shared<'a, C: Ctx>(c: &C, f: &'a LayerClaim<C::V>) -> Vec<(u16, &'a Carried<C::V>)> {
    let (mut out, mut i) = (Vec::new(), 0);
    while i < f.carried.len() {
        let e = &f.carried[i];
        match f.carried.get(i + 1) {
            Some(n) if e.kind % 4 == 0 && n.kind == e.kind + 1 && n.src == e.src && n.origin == e.origin => {
                assert!(c.val(&e.cc) == c.val(&n.cc), "paired entries share their coefficient");
                out.push((3 << e.kind, e));
                i += 2;
            }
            _ => {
                out.push((1 << e.kind, e));
                i += 1
            }
        }
    }
    out
}
/// The distinct keys, in the order in which they first appear.
pub(super) fn keys<T, K: PartialEq>(v: &[T], key: impl Fn(&T) -> K) -> Vec<K> {
    let mut o = Vec::new();
    for x in v {
        let k = key(x);
        if !o.contains(&k) {
            o.push(k)
        }
    }
    o
}
/// `qb` for sets of kinds of one half, each computed once.
pub struct Factors<V> {
    pub(super) rj: V,
    pub(super) rg: [(usize, usize); 4],
    pub(super) lt: Vec<(usize, V)>,
    pub(super) done: Vec<(u8, Option<[V; 2]>)>,
}
impl<V: Clone> Factors<V> {
    pub(super) fn bounds(rg: &[(usize, usize); 4], classes: u8) -> Vec<usize> {
        let mut b: Vec<usize> = Vec::new();
        for k in (0..4).filter(|k| classes >> k & 1 == 1) {
            let (lo, hi) = rg[k];
            if lo < hi {
                for n in [lo, hi] {
                    match b.iter().position(|&x| x == n) {
                        Some(i) => {
                            b.remove(i);
                        }
                        None => b.push(n),
                    }
                }
            }
        }
        b.retain(|&n| n > 0);
        b
    }
    /// The factor of a set of kinds, given as a mask; `None` if the set has no bank.
    pub fn get<C: Ctx<V = V>>(
        &mut self,
        c: &mut C,
        mask: u16,
        lt: &mut impl FnMut(&mut C, usize) -> V,
    ) -> Option<V> {
        assert!(mask & 0x0f == 0 || mask & 0xf0 == 0);
        let j = (mask & 0xf0 != 0) as usize;
        let classes = ((mask | mask >> 4) & 15) as u8;
        if !self.done.iter().any(|x| x.0 == classes) {
            let b = Self::bounds(&self.rg, classes);
            let r = (!b.is_empty()).then(|| {
                let t: Vec<V> = b
                    .iter()
                    .map(|&n| match self.lt.iter().find(|x| x.0 == n) {
                        Some(x) => x.1.clone(),
                        None => {
                            let v = lt(c, n);
                            self.lt.push((n, v.clone()));
                            v
                        }
                    })
                    .collect();
                let s = c.sum(&t);
                let p = c.mul(&self.rj, &s);
                [c.add(&s, &p), p]
            });
            self.done.push((classes, r));
        }
        self.done.iter().find(|x| x.0 == classes).unwrap().1.as_ref().map(|x| x[j].clone())
    }
}
/// The factors, from the sums `lt(n)` over the banks below `n`.
pub fn factors<C: Ctx>(lay: &Layout, rj: &C::V) -> Factors<C::V> {
    Factors { rj: rj.clone(), rg: class_ranges(lay), lt: Vec::new(), done: Vec::new() }
}
/// The sum of `eq(r, b)` over `b < n`, by steps that do not read the constant.
pub fn below<C: Ctx>(c: &mut C, r: &[C::V], n: usize) -> C::V {
    if n >> r.len() != 0 {
        return c.one();
    }
    let mut ge: Option<C::V> = None;
    for (k, x) in r.iter().enumerate() {
        ge = match (n >> k & 1, ge) {
            (1, None) => Some(x.clone()),
            (1, Some(p)) => Some(c.mul(x, &p)),
            (_, None) => None,
            (_, Some(p)) => {
                let l = c.add(x, &p);
                Some(mul_add(c, x, &p, &l))
            }
        };
    }
    ge.map_or_else(|| c.zero(), |g| c.add(&g, &c.one()))
}
/// A short loop written out, so that its rows share instances with the code around it.
pub(super) fn inline<C: Ctx, R>(c: &mut C, n: usize, mut f: impl FnMut(&mut C, usize) -> R) -> Vec<R> {
    (0..n).map(|i| f(c, i)).collect()
}
/// The bits that round constants can have.
pub const RC_BITS: u64 = 1 | 1 << 1 | 1 << 3 | 1 << 7 | 1 << 15 | 1 << 31 | 1 << 63;
/// `lz_z` at those bits, and zero elsewhere.
pub fn lam_needed<C: Ctx>(c: &mut C, f: &LayerClaim<C::V>) -> Vec<C::V> {
    let need = f.carried.iter().fold(0u64, |m, e| if let Src::Const(w) = e.src { m | w } else { m });
    assert!(need & !RC_BITS == 0, "the constants are round constants");
    {
        let (r, mut lam) = (&f.rz, vec![c.zero(); 64]);
        let (mut pre, mut suf) = (vec![r[0].clone()], vec![c.add(&r[5], &c.one())]);
        for k in 1..6 {
            let (p, q) = (c.mul(&pre[k - 1], &r[k]), not_mul(c, &r[5 - k], &suf[k - 1]));
            pre.push(p);
            suf.push(q)
        }
        (lam[0], lam[63]) = (suf[5].clone(), pre[5].clone());
        for t in 1..6 {
            lam[(1 << t) - 1] =
                if t == 5 { not_mul(c, &r[5], &pre[4]) } else { c.mul(&pre[t - 1], &suf[5 - t]) }
        }
        lam
    }
}
/// `start` plus the part of the claim that carried constants make.
pub(super) fn add_constants<C: Ctx>(
    lay: &Layout,
    c: &mut C,
    f: &LayerClaim<C::V>,
    lam: &[C::V],
    start: &C::V,
) -> C::V {
    c.scope("lin.const", |c| {
        let rb = &f.rho[lay.lu + 1..];
        let mut fac = factors::<C>(lay, &f.rho[lay.lu]);
        let mut lt = |c: &mut C, n: usize| below(c, rb, n);
        let ent: Vec<_> = shared(c, f)
            .into_iter()
            .filter_map(|(m, e)| if let Src::Const(w) = e.src { Some((m, w, e)) } else { None })
            .collect();
        let mut kap: Vec<C::V> = Vec::new();
        for i in 0..ent.len() {
            let twin =
                i > 0 && (ent[i - 1].0, ent[i].0) == (3, 3 << 4) && ent[i - 1].2.origin == ent[i].2.origin;
            assert!(
                !twin || c.val(&ent[i - 1].2.cc) == c.val(&ent[i].2.cc),
                "a layer's constants share their coefficient"
            );
            let k = if twin {
                kap[i - 1].clone()
            } else {
                c.mul(&ent[i].2.cc, &f.scale[ent[i].2.origin as usize])
            };
            kap.push(k);
        }
        let (mut a, mut b) = (Vec::new(), Vec::new());
        for m in keys(&ent, |e| e.0) {
            let Some(k) = fac.get(c, m, &mut lt) else {
                continue;
            };
            let (x, y): (Vec<_>, Vec<_>) = (0..ent.len())
                .filter(|&i| ent[i].0 == m)
                .map(|i| (kap[i].clone(), lam_bits(c, lam, ent[i].1)))
                .unzip();
            a.push(k);
            b.push(dot1(c, &x, &y));
        }
        if a.is_empty() { start.clone() } else { dot_add(c, &a, &b, start) }
    })
}

/// `Rs(d)` for every `d`, in six butterfly steps.
pub fn correlate<C: Ctx>(c: &mut C, a: &[C::V], s: &[C::V]) -> Vec<C::V> {
    let mut t = s.to_vec();
    c.each("lin.bfly", 6, |c, i| {
        let (k, prev) = (5 - i, core::mem::take(&mut t));
        t = c.each("d", 64, |c, e| {
            let (x, y) = (&prev[e], &prev[(e + (1 << k)) % 64]);
            let d = c.add(x, y);
            mul_add(c, &a[k], &d, x)
        });
    });
    (0..64).map(|d| t[(64 - d) % 64].clone()).collect()
}

/// An input of [`horner`].
pub enum Hx<V> {
    /// An expression.
    Lin(V),
    /// A product, which the step takes without an element of its own.
    Prod(V, V),
}
/// `x_0 + g_1 frob(x_1 + g_2 frob(x_2 + ...))`, where challenge `j` serves steps `32 j + 1` to `32 j + 32`.
pub fn horner<C: Ctx>(c: &mut C, ch: &[C::V], x: &[Hx<C::V>]) -> C::V {
    let mut acc = match &x[63] {
        Hx::Lin(v) => v.clone(),
        Hx::Prod(a, b) => c.mul(a, b),
    };
    c.each("lin.horner", 63, |c, j| {
        let i = 63 - j;
        let s = c.sq(&acc);
        let g = &ch[(i - 1) / RS_STEP];
        acc = match &x[i - 1] {
            Hx::Lin(v) => {
                let o = c.hint_e(c.val(g) * c.val(&s) + c.val(v));
                let m = c.add(&o, v);
                c.assert_mul(g, &s, &m, "horner");
                o
            }
            Hx::Prod(a, b) => {
                let o = c.hint_e(c.val(g) * c.val(&s) + c.val(a) * c.val(b));
                c.assert_group(&[g.clone(), a.clone()], &[s.clone(), b.clone()], &o, "horner");
                o
            }
        };
    });
    acc
}
/// `T_bits`.
pub fn rs_target<C: Ctx>(c: &mut C, ch: &[C::V], s: &[C::V]) -> C::V {
    let u: Vec<Hx<C::V>> = c.each("lin.moore", 64, |c, i| {
        let v = c.lincomb_k(s, &unfrob()[i]);
        Hx::Lin(c.fix(&v))
    });
    horner(c, ch, &u)
}
/// The ring switch's weight at a point: the first sum of `w0`.
pub fn weight_at<C: Ctx>(c: &mut C, cl: &BitClaim<C::V>, p: &[C::V]) -> C::V {
    assert!(p.len() == cl.rho.len());
    c.scope("lin.weight", |c| {
        let one = c.one();
        // The factors f_(i,k) = frob^-i(1 + p_k) + rho_k satisfy f_(i,k)^2 = f_(i-1,k) + rho_k^2 + rho_k.
        let tab = c.each("lin.start", p.len(), |c, k| {
            let v = c.sum(&[one.clone(), p[k].clone(), cl.rho[k].clone()]);
            [c.fix(&v), not_mul(c, &cl.rho[k], &cl.rho[k])]
        });
        let split = |c: &mut C, f: &[C::V]| {
            let n = f.len();
            let p = c.prod(&f[..n - 1]);
            Hx::Prod(p, f[n - 1].clone())
        };
        let mut f: Vec<C::V> = tab.iter().map(|t| t[0].clone()).collect();
        let mut x = vec![split(c, &f)];
        x.extend(c.each("lin.ladder", 63, |c, _| {
            let prev = core::mem::take(&mut f);
            f = c.each("k", prev.len(), |c, k| {
                let v = c.add(&prev[k], &tab[k][1]);
                let r = c.hint_e(sqrt_fast(c.val(&v)));
                c.assert_mul(&r, &r, &v, "square root");
                r
            });
            split(c, &f)
        }));
        horner(c, &cl.c, &x)
    })
}

/// The linear check, then the ring switch.
pub fn verify<C: Ctx>(lay: &Layout, c: &mut C, tr: &mut Verifier<C>, f: &LayerClaim<C::V>) -> BitClaim<C::V> {
    let (rho, s) = verify_slices(lay, c, tr, f);
    c.scope("ring", |c| {
        let ch = tr.chals(c, RS_CHALS);
        let target = rs_target(c, &ch, &s);
        BitClaim { rho, c: ch, target }
    })
}
/// The linear check alone: the point `rp` and `s_0` to `s_63`.
pub fn verify_slices<C: Ctx>(
    lay: &Layout,
    c: &mut C,
    tr: &mut Verifier<C>,
    f: &LayerClaim<C::V>,
) -> (Vec<C::V>, Vec<C::V>) {
    c.scope("lin", |c| {
        let (lu, lb, lbf) = (lay.lu, lay.lb(), lay.lb_front());
        assert!(f.rho.len() == lu + 1 + lbf && f.rz.len() == 6 && f.gam.len() == 25);
        let mut claim = {
            let lam = lam_needed(c, f);
            add_constants(lay, c, f, &lam, &f.claim)
        };
        let rs = c.each("lin.round", 6 + lbf, |c, _| {
            let m = tr.read_es(c, 2);
            let x = tr.chal(c);
            let l = c.add(&m[1], &claim);
            let t = mul_add(c, &x, &m[1], &l);
            claim = mul_add(c, &x, &t, &m[0]);
            x
        });
        let s = tr.read_list(c, 64);
        let one = c.one();
        let (rc, rb) = (&rs[..6], &rs[6..]);
        let ecol = c.eq_wires(rc);
        // lt(n), from the low bit up. Banks from 2^lf on weigh nothing.
        let mut full = one.clone();
        let t = inline(c, lbf, |c, k| {
            let (r, x) = (&f.rho[lu + 1 + k], &rb[k]);
            let (t1, n1) = (c.mul(r, x), c.add(r, x));
            let n0 = c.add(&n1, &t1);
            let g = if k == 0 { c.add(&n0, &one) } else { not_mul(c, &n0, &full) };
            full = if k == 0 { c.add(&n1, &one) } else { not_mul(c, &n1, &full) };
            [n0, t1, g]
        });
        let mut lt = |c: &mut C, n: usize| {
            if n >> lbf != 0 {
                return full.clone();
            }
            let mut v: Option<C::V> = None;
            for (k, t) in t.iter().enumerate() {
                v = match (n >> k & 1, v) {
                    (1, None) => Some(t[2].clone()),
                    (1, Some(p)) => Some(mul_add(c, &t[1], &p, &t[2])),
                    (_, None) => None,
                    (_, Some(p)) => Some(not_mul(c, &t[0], &p)),
                };
            }
            v.unwrap_or_else(|| c.zero())
        };
        let mut fac = factors::<C>(lay, &f.rho[lu]);
        let r = correlate(c, &f.rz, &s);
        // The 50 products go in the order of the table, so that a row instance reads few instances of it.
        let mut by: Vec<(usize, usize)> =
            (0..50).map(|i| ((64 - RHO[i / 2] as usize - i % 2) % 64, i)).collect();
        by.sort();
        let mut gr = vec![c.zero(); 50];
        for (i, x) in c.each("lin.rot", 50, |c, n| {
            let (e, i) = by[n];
            (i, c.mul(&f.gam[pi(i / 2)], &r[(64 - e) % 64]))
        }) {
            gr[i] = x
        }
        let cx = inline(c, 5, |c, x| {
            let v = c.sum(
                &(0..5)
                    .flat_map(|y| {
                        [gr[2 * ((x + 1) % 5 + 5 * y)].clone(), gr[2 * ((x + 4) % 5 + 5 * y) + 1].clone()]
                    })
                    .collect::<Vec<_>>(),
            );
            c.fix(&v)
        });
        let wt = inline(c, 25, |c, l| {
            let v = c.add(&gr[2 * l], &cx[l % 5]);
            c.fix(&v)
        });
        // The lanes, gathered by the set of kinds in which lane l sits in column col.
        let mut at: Vec<(u16, usize, usize)> = Vec::new();
        for l in 0..25 {
            for kind in LANE_KINDS {
                if let Some(col) = lane_col(l, kind) {
                    match at.iter_mut().find(|x| (x.1, x.2) == (l, col)) {
                        Some(x) => x.0 |= 1 << kind,
                        None => at.push((1 << kind, l, col)),
                    }
                }
            }
        }
        let (mut a, mut b) = (Vec::new(), Vec::new());
        for m in keys(&at, |x| x.0) {
            let Some(k) = fac.get(c, m, &mut lt) else {
                continue;
            };
            let (x, y): (Vec<_>, Vec<_>) =
                at.iter().filter(|x| x.0 == m).map(|&(_, l, col)| (ecol[col].clone(), wt[l].clone())).unzip();
            a.push(k);
            b.push(dot1(c, &x, &y));
        }
        let ent: Vec<_> = shared(c, f)
            .into_iter()
            .filter_map(|(m, e)| if let Src::Col(col) = e.src { Some((m, col as usize, e)) } else { None })
            .collect();
        for o in keys(&ent, |e| e.2.origin) {
            let (mut ka, mut kb) = (Vec::new(), Vec::new());
            for m in keys(&ent, |e| e.0) {
                let (x, y): (Vec<_>, Vec<_>) = ent
                    .iter()
                    .filter(|e| e.0 == m && e.2.origin == o)
                    .map(|e| (e.2.cc.clone(), ecol[e.1].clone()))
                    .unzip();
                if x.is_empty() {
                    continue;
                }
                let Some(k) = fac.get(c, m, &mut lt) else {
                    continue;
                };
                ka.push(k);
                kb.push(dot1(c, &x, &y));
            }
            if ka.is_empty() {
                continue;
            }
            a.push(c.mul(&r[0], &f.scale[o as usize]));
            b.push(dot1(c, &ka, &kb));
        }
        c.assert_dot(&a, &b, &claim, "lincheck");
        let zeros: Vec<C::V> = (0..lb - lbf).map(|_| c.zero()).collect();
        ([&f.rho[..lu], &rs[..], &zeros[..]].concat(), s)
    })
}

/// The round errors of the linear check.
pub fn ledger_slices(lay: &Layout, l: &mut Ledger, small: bool) {
    for k in 0..6 + lay.lb_front() {
        let s = format!("lin: column round {k}");
        if small { l.round_e2(s, 2.0, l.short_nonce(2)) } else { l.round(s, 2.0) }
    }
}
/// The same, with the ring switch.
pub fn ledger(lay: &Layout, l: &mut Ledger) {
    ledger_slices(lay, l, false);
    l.round("lin: ring switch", 2f64.powi(32) + 2f64.powi(31));
}
