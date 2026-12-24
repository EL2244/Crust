//! The binary layer at the top of a tree of odd height (Dense, aggregate-inner-proof.md, section 1). Its
//! rounds bind the row coordinates above the lanes, then the position coordinates, then the three lane
//! coordinates, and it ends by sending the two children's values.

use super::*;
use crate::boolean::field::batch_inv;
use crate::boolean::field::eq_at;
use crate::boolean::transcript::Challenger;
#[cfg(not(feature = "wide"))]
use crate::lattice::products::{cl0, cl1};

/// Adds the products of cnt groups of operands to the accumulators of the eight grid points (0, 0), (1, 0),
/// (0, 1), (inf, 0), (inf, 1), (0, inf), (1, inf) and (inf, inf). p[u] points at the (left, right) pairs of
/// corner u = a + 2 b.
///
/// # Safety
/// Each p[u] points at 2 cnt readable elements.
#[inline(always)]
unsafe fn grid2(acc: &mut [Acc; 8], p: [*const E8; 4], cnt: usize) {
    // SAFETY: as the caller promises.
    unsafe {
        #[cfg(feature = "wide")]
        macro_rules! pt {
            ($k:expr, |$i:ident| $f:expr) => {
                let f = |$i: usize| $f;
                let mut a = acc[$k];
                for x in 0..cnt / 2 {
                    a.add2(f(4 * x), f(4 * x + 1), f(4 * x + 2), f(4 * x + 3));
                }
                if cnt & 1 == 1 {
                    a.add(f(2 * cnt - 2), f(2 * cnt - 1))
                }
                acc[$k] = a;
            };
        }
        #[cfg(not(feature = "wide"))]
        macro_rules! pt {
            ($k:expr, |$i:ident| $f:expr) => {
                let f = |$i: usize| $f;
                let mut s = [zero(); 12];
                for x in 0..cnt / 2 {
                    let (a, b, c, d) = (f(4 * x).0, f(4 * x + 1).0, f(4 * x + 2).0, f(4 * x + 3).0);
                    let mut t = |k: usize, a: V, b: V, c: V, d: V| {
                        s[k] = xor3(s[k], cl0(a, b), cl0(c, d));
                        s[6 + k] = xor3(s[6 + k], cl1(a, b), cl1(c, d));
                    };
                    t(3, xor(a[0], a[1]), xor(b[0], b[1]), xor(c[0], c[1]), xor(d[0], d[1]));
                    t(4, xor(a[0], a[2]), xor(b[0], b[2]), xor(c[0], c[2]), xor(d[0], d[2]));
                    t(5, xor(a[1], a[2]), xor(b[1], b[2]), xor(c[1], c[2]), xor(d[1], d[2]));
                    for k in 0..3 {
                        t(k, a[k], b[k], c[k], d[k])
                    }
                }
                let a = &mut acc[$k];
                for o in 0..2 {
                    let (s, a) = (&s[6 * o..], &mut a.0[4 * o..]);
                    a[0] = xor(a[0], s[0]);
                    a[1] = xor(xor3(a[1], s[1], s[2]), s[5]);
                    a[2] = xor3(a[2], s[3], s[5]);
                    a[3] = xor3(a[3], s[4], s[1]);
                }
                if cnt & 1 == 1 {
                    a.add(f(2 * cnt - 2), f(2 * cnt - 1))
                }
            };
        }
        pt!(0, |i| *p[0].add(i));
        pt!(1, |i| *p[1].add(i));
        pt!(2, |i| *p[2].add(i));
        pt!(3, |i| (*p[0].add(i)).add(*p[1].add(i)));
        pt!(4, |i| (*p[2].add(i)).add(*p[3].add(i)));
        pt!(5, |i| (*p[0].add(i)).add(*p[2].add(i)));
        pt!(6, |i| (*p[1].add(i)).add(*p[3].add(i)));
        pt!(7, |i| add3(*p[0].add(i), *p[1].add(i), *p[2].add(i)).add(*p[3].add(i)));
    }
}
/// The rounds of a layer's sumcheck, with the running claim.
struct Rounds<'a> {
    tr: &'a mut Prover,
    claim: E,
}
impl Rounds<'_> {
    /// A round of degree 2 with the factor eq(tau, .) taken out (EqR_2): from t(0) = t0 and the leading
    /// coefficient tinf it sends (c1, c2), with c1 from the claim by c0 = claim + tau (c1 + c2), and draws
    /// the challenge. tau_inv is 1 / tau.
    fn round(&mut self, tau_inv: E, t0: E, tinf: E) -> E {
        let c1 = (self.claim + t0) * tau_inv + tinf;
        self.tr.write(c1);
        self.tr.write(tinf);
        let r = self.tr.challenge();
        self.claim = t0 + r * (c1 + r * tinf);
        r
    }
    /// Two rounds from the values at the eight points of a grid, a bound first, and the two challenges. pad
    /// is the part of the absent nodes, which the first three points take too.
    fn grid(&mut self, g: &[E; 8], pad: E, ia: E, tb: E, ib: E) -> (E, E) {
        let (g00, g10, g01) = (g[0] + pad, g[1] + pad, g[2] + pad);
        let ra = self.round(ia, g00 + tb * (g00 + g01), g[3] + tb * (g[3] + g[4]));
        let ip = |f0: E, f1: E, fi: E| f0 + ra * (f0 + f1 + fi + ra * fi);
        (ra, self.round(ib, ip(g00, g10, g[3]), ip(g[5], g[6], g[7])))
    }
}
/// The weights eq((a, b), (ra, rb)) of the corners a + 2 b, by which four row vectors fold into one.
fn corner(ra: E, rb: E) -> [E; 4] {
    let c11 = ra * rb;
    [E::ONE + ra + rb + c11, ra + c11, rb + c11, c11]
}
/// How a level's parents lie: xc in all, cx to a chunk, in nch chunks.
struct Shape {
    xc: usize,
    cx: usize,
    nch: usize,
}
impl ProductTrees<'_> {
    /// One pass over a stored level: for a chunk ch, a row vector v and a batch of cnt places from x, make
    /// gives where the (e left, right) pairs lie, and init the chunk's own data. With q row vectors left, the
    /// pass returns the sums of the next two rounds (q at least 4) or of the next one (q = 2).
    #[inline(always)]
    fn pass<C>(
        &self,
        sh: &Shape,
        q: usize,
        row: &[E],
        init: impl Fn(usize) -> C + Sync,
        make: impl Fn(&C, usize, usize, usize, usize) -> *const E8 + Sync,
    ) -> [E; 8] {
        let &Shape { xc, cx, nch } = sh;
        let g = q.min(4);
        let q = q / g;
        let w = eq8(&row[..3 + q.trailing_zeros() as usize]);
        let (nb, bl) = split(nch, cx.min(xc), q);
        sum8(pool::map(nch * nb, xc * q * g >= BIG, |k| {
            let (ch, b) = (k / nb, k % nb);
            let (c, cn, mut tot) = (init(ch), cx.min(xc - ch * cx), [Acc::new(); 8]);
            for v in b * bl..(b + 1) * bl {
                let mut acc = [Acc::new(); 8];
                for x in (0..cn).step_by(8) {
                    let cnt = 8.min(cn - x);
                    let mut p = [core::ptr::null(); 4];
                    for u in 0..g {
                        p[u] = make(&c, ch, v + q * if g == 4 { 2 * (u & 1) + (u >> 1) } else { u }, x, cnt);
                    }
                    // SAFETY: for each u < g, make gave a pointer at the 2 cnt elements of this batch.
                    unsafe {
                        if g == 4 {
                            grid2(&mut acc, p, cnt)
                        } else if g == 2 {
                            for i in 0..cnt {
                                let (l, r) = (*p[0].add(2 * i), *p[0].add(2 * i + 1));
                                acc[0].add(l, r);
                                acc[1].add(l.add(*p[1].add(2 * i)), r.add(*p[1].add(2 * i + 1)));
                            }
                        }
                    }
                }
                if g > 1 {
                    for k in 0..if g == 4 { 8 } else { 2 } {
                        tot[k].add(acc[k].reduce(), w[v]);
                    }
                }
            }
            if g > 1 { hsum8(crate::boolean::arr::map(tot, |t| t.reduce())) } else { [E::ZERO; 8] }
        }))
    }
    /// The row rounds down to the eight lanes, on level h, which is folded in place: first each left child is
    /// weighed by eq(pos, its parent), then two rounds a pass while more than one row bit is left above the
    /// lanes, and one round for the last.
    fn rows(&self, rs: &mut Rounds, h: usize, c: &LevelClaim, inv: &[E], sh: &Shape, pad: E, row: &mut [E]) {
        let &Shape { xc, cx, .. } = sh;
        let (mut m, mut q) = (self.log_rows, self.nvec());
        let lc = c.pos.len() / 2;
        let (lo, hi) = (eq_table(&c.pos[..lc]), eq_table(&c.pos[lc..]));
        let ew = |ch: usize| -> Vec<E> {
            self.ix.ids[h + 1][ch * cx..xc.min((ch + 1) * cx)]
                .iter()
                .map(|x| lo[*x as usize & ((1 << lc) - 1)] * hi[*x as usize >> lc])
                .collect()
        };
        let (nv, buf) = (q, SyncPtr(self.levels[h - self.base].ptr()));
        // SAFETY: at is called with a chunk, a row vector and a place of the chunk, all inside level h as
        // shape sized it.
        let at =
            move |ch: usize, v: usize, x: usize| unsafe { buf.get().add((ch * nv + v) * cx * 2 + 2 * x) };
        // SAFETY: each task reads and writes the places of its own chunk in its own row vectors.
        let mut g = self.pass(sh, q, &c.row, ew, |e, ch, v, x, cnt| unsafe {
            let p = at(ch, v, x);
            for i in 0..cnt {
                ahead(p.add(2 * i));
                ahead(p.add(2 * i + 1));
                *p.add(2 * i) = mul(*p.add(2 * i), E8::splat(e[x + i]))
            }
            p
        });
        while m > 3 {
            if m == 4 {
                let r = rs.round(inv[3], g[0] + pad, g[1]);
                row[3] = r;
                let r = E8::splat(r);
                self.pass(
                    sh,
                    1,
                    &c.row,
                    |_| (),
                    // SAFETY: each task reads and writes the places of its own chunk in its own row vectors.
                    |_, ch, v, x, cnt| unsafe {
                        let (p, o) = (at(ch, v, x), at(ch, v + 1, x));
                        for i in 0..2 * cnt {
                            let z = *p.add(i);
                            *p.add(i) = z.add(mul(z.add(*o.add(i)), r));
                        }
                        p
                    },
                );
                break;
            }
            let (ra, rb) = rs.grid(&g, pad, inv[m - 1], c.row[m - 2], inv[m - 2]);
            row[m - 1] = ra;
            row[m - 2] = rb;
            let co = crate::boolean::arr::map(corner(ra, rb), E8::splat);
            m -= 2;
            q /= 4;
            let off = [0, 2 * q, q, 3 * q];
            g = self.pass(
                sh,
                q,
                &c.row,
                |_| (),
                // SAFETY: each task reads and writes the places of its own chunk in its own row vectors.
                |_, ch, v, x, cnt| unsafe {
                    let p = crate::boolean::arr::map(off, |o| at(ch, v + o, x));
                    for i in 0..2 * cnt {
                        for u in 0..4 {
                            ahead(p[u].add(i))
                        }
                        let z = *p[0].add(i);
                        let mut a = Acc::new();
                        for u in 1..4 {
                            a.add(z.add(*p[u].add(i)), co[u]);
                        }
                        *p[0].add(i) = a.reduce().add(z);
                    }
                    p[0]
                },
            );
        }
    }
    /// A binary layer: from a claim on level h + 1 to one on level h, which is stored and is folded in place.
    pub(super) fn layer(&self, tr: &mut Prover, h: usize, c: &LevelClaim) -> LevelClaim {
        let (n, np, xc) = (self.log_rows, c.pos.len(), self.ix.ids[h + 1].len());
        let Index { ids, kids, .. } = &self.ix;
        assert!(h >= self.base && c.row.len() == n && h + 1 + np == ids.len() - 1);
        let w2 = [0, 1].map(|_| Scratch::new(4 * xc + 512));
        let cx = Self::cx(h);
        let sh = Shape { xc, cx, nch: xc.div_ceil(cx) };
        let mut inv: Vec<E> =
            c.row.iter().chain(&c.pos).copied().chain(c.pos.iter().map(|p| E::ONE + *p)).collect();
        batch_inv(&mut inv);
        let hole =
            |k: usize, y: usize, side: usize| eq_at(&c.pos[k..], 2 * ids[h + 2 + k][y] as usize + side);
        // pads[k] is the weight eq(pos[k..], .) of the absent nodes of level h + 1 + k, whose value is one.
        let mut pads = vec![E::ZERO; np + 1];
        for k in (0..np).rev() {
            pads[k] = pads[k + 1];
            if ids[h + 1 + k].len() < 2 * ids[h + 2 + k].len() {
                for (y, kd) in kids[h + 2 + k].iter().enumerate() {
                    for s in 0..2 {
                        if kd[s] == ABSENT {
                            pads[k] += hole(k, y, s)
                        }
                    }
                }
            }
        }
        let (mut rs, mut row, mut pos, pad) =
            (Rounds { tr, claim: c.value }, c.row.clone(), c.pos.clone(), pads[0]);
        self.rows(&mut rs, h, c, &inv, &sh, pad, &mut row);
        let wl = eq8(&c.row[..3])[0];
        // The position rounds. Place x lies at src + (x / cx) stride + 2 (x % cx), and each round writes its
        // results, compact, into the other buffer.
        let (mut src, mut dst, mut lcx, mut stride) = (
            SyncPtr(self.levels[h - self.base].ptr()),
            SyncPtr(w2[0].ptr()),
            cx.trailing_zeros(),
            self.nvec() * cx * 2,
        );
        for k in 0..np {
            let kd = &kids[h + 2 + k];
            let (i1, i0) = (inv[n + k], inv[n + np + k]);
            let per =
                if kd.len() >= 2 * BIG { kd.len().div_ceil(2 * pool::threads()).max(32) } else { kd.len() };
            let nt = kd.len().div_ceil(per);
            let get = |y: usize, s: usize| -> Result<*const E8, E> {
                let x = kd[y][s] as usize;
                if kd[y][s] == ABSENT {
                    Err(hole(k, y, s))
                } else {
                    // SAFETY: x is the place of a present child, which lies in src.
                    Ok(unsafe { src.get().add((x >> lcx) * stride + 2 * (x & ((1 << lcx) - 1))) })
                }
            };
            let at = |p: &Result<*const E8, E>| match p {
                // SAFETY: p points at the pair of a present child.
                Ok(p) => unsafe { *(*p as *const [E8; 2]) },
                Err(e) => [E8::splat(*e), one8()],
            };
            let g = sum8(pool::map(nt, true, |t| {
                let mut s = [Acc::new(); 3];
                for y in per * t..kd.len().min(per * t + per) {
                    let (p, q) = (at(&get(y, 0)), at(&get(y, 1)));
                    s[0].add(p[0], p[1]);
                    s[1].add(p[0], q[1]);
                    s[2].add(q[0], p[1].add(q[1]));
                }
                let mut o = [E8::zero(); 8];
                for i in 0..3 {
                    o[i] = mul(s[i].reduce(), wl)
                }
                hsum8(o)
            }));
            let r = rs.round(i1, i0 * g[0] + pads[k + 1], i0 * (g[0] + g[1]) + i1 * g[2]);
            pos[k] = r;
            let (f0, f1, r) = (E8::splat((E::ONE + r) * i0), E8::splat(r * i1), E8::splat(r));
            pool::run(nt, true, &|t| {
                for y in per * t..kd.len().min(per * t + per) {
                    let (p, q) = (at(&get(y, 0)), at(&get(y, 1)));
                    let mut s = Acc::new();
                    s.add(p[0], f0);
                    s.add(q[0], f1);
                    // SAFETY: task t writes the pairs of its own parents into dst, which holds a pair for
                    // each parent.
                    unsafe {
                        let o = dst.get().add(2 * y);
                        *o = s.reduce();
                        *o.add(1) = p[1].add(mul(p[1].add(q[1]), r));
                    }
                }
            });
            src = dst;
            dst = SyncPtr(w2[(k + 1) & 1].ptr());
            lcx = 31;
            stride = 0;
        }
        // SAFETY: after the position rounds src holds one pair. The lane rounds follow, from the top lane bit
        // down.
        let (mut l, mut r) = unsafe { ((*src.get()).to_array(), (*src.get().add(1)).to_array()) };
        for k in (0..3).rev() {
            let (hf, w) = (1 << k, eq_table(&c.row[..k]));
            let t0 = (0..hf).map(|i| w[i] * l[i] * r[i]).sum();
            let ti = (0..hf).map(|i| w[i] * (l[i] + l[i + hf]) * (r[i] + r[i + hf])).sum();
            let x = rs.round(inv[k], t0, ti);
            row[k] = x;
            for i in 0..hf {
                l[i] = l[i] + x * (l[i] + l[i + hf]);
                r[i] = r[i] + x * (r[i] + r[i + hf]);
            }
        }
        rs.tr.write_whole(&[l[0], r[0]]);
        let mu = rs.tr.challenge();
        pos.insert(0, mu);
        LevelClaim { row, pos, value: l[0] + mu * (l[0] + r[0]) }
    }
}
