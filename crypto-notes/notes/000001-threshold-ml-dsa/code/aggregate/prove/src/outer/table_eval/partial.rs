use super::*;

impl Eval {
    /// The row bits of the first row width in use.
    pub(crate) fn width(&self) -> usize {
        self.rbs[0]
    }
    /// Whether the list has no octet, so that its value is zero.
    pub(crate) fn is_empty(&self) -> bool {
        self.octs.is_empty()
    }
    /// The blocks of eight of the row table (side 0) or of the column table (side 1).
    pub(crate) fn blocks(&self, side: usize) -> usize {
        if side == 0 { self.na[0] } else { self.nb }
    }
    /// A price of one evaluation, to balance the work of threads.
    pub(crate) fn cost(&self) -> usize {
        8 * self.diag.iter().map(|d| d[2].div_ceil(8) as usize).sum::<usize>()
            + 30 * self.pts.len()
            + self.items.len()
            + 4 * self.stpl.len()
            + 12 * (self.na[0] + self.nb)
    }
    /// eq(P.sel, sel) Y^l, in every lane.
    pub(super) fn class_const(es: &[E], sel: u8, l: u8) -> E8 {
        let mut c = es[sel as usize];
        for _ in 0..l {
            c = c.mul_y()
        }
        E8::splat(c)
    }
    /// Adds to out the vector over the row instances (side 0) or the column instances (side 1) whose sum
    /// against eq of that side's high coordinates is the value at (pr, pc, es).
    pub(crate) fn fill(&self, side: usize, pr: &[E], pc: &[E], es: &[E], out: &mut [E8]) {
        // SAFETY: the scratch is this evaluator's own, the caller cuts pr and pc from a point of the stack's
        // length, and the assert below checks the form of the plan and the length of out.
        unsafe {
            assert!(
                self.rbs.len() == 1
                    && self.cdiag.is_empty()
                    && self.sets.len() == 1
                    && out.len() >= self.blocks(side)
            );
            let s = self.scratch();
            let [_, soa_a, soa_b, ta, tb, tv, tl, tw, kap, _, _, tt, ..] = s.p;
            let zero = _mm256_setzero_si256();
            // The templates' values take kappa's place.
            self.segments(&s, pr, pc);
            for i in 0..=self.ntpl as u32 {
                sty(kap, i, zero)
            }
            let mut o = 0;
            for &(_, sel, l, end) in &self.classes {
                let c = Self::class_const(es, sel, l);
                while o < end as usize {
                    add8(kap, self.tpl8(o), get8(tt, 8 * o) * c);
                    o += 1
                }
            }
            sty(kap, self.ntpl as u32, zero);
            self.weights(&s, &|_| unreachable!());
            let from = 1 - side;
            self.table(&s, from, if from == 0 { pr } else { pc });
            let (n, (src, dst), (ssoa, dsoa), sums) = (
                [self.na[0], self.nb],
                if side == 0 { (tb, ta) } else { (ta, tb) },
                if side == 0 { (soa_b, soa_a) } else { (soa_a, soa_b) },
                if side == 0 { &self.sa } else { &self.sb },
            );
            let used = if side == 0 { &self.use_a } else { &self.use_b };
            core::ptr::write_bytes(dsoa, 0, 8 * ED * (n[side] + 1));
            for j in 0..n[side] {
                if used[j] & 2 != 0 {
                    core::ptr::write_bytes(dst.add(32 * j), 0, 32)
                }
            }
            core::ptr::write_bytes(dst.add(32 * n[side]), 0, 4 * (sums.len() + 1));
            for (i, g) in self.octs.iter().enumerate() {
                let mut k = pick8(kap, &g.tpl);
                if !g.unit {
                    k = k * pick8(tw, &g.wt)
                }
                if g.hasv {
                    put8(tl, 8 * i, k)
                }
                for q in self.pts.get_unchecked(g.at as usize..(g.at + g.steps) as usize) {
                    add8(dst, &q[side], pick8(src, &q[from]) * k)
                }
            }
            for i in 0..self.diag.len() as u32 {
                sty(tv, i, zero)
            }
            for &[g, v] in &self.vadd {
                sty(tv, v, _mm256_xor_si256(ldy(tv, v), ldy(tl, g)))
            }
            for (k, d) in self.diag.iter().enumerate() {
                let m = E8(crate::outer::arr::from_fn(|l| K8::splat(*tv.add(4 * lane_of(k) + l))));
                let (ps, pd, len) = (ssoa.add(d[from] as usize), dsoa.add(d[side] as usize), d[2] as usize);
                let mut i = 0;
                while i < len {
                    let mask = (0xffu32 >> (8 - (len - i).min(8))) as u8;
                    let v = E8(crate::outer::arr::from_fn(|l| {
                        K8(_mm512_maskz_loadu_epi64(mask, ps.add(8 * l * (n[from] + 1) + i) as *const _))
                    }))
                    .mul_wide(m);
                    for l in 0..ED {
                        let q = pd.add(8 * l * (n[side] + 1) + i);
                        stz(q, v.0[l].reduce_add(K8(ldz(q))).0)
                    }
                    i += 8;
                }
            }
            for (k, &[i0, stride, len]) in sums.iter().enumerate() {
                let x = ldy(dst, (8 * n[side] + k) as u32);
                for i in 0..len {
                    let q = i0 + stride * i;
                    sty(dst, q, _mm256_xor_si256(ldy(dst, q), x))
                }
            }
            for (j, o) in out[..n[side]].iter_mut().enumerate() {
                if used[j] & 1 != 0 {
                    *o += E8(crate::outer::arr::from_fn(|l| K8(ldz(dsoa.add(8 * (l * (n[side] + 1) + j))))))
                }
                if used[j] & 2 != 0 {
                    *o += get8(dst, 8 * j)
                }
            }
        }
    }
    /// A scratch that holds kappa at the high coordinates of (pr, pc).
    pub(crate) fn kappa_at(&self, pr: &[E], pc: &[E]) -> Scr {
        // SAFETY: the scratch is this evaluator's own.
        unsafe {
            let s = self.scratch();
            self.table(&s, 0, pr);
            self.table(&s, 1, pc);
            self.weights(&s, &|_| unreachable!());
            self.kappa(&s, pr, pc);
            s
        }
    }
    /// Adds to out, from kappa in from, the vector over the low row bits (side 0) or the column bits (side
    /// 1).
    pub(crate) fn spread(&self, from: &Scr, side: usize, pr: &[E], pc: &[E], es: &[E], out: &mut [E; 64]) {
        // from's parts are read at the sizes of this evaluator's own scratch.
        assert!(from.size == self.sizes(), "scratch made by another evaluator");
        // SAFETY: from has this evaluator's sizes (asserted above) and the new scratch is its own.
        unsafe {
            let s = self.scratch();
            let (kap, to, to8, tt) = (from.p[8], s.p[9], s.p[10] as *mut E8, s.p[11]);
            let (n0, n1) = (self.ob[0].len(), self.ob[1].len());
            core::ptr::write_bytes(to, 0, 32 * (n0 + n1) + 4);
            core::ptr::write_bytes(to8, 0, self.ob[2].len());
            let mut o = 0;
            for &(_, sel, l, end) in &self.classes {
                let c = Self::class_const(es, sel, l);
                while o < end as usize {
                    put8(tt, 8 * o, pick8(kap, self.tpl8(o)) * c);
                    o += 1
                }
            }
            sty(tt, self.stpl.len() as u32, _mm256_setzero_si256());
            let mut i = 0;
            for &[slot, end] in &self.segs {
                let x = ldy(tt, slot);
                for &k in self.items.get_unchecked(i..end as usize) {
                    sty(to, k, _mm256_xor_si256(ldy(to, k), x))
                }
                i = end as usize;
            }
            let mut i = 0;
            for &[slot, end] in &self.ksegs {
                let x = E8(crate::outer::arr::from_fn(|l| K8::splat(*tt.add(4 * slot as usize + l))));
                for &(b, c) in self.chunks.get_unchecked(i..end as usize) {
                    let (q, v) = (to8.add(b as usize), x.mul_k_wide(c));
                    *q = E8(crate::outer::arr::from_fn(|l| v.0[l].reduce_add((*q).0[l])))
                }
                i = end as usize;
            }
            let mut i = 0;
            for (at, end) in &self.ko {
                let x = pick8(tt, at);
                for (q, k) in self.ks.get_unchecked(i..*end as usize) {
                    add8(to, q, x.mul_k_wide(*k).reduce())
                }
                i = *end as usize
            }
            let mut i = 0;
            for (at, end) in &self.eo {
                let x = pick8(tt, at);
                for (q, e) in self.es.get_unchecked(i..*end as usize) {
                    add8(to, q, x * *e)
                }
                i = *end as usize
            }
            let ec = self.lows(&s, pr, pc);
            let block = |k: usize, i: usize| match k {
                0 => get8(to, 8 * i),
                1 => get8(to, 8 * (n0 + i)),
                _ => *to8.add(i),
            };
            if side == 1 {
                let mut acc = [[E8W::zero(); 8]; 2];
                for k in 0..3 {
                    for (i, b) in self.ob[k].iter().enumerate() {
                        acc[k & 1][b[2] as usize & 7] += block(k, i).mul_wide(self.row(&s, b))
                    }
                }
                for j in 0..8 {
                    for (c, x) in acc[0][j].reduce().to_array().into_iter().enumerate() {
                        out[8 * j + c] += x
                    }
                    for (c, mut x) in acc[1][j].reduce().to_array().into_iter().enumerate() {
                        for l in 0..ED {
                            if 8 * j + c + l < 64 {
                                out[8 * j + c + l] += x
                            }
                            x = x.mul_y()
                        }
                    }
                }
            } else {
                for k in 0..3 {
                    let (ob, mut i) = (&self.ob[k], 0);
                    while i < ob.len() {
                        let (r, mut w) = (ob[i][1], E8W::zero());
                        while i < ob.len() && ob[i][1] == r {
                            w += block(k, i).mul_wide(ec[k & 1][ob[i][2] as usize & 7]);
                            i += 1
                        }
                        out[r as usize] += w.reduce().hsum();
                    }
                }
            }
        }
    }
    /// From kappa in s, the value for each matrix at the low coordinates of (pr, pc). s is taken whole, since
    /// segments writes into its parts.
    pub(crate) fn by_selector(&self, s: &mut Scr, pr: &[E], pc: &[E]) -> [E; 4] {
        // s's parts are read and written at the sizes of this evaluator's own scratch.
        assert!(s.size == self.sizes(), "scratch made by another evaluator");
        // SAFETY: s has this evaluator's sizes (asserted above) and holds kappa.
        unsafe {
            self.segments(s, pr, pc);
            let mut v = [E::ZERO; 4];
            self.products(s, |_, sel, x| v[sel as usize] += x);
            v
        }
    }
}
