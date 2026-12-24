//! The steps of an evaluation over the field of two words.
use super::lanes::*;
use super::*;
use crate::fast::two::Parts;
use crate::fast::two::Plan2;
use crate::outer::embed::Lam;
use crate::outer::embed::eq_table;
use crate::subfield::S2;

enabled_inline! {
    /// eq(r, i) for i below 8 n, block by block, before its last stop doublings.
    fn eq_upto(r: &[S2], n: usize, t: &mut [S2], stop: usize) {
        let lo = r.len().min(3);
        let k = n.next_power_of_two().trailing_zeros() as usize;
        let above = r[lo + k..].iter().fold(S2::ONE, |s, &x| s * (S2::ONE + x));
        t[..8].fill(S2::ZERO);
        t.iter_mut().zip(eq_table(&r[..lo])).for_each(|(x, e)| *x = e * above);
        for b in (stop..k).rev() {
            let x = splat(r[lo + b]);
            for j in (0..n.div_ceil(1 << b).div_ceil(2)).rev() {
                let v = [at(t, 8 * j), at(t, 8 * j + 4)];
                let out = &mut t[16 * j..16 * j + 16];
                for h in 0..2 {
                    let m = mul(v[h], x);
                    put(out, 8 + 4 * h, m);
                    put(out, 4 * h, xr(v[h], m))
                }
            }
        }
    }
    /// The blocks of one table that the plan reads.
    fn table(r: &[S2], n: usize, out: &mut [S2], used: &[u8], tmp: &mut [S2]) {
        eq_upto(r, n, tmp, 1);
        if n == 1 {
            return out[..8].copy_from_slice(&tmp[..8]);
        }
        let x = splat(r[3]);
        let pairs = out[..8 * n].chunks_mut(16).zip(used[..n].chunks(2));
        for ((out, used), from) in pairs.zip(tmp.as_chunks::<8>().0) {
            if used.iter().all(|&u| u == 0) {
                continue;
            }
            for h in 0..2 {
                let v = at(from, 4 * h);
                let m = mul(v, x);
                put(out, 4 * h, xr(v, m));
                if out.len() == 16 {
                    put(out, 8 + 4 * h, m)
                }
            }
        }
    }
    /// The sums of ranges of a table, and a zero, in its last slots.
    fn ranges(sums: &[[u32; 3]], t: &mut [S2]) {
        let (table, top) = t.split_at_mut(t.len() - 1 - sums.len());
        for (out, &[i0, stride, len]) in top.iter_mut().zip(sums) {
            *out = (0..len).fold(S2::ZERO, |x, i| x + table[(i0 + stride * i) as usize])
        }
        top[sums.len()] = S2::ZERO
    }
    /// The sum of one diagonal in four lanes, before its reduction.
    fn diagonal([i, j, len]: [u32; 3], a: &[S2], b: &[S2]) -> [Z; 2] {
        let (a, a_rest) = a[i as usize..][..len as usize].as_chunks::<4>();
        let (b, b_rest) = b[j as usize..][..len as usize].as_chunks::<4>();
        let mut w = Sum::zero();
        for (&x, &y) in a.iter().zip(b) {
            w.add(join(x), join(y))
        }
        w.add(head(a_rest), head(b_rest));
        w.limbs()
    }
    /// The sums of eight diagonals.
    fn diagonals(d: &[[u32; 3]; 8], a: &[S2], b: &[S2]) -> [Z; 2] {
        let mut out = [zz(); 2];
        for (o, ks) in out.iter_mut().zip([[0, 4, 1, 5], [2, 6, 3, 7]]) {
            let w = [diagonal(d[ks[0]], a, b), diagonal(d[ks[1]], a, b), diagonal(d[ks[2]], a, b), diagonal(d[ks[3]], a, b)];
            *o = red(across([w[0][0], w[1][0], w[2][0], w[3][0]]), across([w[0][1], w[1][1], w[2][1], w[3][1]]))
        }
        out
    }
    /// eq over the coordinates above the low three, with zeros past the cube.
    fn coarse(r: &[S2], out: &mut [S2], tmp: &mut [S2]) {
        let have = (out.len() / 8).min(1 << (r.len() - 3).saturating_sub(3));
        eq_upto(&r[3..], have, tmp, 0);
        out[..8 * have].copy_from_slice(&tmp[..8 * have]);
        out[8 * have..].fill(S2::ZERO)
    }
}

enabled_inline! {
    /// kappa of each template.
    fn kappa(plan: &Plan2, s: &mut Parts, pr: &[S2], pc: &[S2]) {
        let pl = &plan.pl;
        let (fine, long) = s.tv.split_at_mut(pl.diag.len());
        for (d, out) in pl.diag.as_chunks().0.iter().zip(fine.as_chunks_mut::<8>().0) {
            let v = diagonals(d, s.ta, s.tb);
            put(out, 0, v[0]);
            put(out, 4, v[1])
        }
        if !pl.cdiag.is_empty() {
            coarse(&pc[CB..], s.cob, s.tmp);
            let mut lb = [S2::ZERO; 24];
            lb[8..16].copy_from_slice(&eq_table(&pc[CB..CB + 3]));
            let mut first = 0;
            for (i, &rb) in pl.rbs.iter().enumerate() {
                let (f, n) = (first, pl.na[i].div_ceil(8));
                first += n;
                if pr.len() < rb + 3 {
                    continue;
                }
                coarse(&pr[rb..], &mut s.coa[8 * f..8 * first], s.tmp);
                let la = eq_table(&pr[rb..rb + 3]);
                // Slot d sums la[u] lb[u + d] without a carry, and slot 8 + d with one.
                for (to, from) in [(0, 8), (4, 12), (8, 0), (12, 4)] {
                    let mut w = Sum::zero();
                    for u in 0..8 {
                        w.add(splat(la[u]), at(&lb, from + u))
                    }
                    put(s.fac, 16 * i + to, w.close())
                }
            }
            for ((d, f), out) in pl.cdiag.as_chunks().0.iter().zip(&pl.cfac).zip(long.as_chunks_mut::<8>().0) {
                let v = diagonals(d, s.coa, s.cob);
                for h in 0..2 {
                    put(out, 4 * h, mul(v[h], pick(s.fac, f, 4 * h, 1)))
                }
            }
        }
        s.tl.fill(S2::ZERO);
        for &[g, v] in &pl.vadd {
            s.tl[g as usize] += s.tv[v as usize]
        }
        s.kap.fill(S2::ZERO);
        for (o, known) in pl.octs.iter().zip(s.tl.as_chunks::<8>().0) {
            let mut w = [Sum::zero(); 2];
            for q in &pl.pts[o.at as usize..(o.at + o.steps) as usize] {
                for h in 0..2 {
                    w[h].add(pick(s.ta, &q[0], 4 * h, 1), pick(s.tb, &q[1], 4 * h, 1))
                }
            }
            for h in 0..2 {
                let mut v = xr(at(known, 4 * h), w[h].close());
                if !o.unit {
                    v = mul(v, pick(s.tw, &o.wt, 4 * h, 1))
                }
                add_at(s.kap, &o.tpl, 4 * h, 1, v)
            }
        }
        s.kap[pl.ntpl] = S2::ZERO
    }
    /// T of each segment, under lam where the segment holds more than one limb.
    fn segments(plan: &Plan2, s: &mut Parts, pr: &[S2], pc: &[S2], lam: &Lam) {
        let pl = &plan.pl;
        let mut col = eq_table(&pc[..CB]);
        col.resize(68, S2::ZERO);
        let rows: Vec<Vec<S2>> = pl.rbs.iter().map(|&rb| eq_table(&pr[..rb])).collect();
        let (mut plain, mut whole, mut parted) = ([zz(); 16], [zz(); 16], [zz(); 16]);
        for j in 0..16 {
            plain[j] = at(&col, 4 * j);
            let mut w = Sum::zero();
            for l in 0..4 {
                w.add(splat(lam.0[l]), at(&col, 4 * j + l))
            }
            whole[j] = w.close();
            let c = 8 * (j / 2) + j % 2;
            parted[j] = join([col[c], col[c + 2], col[c + 4], col[c + 6]])
        }
        let (to0, to1) = s.to.split_at_mut(8 * pl.ob[0].len());
        for (blocks, c, out) in [(&pl.ob[0], &plain, to0), (&pl.ob[1], &whole, to1), (&pl.ob[2], &parted, &mut *s.to8)] {
            for (b, out) in blocks.iter().zip(out.as_chunks_mut::<8>().0) {
                let (r, j) = (splat(rows[b[0] as usize][b[1] as usize]), 2 * (b[2] as usize & 7));
                put(out, 0, mul(r, c[j]));
                put(out, 4, mul(r, c[j + 1]))
            }
        }
        s.tt.fill(S2::ZERO);
        let mut i = 0;
        for &[slot, end] in &pl.segs {
            s.tt[slot as usize] = pl.items[i..end as usize].iter().fold(S2::ZERO, |x, &k| x + s.to[k as usize]);
            i = end as usize
        }
        let (mut i, blocks) = (0, s.to8.as_chunks::<8>().0);
        for four in pl.ksegs.as_chunks::<4>().0 {
            let (mut lo, mut hi) = ([zz(); 4], [zz(); 4]);
            for k in 0..4 {
                for &(b, c) in &pl.chunks[i..four[k][1] as usize] {
                    let (even, odd, c) = (at(&blocks[b as usize], 0), at(&blocks[b as usize], 4), of_words(c));
                    lo[k] = x3(lo[k], cl::<0x00>(even, c), cl::<0x10>(odd, c));
                    hi[k] = x3(hi[k], cl::<0x01>(even, c), cl::<0x11>(odd, c))
                }
                i = four[k][1] as usize
            }
            for (seg, v) in four.iter().zip(split(red(across(lo), across(hi)))) {
                s.tt[seg[0] as usize] += v
            }
        }
        let mut i = 0;
        for (slots, end) in &pl.ko {
            let mut w = [zz(); 4];
            for (q, c) in &pl.ks[i..*end as usize] {
                let (even, odd, c) = (pick(s.to, q, 0, 2), pick(s.to, q, 1, 2), of_words(*c));
                w[0] = xr(w[0], cl::<0x00>(even, c));
                w[1] = xr(w[1], cl::<0x01>(even, c));
                w[2] = xr(w[2], cl::<0x10>(odd, c));
                w[3] = xr(w[3], cl::<0x11>(odd, c))
            }
            add_at(s.tt, slots, 0, 2, red(w[0], w[1]));
            add_at(s.tt, slots, 1, 2, red(w[2], w[3]));
            i = *end as usize
        }
        let (mut i, rho) = (0, splat(lam.0[1]));
        for (slots, end) in &pl.eo {
            for h in 0..2 {
                let (mut p0, mut p1) = (Sum::zero(), Sum::zero());
                for ((q, _), e) in pl.es[i..*end as usize].iter().zip(&plan.es[i..]) {
                    let o = pick(s.to, q, 4 * h, 1);
                    p0.add(o, at(&e[0], 4 * h));
                    p1.add(o, at(&e[1], 4 * h))
                }
                p0.add(rho, p1.close());
                add_at(s.tt, slots, 4 * h, 1, p0.close())
            }
            i = *end as usize
        }
    }
    /// lam of the value of the plan's terms at p.
    pub(in crate::fast) fn run(plan: &Plan2, mut s: Parts, p: &[S2], lam: &Lam) -> S2 {
        let pl = &plan.pl;
        let (pc, rest) = p.split_at(pl.mu);
        let (pr, rest) = rest.split_at(pl.m);
        let (ps, pt) = rest.split_at(2);
        let et = eq_table(pt);
        let of = |tys: &[u32]| tys.iter().fold(S2::ZERO, |a, &y| a + et[y as usize]);
        let scale = pl.common.as_ref().map_or(S2::ONE, |t| of(t));
        if scale == S2::ZERO || pl.octs.is_empty() {
            return S2::ZERO;
        }
        for (i, &rb) in pl.rbs.iter().enumerate() {
            table(&pr[rb..], pl.na[i], &mut s.ta[pl.a0[i]..], &pl.use_a[pl.a0[i] / 8..], s.tmp)
        }
        table(&pc[CB..], pl.nb, s.tb, &pl.use_b, s.tmp);
        ranges(&pl.sa, s.ta);
        ranges(&pl.sb, s.tb);
        for (w, (tys, c)) in s.tw.iter_mut().zip(&pl.wts) {
            let c = S2([c.0[0], c.0[1]]);
            *w = if tys.is_empty() { c } else { of(tys) * c }
        }
        kappa(plan, &mut s, pr, pc);
        segments(plan, &mut s, pr, pc, lam);
        let es = eq_table(ps);
        let (mut total, mut part, mut cur, mut o) = (S2::ZERO, S2::ZERO, 0u32, 0usize);
        let close = |part: S2, cur: u32| if cur == 0 { part } else { part * of(&pl.sets[cur as usize]) };
        let (templates, values) = (pl.stpl.as_chunks::<8>().0, s.tt.as_chunks::<8>().0);
        for &(set, sel, l, end) in &pl.classes {
            let mut w = Sum::zero();
            for (t, v) in templates[o..end as usize].iter().zip(&values[o..]) {
                w.add(at(v, 0), pick(s.kap, t, 0, 1));
                w.add(at(v, 4), pick(s.kap, t, 4, 1))
            }
            o = end as usize;
            if set != cur {
                total += close(part, cur);
                (part, cur) = (S2::ZERO, set)
            }
            part += hsum(w.close()) * lam.0[l as usize] * es[sel as usize]
        }

        (total + close(part, cur)) * scale
    }
}
