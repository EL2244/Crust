//! The planner, which runs once for each term list.
#![expect(clippy::type_complexity, reason = "the planner's intermediate maps are used once each")]
use super::*;
use alloc::collections::BTreeMap;
use alloc::vec;

impl<const D: usize> Plan<D> {
    /// The plan of the terms whose table keep accepts, or none if the list is malformed or too large.
    pub(crate) fn new(t: &Terms<D>, keep: impl Fn(u32) -> bool) -> Option<Self> {
        Self::with(t, keep, COARSE)
    }
    /// new, with the length from which diagonals go to the coarse tables. It returns bounded plans alone.
    #[doc(hidden)]
    pub(crate) fn with(t: &Terms<D>, keep: impl Fn(u32) -> bool, coarse: u32) -> Option<Self> {
        Self::with_wires(t, keep, coarse, false)
    }
    /// with. If k_wires is set, D entries count as one element only where the first value lies in K.
    pub(super) fn with_wires(
        t: &Terms<D>,
        keep: impl Fn(u32) -> bool,
        coarse: u32,
        k_wires: bool,
    ) -> Option<Self> {
        const { assert!(D == 4, "the kernels multiply in the field of four limbs") };
        t.check_form().ok()?;
        let (mu, m, lty) = (t.mu_max as usize, t.m_max as usize, t.lty as usize);
        if mu < CB || m < 6 || t.mu_max > CB as u32 + MAX_HIGH || t.m_max > 5 + MAX_HIGH || coarse < 16 {
            return None;
        }
        type Run = [u32; 5];
        let mut ord: Vec<(u32, [u64; D], Run, u32)> = t
            .terms
            .iter()
            .filter(|x| keep(x.ty))
            .map(|x| {
                (
                    x.tpl,
                    x.coef.0,
                    [x.run.r0 as u32, x.run.sr as u32, x.run.c0 as u32, x.run.sc as u32, x.run.len as u32],
                    x.ty,
                )
            })
            .collect();
        ord.sort_unstable();
        let rb_of = |tpl: u32| t.templates[tpl as usize].rb as usize;
        let rbs: Vec<usize> = [5, 6].into_iter().filter(|&r| ord.iter().any(|x| rb_of(x.0) == r)).collect();
        let ri = |tpl: u32| (rbs.len() == 2 && rb_of(tpl) == 6) as usize;
        let (mut na, mut nb) = (vec![1usize; rbs.len()], 1usize);
        // A run that several tables share is one run with a set of tables.
        let mut multi: BTreeMap<Vec<u32>, u32> = BTreeMap::new();
        let mut by: Vec<(u32, [u64; D], Run, u32)> = Vec::with_capacity(ord.len());
        for g in ord.chunk_by(|x, y| (x.0, x.1, x.2) == (y.0, y.1, y.2)) {
            let (w, r) = (ri(g[0].0), g[0].2);
            let (lr, lc) = (r[0] + r[1] * (r[4] - 1), r[2] + r[3] * (r[4] - 1));
            (na[w], nb) = (na[w].max(lr as usize / 8 + 1), nb.max(lc as usize / 8 + 1));
            let set = if g.len() == 1 {
                1 + g[0].3
            } else {
                let tys: Vec<u32> = g.iter().map(|x| x.3).collect();
                let next = 1 + (1 << lty) + multi.len() as u32;
                *multi.entry(tys).or_insert(next)
            };
            by.push((g[0].0, g[0].1, r, set));
        }
        drop(ord);
        let mut named: Vec<Vec<u32>> = vec![Vec::new(); multi.len()];
        for (k, s) in multi {
            named[(s - 1 - (1 << lty)) as usize] = k
        }
        let types = |s: u32| {
            if s == 0 {
                Vec::new()
            } else if s <= 1 << lty {
                vec![s - 1]
            } else {
                named[(s - 1 - (1 << lty)) as usize].clone()
            }
        };
        let common = by.first().filter(|f| by.iter().all(|x| x.3 == f.3)).map(|f| types(f.3));
        let a0: Vec<usize> = na
            .iter()
            .scan(0, |s, &n| {
                let o = *s;
                *s += 8 * n;
                Some(o)
            })
            .collect();
        let (atop, btop) = (8 * na.iter().sum::<usize>() as u32, 8 * nb as u32);
        let (mut sa, mut sb): (Vec<[u32; 3]>, Vec<[u32; 3]>) = Default::default();
        for &(tpl, _, r, _) in &by {
            if r[4] > 1 && r[3] == 0 {
                sa.push([a0[ri(tpl)] as u32 + r[0], r[1], r[4]])
            } else if r[4] > 1 && r[1] == 0 {
                sb.push([r[2], r[3], r[4]])
            }
        }
        let key = |x: &[u32; 3]| (x[2], x[0], x[1]);
        for s in [&mut sa, &mut sb] {
            s.sort_unstable_by_key(key);
            s.dedup()
        }
        let find = |s: &[[u32; 3]], x: [u32; 3]| s.partition_point(|y| key(y) < key(&x)) as u32;
        let (za, zb) = (atop + sa.len() as u32, btop + sb.len() as u32);
        // A very long diagonal keeps its head and tail. The whole blocks between them go to the coarse
        // tables.
        let ca0: Vec<u32> = na
            .iter()
            .scan(0, |s, &n| {
                let o = *s;
                *s += 8 * n.div_ceil(8) as u32;
                Some(o)
            })
            .collect();
        let (mut tid, mut set_ids): (Vec<(u32, u32)>, Vec<u32>) = (Vec::new(), vec![0]);
        let mut set_at: BTreeMap<u32, u32> = BTreeMap::new();
        let mut wid: BTreeMap<(u32, [u64; D]), u32> = BTreeMap::new();
        let mut wts: Vec<(Vec<u32>, E<D>)> = Vec::new();
        let (mut pp, mut vals): (Vec<[u32; 2]>, Vec<[u32; 4]>) = Default::default();
        let mut groups: Vec<(u32, u32, [usize; 4])> = Vec::new();
        let mut tmp: Vec<(u32, Run)> = Vec::new();
        // A template whose groups equal those of an earlier one shares its kappa.
        let (mut alias, mut sig): (Vec<u32>, Vec<u32>) = Default::default();
        let mut seen: BTreeMap<Vec<u32>, u32> = BTreeMap::new();
        for b in by.chunk_by(|x, y| x.0 == y.0) {
            let (j, w) = (tid.len() as u32, ri(b[0].0));
            let (g0, p0, v0) = (groups.len(), pp.len(), vals.len());
            let one = common.is_none() && b.iter().all(|x| x.3 == b[0].3);
            tid.push((
                b[0].0,
                if one {
                    *set_at.entry(b[0].3).or_insert_with(|| {
                        set_ids.push(b[0].3);
                        set_ids.len() as u32 - 1
                    })
                } else {
                    0
                },
            ));
            tmp.clear();
            for x in b {
                let k = (if common.is_some() || one { 0 } else { x.3 }, x.1);
                let id = *wid.entry(k).or_insert_with(|| {
                    wts.push((types(k.0), E(k.1)));
                    wts.len() as u32 - 1
                });
                tmp.push((id, x.2));
            }
            tmp.sort_unstable();
            for g in tmp.chunk_by(|x, y| x.0 == y.0) {
                let (p0, v0) = (pp.len(), vals.len());
                for &(_, r) in g {
                    let (a, sr, c, sc, len) = (a0[w] as u32 + r[0], r[1], r[2], r[3], r[4]);
                    if len > 1 && sc == 0 {
                        pp.push([atop + find(&sa, [a, sr, len]), c])
                    } else if len > 1 && sr == 0 {
                        pp.push([a, btop + find(&sb, [c, sc, len])])
                    } else if len < LONG || (sr, sc) != (1, 1) {
                        if pp.len() + len as usize > MAX_POINTS {
                            return None;
                        }
                        pp.extend((0..len).map(|i| [a + sr * i, c + sc * i]))
                    } else if len < coarse {
                        vals.push([a, c, len, u32::MAX])
                    } else {
                        let (head, delta) = (a.wrapping_neg() & 7, c.wrapping_sub(a) & 7);
                        let blocks = (len - head) / 8;
                        let (ba, bc) = (ca0[w] + (a + head - a0[w] as u32) / 8, (c + head) / 8);
                        vals.push([ba, bc, blocks, 16 * w as u32 + delta]);
                        if delta > 0 {
                            vals.push([ba, bc + 1, blocks, 16 * w as u32 + 8 + delta])
                        }
                        for (o, n) in [(0, head), (head + 8 * blocks, len - head - 8 * blocks)] {
                            if n >= LONG {
                                vals.push([a + o, c + o, n, u32::MAX])
                            } else {
                                pp.extend((0..n).map(|i| [a + o + i, c + o + i]))
                            }
                        }
                    }
                }
                groups.push((j, g[0].0, [p0, pp.len(), v0, vals.len()]));
            }
            sig.clear();
            sig.extend([tid[j as usize].1, w as u32]);
            for x in &groups[g0..] {
                sig.extend([u32::MAX, x.1, (x.2[1] - x.2[0]) as u32, (x.2[3] - x.2[2]) as u32]);
                for p in &pp[x.2[0]..x.2[1]] {
                    sig.extend(p)
                }
                for v in &vals[x.2[2]..x.2[3]] {
                    sig.extend(v)
                }
            }
            match seen.get(&sig) {
                Some(&c) => {
                    alias.push(c);
                    groups.truncate(g0);
                    pp.truncate(p0);
                    vals.truncate(v0)
                }
                None => {
                    seen.insert(sig.clone(), j);
                    alias.push(j)
                }
            }
        }
        drop(seen);
        let (ntpl, sets): (usize, Vec<Vec<u32>>) = (tid.len(), set_ids.iter().map(|&s| types(s)).collect());
        let mut all = vals.clone();
        let vkey = |d: &[u32; 4]| (d[3] != u32::MAX, d[2].div_ceil(8), *d);
        all.sort_unstable_by_key(vkey);
        all.dedup();
        let fine = all.partition_point(|d| d[3] == u32::MAX);
        let vid = |d: &[u32; 4]| {
            let k = all.partition_point(|y| vkey(y) < vkey(d));
            lane_of(if k < fine { k } else { k - fine + fine.next_multiple_of(8) }) as u32
        };
        let pad = |s: &[[u32; 4]]| -> Vec<[u32; 3]> {
            let mut v: Vec<[u32; 3]> = s.iter().map(|d| [d[0], d[1], d[2]]).collect();
            v.resize(s.len().next_multiple_of(8), [0; 3]);
            v
        };
        let (diag, cdiag) = (pad(&all[..fine]), pad(&all[fine..]));
        let cfac: Vec<[u32; 8]> = all[fine..]
            .chunks(8)
            .map(|g| {
                let mut f = [0; 8];
                for (k, d) in g.iter().enumerate() {
                    f[lane_of(k)] = d[3]
                }
                f
            })
            .collect();
        // A group's points go in pieces of at most STEPS, and the first piece takes the diagonals.
        let unit = |w: u32| wts[w as usize].0.is_empty() && wts[w as usize].1 == E::ONE;
        type Lane<'a> = (bool, bool, usize, u32, u32, &'a [[u32; 2]], &'a [[u32; 4]]);
        let mut lanes: Vec<Lane> = Vec::new();
        for &(tpl, w, r) in &groups {
            let (p, mut d) = (&pp[r[0]..r[1]], &vals[r[2]..r[3]]);
            if p.is_empty() {
                lanes.push((unit(w), true, 0, tpl, w, &[], d))
            }
            for piece in p.chunks(STEPS) {
                lanes.push((unit(w), !d.is_empty(), piece.len(), tpl, w, piece, d));
                d = &[]
            }
        }
        lanes.sort_by_cached_key(|l| (l.0, l.1, l.2, l.5.first().map_or(0, |p| p[0]), l.3, l.4));
        let (mut octs, mut pts, mut vadd): (Vec<Oct>, Vec<[[u32; 8]; 2]>, Vec<[u32; 2]>) = Default::default();
        for o in lanes.chunks(8) {
            let steps = o.iter().map(|l| l.2).max().unwrap_or(0);
            let at = pts.len() as u32;
            for s in 0..steps {
                pts.push([0, 1].map(|side| {
                    core::array::from_fn(|k| {
                        o.get(k).and_then(|l| l.5.get(s)).map_or([za, zb][side], |p| p[side])
                    })
                }))
            }
            for (k, l) in o.iter().enumerate() {
                vadd.extend(l.6.iter().map(|d| [(8 * octs.len() + k) as u32, vid(d)]))
            }
            octs.push(Oct {
                steps: steps as u32,
                at,
                hasv: o.iter().any(|l| l.1),
                unit: o.iter().all(|l| l.0),
                wt: core::array::from_fn(|k| o.get(k).map_or(0, |l| l.4)),
                tpl: core::array::from_fn(|k| o.get(k).map_or(ntpl as u32, |l| l.3)),
            });
        }
        let (mut use_a, mut use_b) = (vec![0u8; atop as usize / 8 + 1], vec![0u8; nb + 1]);
        for d in diag.iter().filter(|d| d[2] > 0) {
            for (u, x) in [(&mut use_a, d[0]), (&mut use_b, d[1])] {
                for j in x / 8..=(x + d[2] - 1) / 8 {
                    *u.get_mut(j as usize)? |= 1
                }
            }
        }
        for (u, s, side, top) in [(&mut use_a, &sa, 0, atop), (&mut use_b, &sb, 1, btop)] {
            for x in s
                .iter()
                .flat_map(|s| (0..s[2]).map(move |i| s[0] + s[1] * i))
                .chain(pts.iter().flat_map(|q: &[[u32; 8]; 2]| q[side]))
                .filter(|&x| x < top)
            {
                u[x as usize / 8] |= 2
            }
        }
        // Coefficients in K go by block. A block with fewer than three of them becomes single items.
        type Item<const D: usize> = (u8, u16, u8, E<D>);
        type Chunk = (u16, [u64; 8]);
        let (mut its, mut chs): (Vec<Item<D>>, Vec<Chunk>) = (Vec::new(), Vec::new());
        let mut sg: Vec<((u32, u8, u8, u32), [usize; 4])> = Vec::new();
        let mut loc: Vec<(Vec<Item<D>>, Vec<Chunk>)> = (0..4 * D).map(|_| (Vec::new(), Vec::new())).collect();
        let mut used = vec![[u32::MAX; 3]; 512 * rbs.len()];
        for (j, &(tpl, set)) in tid.iter().enumerate() {
            let (w, e) = (ri(tpl), &t.templates[tpl as usize].entries);
            let mut i = 0;
            while i < e.len() {
                let (sel, r, c, x) = e[i];
                let wire = i + D <= e.len()
                    && (!k_wires || is_k(x))
                    && (1..D).all(|l| {
                        let y = e[i + l];
                        (y.0, y.1, y.2 as usize) == (sel, r, c as usize + l) && y.3 == e[i + l - 1].3.mul_y()
                    });
                let (l, b) = (
                    (0..D).find(|&l| x.0[l] != 0).unwrap_or(0),
                    (512 * w + 8 * r as usize + (c as usize >> 3)) as u16,
                );
                let single = (l + 1..D).all(|k| x.0[k] == 0);
                let s = &mut loc[D * sel as usize + if single { l } else { 0 }];
                if !single {
                    s.0.push((wire as u8, b, c & 7, x))
                } else if wire || x.0[l] == 1 {
                    s.0.push((wire as u8, b, c & 7, E::from_k(x.0[l])))
                } else {
                    if s.1.last().map(|h| h.0) != Some(b) {
                        s.1.push((b, [0; 8]))
                    }
                    s.1.last_mut()?.1[c as usize & 7] = x.0[l]
                }
                i += if wire { D } else { 1 };
            }
            for (k, (it, ch)) in loc.iter_mut().enumerate() {
                if it.is_empty() && ch.is_empty() {
                    continue;
                }
                let (i0, c0) = (its.len(), chs.len());
                its.append(it);
                for (b, v) in ch.drain(..) {
                    if v.iter().filter(|&&k| k != 0).count() >= 3 {
                        used[b as usize][2] = 0;
                        chs.push((b, v))
                    } else {
                        its.extend((0..8).filter(|&c| v[c] != 0).map(|c| (0, b, c as u8, E::from_k(v[c]))))
                    }
                }
                for x in &its[i0..] {
                    used[x.1 as usize][x.0 as usize] = 0
                }
                sg.push(((set, (k / D) as u8, (k % D) as u8, alias[j]), [i0, its.len(), c0, chs.len()]));
            }
        }
        sg.sort_by_key(|s| s.0);
        let mut ob: [Vec<[u8; 3]>; 3] = Default::default();
        for (b, u) in used.iter_mut().enumerate() {
            for k in 0..3 {
                if u[k] == 0 {
                    u[k] = ob[k].len() as u32;
                    ob[k].push([(b >> 9) as u8, (b >> 3 & 63) as u8, (b & 7) as u8])
                }
            }
        }
        let (mut classes, mut stpl): (Vec<(u32, u8, u8, u32)>, Vec<u32>) = Default::default();
        let (mut plain, mut withk): (Vec<(usize, u32, usize, usize)>, Vec<(usize, u32, usize, usize)>) =
            Default::default();
        let mut scaled: [Vec<(u32, Vec<(u32, E<D>)>)>; 2] = [Vec::new(), Vec::new()];
        let at = |x: &Item<D>| {
            8 * (used[x.1 as usize][x.0 as usize] + x.0 as u32 * ob[0].len() as u32) + x.2 as u32
        };
        let mut n = 0;
        for same in sg.chunk_by(|a, b| a.0 == b.0) {
            let (set, sel, l, j) = same[0].0;
            if classes.last().map(|c| (c.0, c.1, c.2)) != Some((set, sel, l)) {
                while stpl.len() % 8 != 0 {
                    stpl.push(ntpl as u32)
                }
                classes.push((set, sel, l, 0))
            }
            let slot = stpl.len() as u32;
            stpl.push(j);
            classes.last_mut()?.3 = stpl.len().div_ceil(8) as u32;
            let (mut ones, mut sc): (usize, [Vec<(u32, E<D>)>; 2]) = (0, [Vec::new(), Vec::new()]);
            for x in same.iter().flat_map(|s| &its[s.1[0]..s.1[1]]) {
                if x.3 == E::ONE { ones += 1 } else { sc[!is_k(x.3) as usize].push((at(x), x.3)) }
            }
            if ones > 0 {
                plain.push((ones, slot, n, same.len()))
            }
            for (s, v) in scaled.iter_mut().zip(sc) {
                s.extend(v.chunks(STEPS).map(|p| (slot, p.to_vec())))
            }
            let kn: usize = same.iter().map(|s| s.1[3] - s.1[2]).sum();
            if kn > 0 {
                withk.push((kn, slot, n, same.len()))
            }
            n += same.len();
        }
        let spare = stpl.len().next_multiple_of(8) as u32;
        let [(ko, ks), (eo, es)] = scaled.map(|mut s| {
            s.sort_by_key(|x| (x.1.len(), x.0));
            let (mut o, mut st): (Vec<([u32; 8], u32)>, Vec<([u32; 8], [[u64; 8]; D])>) =
                (Vec::new(), Vec::new());
            for g in s.chunks(8) {
                for i in 0..g[g.len() - 1].1.len() {
                    let x = |k: usize| g.get(k).and_then(|l| l.1.get(i)).copied().unwrap_or((0, E::ZERO));
                    st.push((
                        core::array::from_fn(|k| x(k).0),
                        core::array::from_fn(|l| core::array::from_fn(|k| x(k).1.0[l])),
                    ));
                }
                o.push((core::array::from_fn(|k| g.get(k).map_or(spare, |l| l.0)), st.len() as u32));
            }
            (o, st)
        });
        let ks: Vec<([u32; 8], [u64; 8])> = ks.into_iter().map(|(i, e)| (i, e[0])).collect();
        while stpl.len() % 8 != 0 {
            stpl.push(ntpl as u32)
        }
        plain.sort_unstable();
        withk.sort_unstable();
        let (mut segs, mut items, mut ksegs, mut chunks) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for (_, s, n, k) in plain {
            for x in &sg[n..n + k] {
                items.extend(its[x.1[0]..x.1[1]].iter().filter(|x| x.3 == E::ONE).map(at))
            }
            segs.push([s, items.len() as u32])
        }
        for (_, s, n, k) in withk {
            for x in &sg[n..n + k] {
                chunks.extend(chs[x.1[2]..x.1[3]].iter().map(|c| (used[c.0 as usize][2], c.1)))
            }
            ksegs.push([s, chunks.len() as u32])
        }
        while ksegs.len() % 8 != 0 {
            ksegs.push([stpl.len() as u32, chunks.len() as u32])
        }
        let p = Self {
            mu,
            m,
            lty,
            rbs,
            na,
            nb,
            a0,
            use_a,
            use_b,
            sa,
            sb,
            diag,
            cdiag,
            cfac,
            vadd,
            octs,
            pts,
            wts,
            common,
            sets,
            ntpl,
            ob,
            segs,
            items,
            ksegs,
            chunks,
            ko,
            ks,
            eo,
            es,
            classes,
            stpl,
        };
        p.bounded().then_some(p)
    }

    pub(super) fn nat(&self) -> usize {
        self.na.iter().sum()
    }
    pub(super) fn coarse_blocks(&self) -> (usize, usize) {
        (self.na.iter().map(|n| n.div_ceil(8)).sum(), (self.nb + 1).div_ceil(8))
    }
    /// The sixteen parts of the memory, in lines of eight words: 0 a table in the making, 1 and 2 the tables
    /// of rows and columns by limb, 3 and 4 the same by slot with their sums, 5 diagonals, 6 octets, 7 weights,
    /// 8 kappa, 9 and 10 the outer tables, 11 T, 12 the low tables, 13 and 14 the coarse tables, 15 factors.
    pub(super) fn sizes(&self) -> [usize; 16] {
        let (nat, nb, (nca, ncb)) = (self.nat(), self.nb, self.coarse_blocks());
        let slots = |n: usize| (4 * n).div_ceil(8) + 4;
        [
            D * (nat.max(nb).max(8) + 1),
            D * (nat + 1),
            D * (nb + 1),
            slots(8 * nat + self.sa.len() + 1),
            slots(8 * nb + self.sb.len() + 1),
            slots(self.diag.len() + self.cdiag.len()),
            slots(8 * self.octs.len()),
            slots(self.wts.len()),
            slots(self.ntpl + 1),
            slots(8 * (self.ob[0].len() + self.ob[1].len())),
            D * self.ob[2].len(),
            slots(self.stpl.len() + 1),
            D * 9 * (1 + self.rbs.len()),
            D * (nca + 1),
            D * (ncb + 1),
            slots(16 * self.rbs.len()),
        ]
    }
    /// Whether each index that the kernels apply to a pointer lies inside its part of the memory, and each
    /// table's count of blocks fits its coordinates. Each kernel names the lists by which it indexes.
    pub(super) fn bounded(&self) -> bool {
        let (nat, nb, (nca, ncb)) = (self.nat(), self.nb, self.coarse_blocks());
        let u = |x: u32| x as usize;
        let fits = |n: usize, vars: usize| n >= 1 && n.next_power_of_two() <= 1 << vars.saturating_sub(3);
        let last = |s: &[u32; 3]| u(s[0]) + u(s[1]) * u(s[2]).saturating_sub(1);
        let (no, ns, nv) =
            (8 * (self.ob[0].len() + self.ob[1].len()), self.stpl.len(), self.diag.len() + self.cdiag.len());
        let tys = |t: &[u32]| t.iter().all(|&y| u(y) >> self.lty == 0);
        self.mu >= CB
            && self.na.len() == self.rbs.len()
            && self.a0.len() == self.rbs.len()
            && self.rbs.len() <= 2
            && self
                .rbs
                .iter()
                .zip(&self.na)
                .all(|(&rb, &n)| (rb == 5 || rb == 6) && rb <= self.m && fits(n, self.m - rb))
            && fits(nb, self.mu - CB)
            && self.a0.iter().zip(&self.na).all(|(&a, &n)| a % 8 == 0 && a / 8 + n <= nat)
            && self.use_a.len() > nat
            && self.use_b.len() > nb
            && self.sa.iter().all(|s| last(s) < 8 * nat)
            && self.sb.iter().all(|s| last(s) < 8 * nb)
            && self.diag.len().is_multiple_of(8)
            && self.diag.iter().all(|d| u(d[0]) + u(d[2]) <= 8 * nat && u(d[1]) + u(d[2]) <= 8 * nb)
            && self.cdiag.len() == 8 * self.cfac.len()
            && self.cdiag.iter().all(|d| u(d[0]) + u(d[2]) <= 8 * nca && u(d[1]) + u(d[2]) <= 8 * ncb)
            && (self.cdiag.is_empty() || self.mu >= CB + 3)
            && self.cfac.iter().flatten().all(|&f| u(f) < 16 * self.rbs.len())
            && self.vadd.iter().all(|v| u(v[0]) < 8 * self.octs.len() && u(v[1]) < nv)
            && self.pts.iter().all(|q| {
                q[0].iter().all(|&x| u(x) <= 8 * nat + self.sa.len())
                    && q[1].iter().all(|&x| u(x) <= 8 * nb + self.sb.len())
            })
            && self.octs.iter().all(|o| {
                o.wt.iter().all(|&w| u(w) < self.wts.len()) && o.tpl.iter().all(|&j| u(j) <= self.ntpl)
            })
            && self.ob.iter().flatten().all(|b| (b[0] as usize) < self.rbs.len() && b[1] < 64 && b[2] < 8)
            && self.segs.iter().chain(&self.ksegs).all(|s| u(s[0]) <= ns)
            && self.ksegs.len().is_multiple_of(8)
            && self.items.iter().all(|&k| u(k) < no)
            && self.chunks.iter().all(|c| u(c.0) < self.ob[2].len())
            && self.ko.iter().chain(&self.eo).all(|o| o.0.iter().all(|&s| u(s) <= ns))
            && self
                .ks
                .iter()
                .map(|s| &s.0)
                .chain(self.es.iter().map(|s| &s.0))
                .flatten()
                .all(|&k| u(k) < no.max(1))
            && ns % 8 == 0
            && self.stpl.iter().all(|&j| u(j) <= self.ntpl)
            && self.classes.iter().all(|c| u(c.3) <= ns / 8 && c.1 < 4 && u(c.0) < self.sets.len())
            && self.wts.iter().all(|w| tys(&w.0))
            && self.sets.iter().all(|s| tys(s))
            && self.common.as_deref().is_none_or(tys)
    }
    /// The count of coordinates of a point.
    pub fn vars(&self) -> usize {
        self.mu + self.m + 2 + self.lty
    }
    /// The value at p on AVX-512, or none.
    pub fn eval(&self, p: &[E<D>], buf: &mut Scratch) -> Option<E<D>> {
        available().then(|| self.eval_planned(p, buf)).flatten()
    }
    /// The value at p on the widest path that the processor has, or none.
    pub(crate) fn eval_planned(&self, p: &[E<D>], buf: &mut Scratch) -> Option<E<D>> {
        let level = crate::cpu::level();
        if p.len() != self.vars() || !planned() {
            return None;
        }
        let size = self.sizes();
        let need = size.iter().sum();
        if buf.0.len() < need {
            buf.0.resize(need, Line([UNWRITTEN; 8]))
        }
        let mut at = buf.0.as_mut_ptr();
        let s = size.map(|n| {
            let q = at;
            // SAFETY: the parts follow one another inside buf, whose length is at least their sum.
            at = unsafe { at.add(n) };
            q as *mut u64
        });
        // SAFETY: level 3 has the instructions that module wide enables, level 2 those of narrow
        // (cpu::decide), and planned() promises those of quarter; the plan is bounded (Plan::with returns no
        // other), p has vars() coordinates, and s holds the parts that sizes() names.
        Some(unsafe {
            match level {
                3 => eval512(self, &s, p),
                2 => narrow::eval512(self, &s, p),
                _ => quarter::eval512(self, &s, p),
            }
        })
    }
}
