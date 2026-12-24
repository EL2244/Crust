#![allow(
    clippy::type_complexity,
    reason = "short-lived tuples of indices and values, each used in one place"
)]
use super::super::terms::Run;
use super::super::terms::Terms;
use super::*;
use crate::det::HashMap;

impl Eval {
    /// The evaluator of a list. It panics on a list outside the bounds that make its reads safe; it does not
    /// call check_form, since the fold reorders terms.
    pub fn new(t: &Terms) -> Eval {
        Self::with(t, COARSE)
    }
    /// The evaluator, with the length from which diagonals go to the coarse tables.
    pub(crate) fn with(t: &Terms, coarse: u32) -> Eval {
        // The values that the evaluator stores as u32, and the ranges that its unchecked reads take, stay in
        // range because of these asserts: MAX_TERMS terms, MAX_ENTRIES template entries, MAX_EXPANDED
        // expanded entries and at most 2^30 pairs (which alone bound the points, octets and added values,
        // since a template may be empty); coarse >= 16; the rules on dimensions; each run inside the stack;
        // and each entry inside its template. Under them items, chunks and steps are at most 2^22, points
        // below 2^28, and every stored end only grows.
        assert!(t.terms.len() <= super::super::terms::MAX_TERMS, "a list over the size bounds (terms)");
        assert!(
            t.tpls.iter().map(|x| x.ents.len()).sum::<usize>() <= super::super::terms::MAX_ENTRIES,
            "a list over the size bounds (template entries)"
        );
        let (mut pairs, mut expanded) = (0u64, 0u64);
        for x in &t.terms {
            pairs += x.run.len as u64;
            expanded += x.run.len as u64 * t.tpls[x.tpl as usize].ents.len() as u64;
        }
        assert!(pairs <= 1 << 30, "a list over the size bounds (run pairs)");
        assert!(
            expanded <= super::super::terms::MAX_EXPANDED,
            "a list over the size bounds (entries stood for)"
        );
        assert!(coarse >= 16, "coarse below 16: a long diagonal's head and tail must fit before its blocks");
        let mut seen = [false; 256];
        for x in &t.terms {
            seen[t.tpls[x.tpl as usize].rb as usize] = true
        }
        let rbs: Vec<usize> = (0..256).filter(|&r| seen[r]).collect();
        assert!(
            rbs.iter().all(|r| (3..=6).contains(r) && *r <= t.st.m)
                && CB <= t.st.mu
                && t.st.m.max(t.st.mu) <= 30
                && t.st.lty <= 16,
            "dimensions outside the rules"
        );
        let ri = |tpl: u32| rbs.iter().position(|&r| r == t.tpls[tpl as usize].rb as usize).unwrap();
        let (mut na, mut nb) = (vec![1usize; rbs.len()], 1usize);
        let mut ord: Vec<&super::super::terms::Term> = t.terms.iter().collect();
        ord.sort_unstable_by_key(|x| x.tpl);
        // (template, coefficient, run, set of tables); a pair that occurs twice cancels. Sets are 1 + table,
        // or from 1 + 2^lty on.
        let mut multi: HashMap<Vec<u32>, u32> = HashMap::default();
        let mut by: Vec<(u32, [u64; ED], Run, u32)> = Vec::with_capacity(ord.len());
        let mut tys: Vec<u32> = Vec::new();
        for b in ord.chunk_by_mut(|x, y| x.tpl == y.tpl) {
            b.sort_unstable_by_key(|x| (x.coef, x.run, x.ty));
            let w = ri(b[0].tpl);
            for g in b.chunk_by(|x, y| (x.coef, x.run) == (y.coef, y.run)) {
                let r = g[0].run;
                assert!(
                    r.len > 0 && (r.len == 1 || r.sr > 0 || r.sc > 0) && g[g.len() - 1].ty >> t.st.lty == 0,
                    "a run outside the rules"
                );
                let (lr, lc) = (
                    r.r0 as u64 + r.sr as u64 * (r.len - 1) as u64,
                    r.c0 as u64 + r.sc as u64 * (r.len - 1) as u64,
                );
                assert!(lr >> (t.st.m - rbs[w]) == 0 && lc >> (t.st.mu - CB) == 0, "a run leaves the stack");
                (na[w], nb) = (na[w].max(lr as usize / 8 + 1), nb.max(lc as usize / 8 + 1));
                tys.clear();
                tys.extend(g.chunk_by(|x, y| x.ty == y.ty).filter(|e| e.len() & 1 == 1).map(|e| e[0].ty));
                let set = match tys[..] {
                    [] => continue,
                    [y] => 1 + y,
                    _ => match multi.get(&tys) {
                        Some(&s) => s,
                        None => {
                            let s = 1 + (1 << t.st.lty) + n32(multi.len());
                            multi.insert(tys.clone(), s);
                            s
                        }
                    },
                };
                by.push((g[0].tpl, g[0].coef, r, set));
            }
        }
        let mut named: Vec<Vec<u32>> = vec![Vec::new(); multi.len()];
        for (k, s) in multi {
            named[(s - 1 - (1 << t.st.lty)) as usize] = k
        }
        let types = |s: u32| {
            if s == 0 {
                Vec::new()
            } else if s <= 1 << t.st.lty {
                vec![s - 1]
            } else {
                named[(s - 1 - (1 << t.st.lty)) as usize].clone()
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
        let (atop, btop) = (n32(8 * na.iter().sum::<usize>()), n32(8 * nb));
        let (mut sa, mut sb): (Vec<[u32; 3]>, Vec<[u32; 3]>) = Default::default();
        for &(tpl, _, r, _) in &by {
            if r.len > 1 && r.sc == 0 {
                sa.push([n32(a0[ri(tpl)]) + r.r0, r.sr, r.len])
            } else if r.len > 1 && r.sr == 0 {
                sb.push([r.c0, r.sc, r.len])
            }
        }
        let key = |x: &[u32; 3]| (x[2], x[0], x[1]);
        for s in [&mut sa, &mut sb] {
            s.sort_unstable_by_key(key);
            s.dedup()
        }
        let find = |s: &[[u32; 3]], x: [u32; 3]| n32(s.binary_search_by_key(&key(&x), key).unwrap());
        let (za, zb) = (n32(atop as usize + sa.len()), n32(btop as usize + sb.len()));
        let ca0: Vec<u32> = na
            .iter()
            .scan(0, |s, &n| {
                let o = *s;
                *s += n32(8 * n.div_ceil(8));
                Some(o)
            })
            .collect();
        let (mut tid, mut set_ids, mut wid): (Vec<(u32, u32)>, Vec<u32>, HashMap<(u32, [u64; ED]), u32>) =
            (Vec::new(), vec![0], HashMap::default());
        let mut wts: Vec<(Vec<u32>, E)> = Vec::new();
        let (mut pp, mut vals, mut groups): (Vec<[u32; 2]>, Vec<[u32; 4]>, Vec<(u32, u32, [usize; 4])>) =
            Default::default();
        let (mut tmp, mut last): (Vec<(u32, Run)>, Option<((u32, [u64; ED]), u32)>) = (Vec::new(), None);
        // A template whose groups equal an earlier template's (runs, weights and set) shares its kappa.
        let (mut alias, mut sig, mut seen): (Vec<u32>, Vec<u32>, HashMap<Vec<u32>, u32>) = Default::default();
        for b in by.chunk_by(|x, y| x.0 == y.0) {
            let (j, w) = (n32(tid.len()), ri(b[0].0));
            let (g0, p0, v0) = (groups.len(), pp.len(), vals.len());
            let one = common.is_none() && b.iter().all(|x| x.3 == b[0].3);
            tid.push((
                b[0].0,
                if one {
                    n32(set_ids.iter().position(|&s| s == b[0].3).unwrap_or_else(|| {
                        set_ids.push(b[0].3);
                        set_ids.len() - 1
                    }))
                } else {
                    0
                },
            ));
            tmp.clear();
            for x in b {
                let k = (if common.is_some() || one { 0 } else { x.3 }, x.1);
                let id = match last {
                    Some((l, id)) if l == k => id,
                    _ => *wid.entry(k).or_insert_with(|| {
                        wts.push((types(k.0), E(k.1)));
                        n32(wts.len() - 1)
                    }),
                };
                last = Some((k, id));
                tmp.push((id, x.2));
            }
            tmp.sort_unstable_by_key(|x| x.0);
            for g in tmp.chunk_by(|x, y| x.0 == y.0) {
                let (p0, v0) = (pp.len(), vals.len());
                for &(_, r) in g {
                    let (a, c, len) = (n32(a0[w]) + r.r0, r.c0, r.len);
                    if len > 1 && r.sc == 0 {
                        pp.push([atop + find(&sa, [a, r.sr, len]), c])
                    } else if len > 1 && r.sr == 0 {
                        pp.push([a, btop + find(&sb, [c, r.sc, len])])
                    } else if len < LONG || (r.sr, r.sc) != (1, 1) {
                        pp.extend((0..len).map(|i| [a + r.sr * i, c + r.sc * i]))
                    } else if len < coarse {
                        vals.push([a, c, len, u32::MAX])
                    } else {
                        let (head, delta) = (a.wrapping_neg() & 7, c.wrapping_sub(a) & 7);
                        let blocks = (len - head) / 8;
                        let (ba, bc) = (ca0[w] + (a + head - n32(a0[w])) / 8, (c + head) / 8);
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
                sig.extend([u32::MAX, x.1]);
                for p in &pp[x.2[0]..x.2[1]] {
                    sig.extend(p)
                }
                sig.push(u32::MAX - 1);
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
        let (ntpl, sets): (usize, Vec<Vec<u32>>) = (tid.len(), set_ids.iter().map(|&s| types(s)).collect());
        let mut all = vals.clone();
        let vkey = |d: &[u32; 4]| (d[3] != u32::MAX, d[2].div_ceil(8), *d);
        all.sort_unstable_by_key(vkey);
        all.dedup();
        let fine = all.partition_point(|d| d[3] == u32::MAX);
        let vid = |d: &[u32; 4]| {
            let k = all.binary_search_by_key(&vkey(d), vkey).unwrap();
            n32(lane_of(if k < fine { k } else { k - fine + fine.next_multiple_of(8) }))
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
        // Lanes: a group's points in pieces of at most STEPS; the first piece takes the diagonals.
        let unit = |w: u32| wts[w as usize].0.is_empty() && wts[w as usize].1 == E::ONE;
        let mut lanes: Vec<(bool, bool, usize, u32, u32, &[[u32; 2]], &[[u32; 4]])> = Vec::new();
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
        lanes.sort_by_cached_key(|l| {
            (
                (l.0 as u64) << 63
                    | (l.1 as u64) << 62
                    | (l.2 as u64) << 48
                    | l.5.first().map_or(0, |p| p[0] as u64) << 16,
                l.3,
                l.4,
            )
        });
        let (mut octs, mut pts, mut vadd) = (Vec::new(), Vec::new(), Vec::new());
        for o in lanes.chunks(8) {
            let steps = o.iter().map(|l| l.2).max().unwrap();
            let at = n32(pts.len());
            for s in 0..steps {
                pts.push([0, 1].map(|side| {
                    core::array::from_fn(|k| {
                        o.get(k).and_then(|l| l.5.get(s)).map_or([za, zb][side], |p| p[side])
                    })
                }))
            }
            for (k, l) in o.iter().enumerate() {
                vadd.extend(l.6.iter().map(|d| [n32(8 * octs.len() + k), vid(d)]))
            }
            octs.push(Oct {
                steps: n32(steps),
                at,
                hasv: o.iter().any(|l| l.1),
                unit: o.iter().all(|l| l.0),
                wt: core::array::from_fn(|k| o.get(k).map_or(0, |l| l.4)),
                tpl: core::array::from_fn(|k| o.get(k).map_or(n32(ntpl), |l| l.3)),
            });
        }
        // Every octet's end is at most the number of points, and the added values lie below eight times the
        // octets: both fit in u32.
        let _ = (n32(pts.len()), n32(8 * octs.len()));
        let (mut use_a, mut use_b) = (vec![0u8; atop as usize / 8 + 1], vec![0u8; nb + 1]);
        for d in diag.iter().filter(|d| d[2] > 0) {
            for (u, x) in [(&mut use_a, d[0]), (&mut use_b, d[1])] {
                for j in x / 8..=(x + d[2] - 1) / 8 {
                    u[j as usize] |= 1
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
        // Segments: (matrix, limb, template) to items (table, row, column, coefficient), and coefficients in
        // K by (row, block); a block with fewer than three of them becomes items. A block of the outer tables
        // is keyed 512 w + 8 r + b for (width, row, block of columns).
        type Item = (u8, u16, u8, E);
        let (mut its, mut chs, mut sg): (
            Vec<Item>,
            Vec<(u16, [u64; 8])>,
            Vec<((u32, u8, u8, u32), [usize; 4])>,
        ) = Default::default();
        let mut loc: Vec<(Vec<Item>, Vec<(u16, [u64; 8])>)> = vec![Default::default(); 4 * ED];
        let mut used = vec![[u32::MAX; 3]; 512 * rbs.len()];
        for (j, &(tpl, set)) in tid.iter().enumerate() {
            let (w, e) = (ri(tpl), &t.tpls[tpl as usize].ents);
            assert!(
                e.iter().all(|x| x.sel < 4 && x.r >> rbs[w] == 0 && x.c >> CB == 0),
                "an entry leaves its template"
            );
            assert!(
                e.windows(2).all(|w| (w[0].sel, w[0].r, w[0].c) < (w[1].sel, w[1].r, w[1].c)),
                "entries are sorted and distinct"
            );
            let mut i = 0;
            while i < e.len() {
                let x = &e[i];
                let wire = i + ED <= e.len()
                    && (1..ED).all(|l| {
                        let y = &e[i + l];
                        (y.sel, y.r, y.c as usize) == (x.sel, x.r, x.c as usize + l)
                            && y.e() == e[i + l - 1].e().mul_y()
                    });
                let (l, b) = (
                    (0..ED).find(|&l| x.e[l] != 0).unwrap_or(0),
                    (512 * w + 8 * x.r as usize + (x.c as usize >> 3)) as u16,
                );
                let single = (l + 1..ED).all(|k| x.e[k] == 0);
                let s = &mut loc[ED * x.sel as usize + if single { l } else { 0 }];
                if !single {
                    s.0.push((wire as u8, b, x.c & 7, x.e()))
                } else if wire || x.e[l] == 1 {
                    s.0.push((wire as u8, b, x.c & 7, E::from_k(x.e[l])))
                } else {
                    if s.1.last().map(|c| c.0) != Some(b) {
                        s.1.push((b, [0; 8]))
                    }
                    s.1.last_mut().unwrap().1[x.c as usize & 7] = x.e[l]
                }
                i += if wire { ED } else { 1 };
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
                sg.push(((set, (k / ED) as u8, (k % ED) as u8, alias[j]), [i0, its.len(), c0, chs.len()]));
            }
        }
        sg.sort_by_key(|s| s.0);
        let mut ob: [Vec<[u8; 3]>; 3] = Default::default();
        for (b, u) in used.iter_mut().enumerate() {
            for k in 0..3 {
                if u[k] == 0 {
                    u[k] = n32(ob[k].len());
                    ob[k].push([(b >> 9) as u8, (b >> 3 & 63) as u8, (b & 7) as u8])
                }
            }
        }
        let (mut classes, mut stpl, mut plain, mut withk): (
            Vec<(u32, u8, u8, u32)>,
            Vec<u32>,
            Vec<(usize, u32, usize)>,
            Vec<(usize, u32, usize)>,
        ) = Default::default();
        let mut scaled: [Vec<(u32, Vec<(u32, E)>)>; 2] = Default::default();
        let at = |x: &Item| {
            n32(8 * (used[x.1 as usize][x.0 as usize] as usize + x.0 as usize * ob[0].len()) + x.2 as usize)
        };
        let mut n = 0;
        for same in sg.chunk_by(|a, b| a.0 == b.0) {
            let (set, sel, l, j) = same[0].0;
            if classes.last().map(|c| (c.0, c.1, c.2)) != Some((set, sel, l)) {
                while stpl.len() % 8 != 0 {
                    stpl.push(n32(ntpl))
                }
                classes.push((set, sel, l, 0))
            }
            let slot = n32(stpl.len());
            stpl.push(j);
            classes.last_mut().unwrap().3 = n32(stpl.len().div_ceil(8));
            let (mut ones, mut sc): (usize, [Vec<(u32, E)>; 2]) = (0, Default::default());
            for x in same.iter().flat_map(|s| &its[s.1[0]..s.1[1]]) {
                if x.3 == E::ONE { ones += 1 } else { sc[!x.3.is_k() as usize].push((at(x), x.3)) }
            }
            if ones > 0 {
                plain.push((ones, slot, n))
            }
            for (s, v) in scaled.iter_mut().zip(sc) {
                s.extend(v.chunks(STEPS).map(|p| (slot, p.to_vec())))
            }
            let kn: usize = same.iter().map(|s| s.1[3] - s.1[2]).sum();
            if kn > 0 {
                withk.push((kn, slot, n))
            }
            n += same.len();
        }
        let spare = n32(stpl.len().next_multiple_of(8));
        let [(ko, ks), (eo, es)] = scaled.map(|mut s| {
            s.sort_by_key(|x| (x.1.len(), x.0));
            let (mut o, mut st): (Vec<([u32; 8], u32)>, Vec<([u32; 8], E8)>) = Default::default();
            for g in s.chunks(8) {
                for i in 0..g[g.len() - 1].1.len() {
                    let x = |k: usize| g.get(k).and_then(|l| l.1.get(i)).copied().unwrap_or((0, E::ZERO));
                    st.push((
                        core::array::from_fn(|k| x(k).0),
                        E8::from_slice(&core::array::from_fn::<E, 8, _>(|k| x(k).1)),
                    ));
                }
                o.push((core::array::from_fn(|k| g.get(k).map_or(spare, |l| l.0)), n32(st.len())));
            }
            (o, st)
        });
        let ks: Vec<([u32; 8], K8)> = ks.into_iter().map(|(i, e)| (i, e.0[0])).collect();
        while stpl.len() % 8 != 0 {
            stpl.push(n32(ntpl))
        }
        plain.sort_unstable();
        withk.sort_unstable();
        let (mut segs, mut items, mut ksegs, mut chunks) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let group_of = |n: usize| {
            let k = sg[n].0;
            sg[n..].iter().take_while(move |s| s.0 == k)
        };
        for (_, s, n) in plain {
            for x in group_of(n) {
                items.extend(its[x.1[0]..x.1[1]].iter().filter(|x| x.3 == E::ONE).map(at))
            }
            segs.push([s, n32(items.len())])
        }
        for (_, s, n) in withk {
            for x in group_of(n) {
                chunks
                    .extend(chs[x.1[2]..x.1[3]].iter().map(|c| (used[c.0 as usize][2], K8::from_array(c.1))))
            }
            ksegs.push([s, n32(chunks.len())])
        }
        while ksegs.len() % 8 != 0 {
            ksegs.push([n32(stpl.len()), n32(chunks.len())])
        }
        Eval {
            st: t.st,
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
        }
    }
}
