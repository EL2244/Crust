//! Columns: the places of calls, AND slots and words.
use super::*;

impl Plan {
    /// The column items that a row of kind k reads.
    pub(super) fn refs(&self, k: usize, item: u32) -> &[(u8, u32)] {
        let r = &self.refs[k - KP];
        &r.1[r.0[item as usize] as usize..r.0[item as usize + 1] as usize]
    }
    /// The arrays in the order in which their words are placed: the tallest first, and array 0 last.
    pub(super) fn order(&self, maps: &[Map]) -> Vec<usize> {
        let mut o: Vec<usize> = (0..self.arrs.len()).collect();
        o.sort_by_key(|&x| (x == 0, std::cmp::Reverse(maps[x].h), std::cmp::Reverse(self.arrs[x].n(KW)), x));
        o
    }
    /// The map of each array under its mode.
    pub(super) fn maps(&self) -> Vec<Map> {
        self.arrs.iter().map(|a| a.map(a.mode)).collect()
    }
    /// The instances of the calls: where an earlier circuit in this layout had them, else in the order in
    /// which they run, a slot of an array taking its block when its first call runs.
    pub(super) fn calls(&self, lay: &Layout, maps: &[Map], abs: &Abs) -> Option<Vec<u32>> {
        let mut call = vec![NONE; self.count[KU]];
        let end = lay.nb << lay.lu;
        let mut l = Lines(vec![1; end]);
        for (x, ar) in self.arrs.iter().enumerate() {
            for (s, it) in ar.items[KU].iter().enumerate() {
                let Some(&(h, b, _)) = abs.get(&(self.names[x][KU][s], 1, 0)) else {
                    continue;
                };
                let (h, b) = (h as usize, b as usize);
                if h != it.len() || b + h > end || l.common(b, h) != 1 {
                    continue;
                }
                l.take(b, h, 1);
                for (&u, a) in it.iter().zip(&maps[x].at) {
                    call[u as usize] = b as u32 + a.0
                }
            }
        }
        let mut cur = 0;
        for u in 0..call.len() {
            if call[u] != NONE {
                continue;
            }
            let (x, s, _) = self.own[KU][u];
            let mut it: Vec<(u32, u32)> = self.arrs[x as usize].items[KU][s as usize]
                .iter()
                .zip(&maps[x as usize].at)
                .map(|(&v, a)| (a.0, v))
                .collect();
            it.sort_unstable();
            let (b, _) = l
                .find(it.len(), cur, end, 1, |_, _| Some(()))
                .or_else(|| l.find(it.len(), 0, end, 1, |_, _| Some(())))?;
            l.take(b, it.len(), 1);
            for (i, e) in it.iter().enumerate() {
                call[e.1 as usize] = (b + i) as u32
            }
            cur = b + it.len();
        }
        Some(call)
    }
    /// The AND slots, by bands in the AND banks.
    pub(super) fn ands(&self, lay: &Layout, maps: &[Map], abs: &Abs) -> Option<Vec<u32>> {
        let (a0, a1) = (lay.nb << lay.lu, (lay.nb + lay.na) << lay.lu);
        let mut w = Words {
            l: Lines((0..a1).map(|n| if n < a0 { 0 } else { mask(ANDS as u32) }).collect()),
            w0: a0,
            end: a1,
            tall: usize::MAX,
            in_n: 0,
            must: 0,
        };
        let mut and = vec![NONE; self.count[KA]];
        for x in self.order(maps) {
            let (m, mut ps) = (&maps[x], Vec::new());
            if self.arrs[x].n(KA) == 0 {
                continue;
            }
            let mut bands: Vec<(u32, u32)> = (0..self.arrs[x].n(KA) * m.p).map(|v| (v, 1)).collect();
            bands.retain(|&(v, _)| match abs.get(&(self.names[x][KA][(v / m.p) as usize], m.p, v % m.p)) {
                Some(&(h, b, o))
                    if h == m.h
                        && (b + h) as usize <= a1
                        && w.l.common(b as usize, h as usize) >> o & 1 == 1 =>
                {
                    w.put(b as usize, h as usize, 0, v, 1, o, &mut ps);
                    false
                }
                _ => true,
            });
            let most = (bands.len() as u32).min(ANDS as u32);
            w.fill(m.h as usize, 0, &mut bands, a0, a1, most, &mut ps);
            w.spread(m.h as usize, 0, bands, &mut ps)?;
            self.scatter(x, KA, m, &ps, |i, n, o| and[i as usize] = ANDS as u32 * n + o);
        }
        Some(and)
    }
    /// Calls f(item, instance, column) for the items of a kind, from the pieces of their bands.
    pub(super) fn scatter(
        &self,
        x: usize,
        k: usize,
        m: &Map,
        ps: &[Piece],
        mut f: impl FnMut(u32, u32, u32),
    ) {
        let mut by: Vec<Vec<Piece>> = vec![Vec::new(); (self.arrs[x].n(k) * m.p) as usize];
        for p in ps {
            by[p.0 as usize].push(*p)
        }
        for (s, it) in self.arrs[x].items[k].iter().enumerate() {
            for (j, &i) in it.iter().enumerate() {
                let (l, pos) = m.at[j];
                let p = by[s * m.p as usize + pos as usize]
                    .iter()
                    .find(|p| p.1 <= l && l < p.1 + p.2)
                    .expect("an item without a place");
                f(i, p.3 + l - p.1, p.4);
            }
        }
    }
    /// The columns. The second try prefers the AND banks however many words they already hold, and the third
    /// also leaves aside the places that the memo holds.
    pub(super) fn columns(&self, lay: &Layout) -> Option<Columns> {
        [(false, true), (true, true), (true, false)]
            .into_iter()
            .find_map(|(hard, recall)| self.columns_at(lay, hard, recall))
    }
    /// The columns under one setting of the tries.
    pub(super) fn columns_at(&self, lay: &Layout, hard: bool, recall: bool) -> Option<Columns> {
        if self.nstmt > 1 << lay.sl {
            return None;
        }
        let mut maps = self.maps();
        let abs = if recall {
            self.memo.lock().unwrap().at.get(&lay.lu).cloned().unwrap_or_default()
        } else {
            Abs::default()
        };
        let call = self.calls(lay, &maps, &abs)?;
        let (w0, end) = ((lay.nb + lay.na) << lay.lu, lay.stmt_at());
        let l = Lines((0..end).map(|n| lay.free(n)).collect());
        if l.0.iter().map(|f| f.count_ones() as usize).sum::<usize>() < self.words {
            return None;
        }
        let room = COLS * (end - w0);
        let mut w = Words {
            l,
            w0,
            end,
            tall: ((end - w0) / 2).max(1),
            in_n: 0,
            must: if hard { usize::MAX } else { (self.words + room / 64).saturating_sub(room) },
        };
        let mut pieces: Vec<Vec<Piece>> = vec![Vec::new(); self.arrs.len()];
        let mut left: Vec<Vec<u32>> = self.arrs.iter().map(|a| (0..a.n(KW)).collect()).collect();
        let order = self.order(&maps);
        for x in 0..self.arrs.len() {
            let m = &maps[x];
            left[x].retain(|&s| {
                let wd = self.ws(x, s);
                let at: Vec<_> = (0..m.p)
                    .filter_map(|q| abs.get(&(self.names[x][KW][s as usize], m.p, q)))
                    .filter(|a| {
                        a.0 == m.h
                            && (a.1 + a.0) as usize <= end
                            && w.l.common(a.1 as usize, a.0 as usize) >> a.2 & mask(wd) == mask(wd)
                    })
                    .collect();
                if at.len() < m.p as usize {
                    return true;
                }
                for (q, a) in at.iter().enumerate() {
                    w.put(a.1 as usize, a.0 as usize, 0, s * m.p + q as u32, wd, a.2, &mut pieces[x])
                }
                false
            });
        }
        let mut memo = self.memo.lock().unwrap().cols.clone();
        let (mut cols, mut wide) = (Vec::new(), Vec::new());
        let mut modes: Vec<Mode> = self.arrs.iter().map(|a| a.mode).collect();
        // Arrays of one family whose items of equal index are read by one row go to the same instances if
        // they can.
        let mut with: Vec<Vec<(usize, u32, u32)>> = vec![Vec::new(); self.arrs.len()];
        for fam in self.families(&maps).iter().filter(|f| f.len() > 1) {
            let mut n: HashMap<(u32, (usize, u32, u32)), u32> = HashMap::default();
            let j = self.arrs[fam[0]].size() - 1;
            for &x in fam {
                for k in [KP, KG, KL] {
                    for it in &self.arrs[x].items[k] {
                        let r: Vec<(usize, u32, u32)> = self
                            .refs(k, it[j as usize])
                            .iter()
                            .filter(|r| r.0 as usize <= KU)
                            .map(|r| (r.0 as usize, self.own[r.0 as usize][r.1 as usize]))
                            .filter(|o| o.1.2 == j && fam.contains(&(o.1.0 as usize)))
                            .map(|o| (o.0, o.1.0, o.1.1))
                            .collect();
                        for a in r.iter().filter(|a| a.0 == KW) {
                            for b in r.iter().filter(|b| b.1 != a.1) {
                                *n.entry((a.1, *b)).or_default() += 1
                            }
                        }
                    }
                }
            }
            let mut n: Vec<_> = n.into_iter().collect();
            n.sort_by_key(|&(k, c)| (std::cmp::Reverse(c), k));
            for ((x, b), _) in n {
                with[x as usize].push(b)
            }
        }
        for &x in &order {
            let ar = &self.arrs[x];
            if left[x].is_empty() {
                continue;
            }
            let bands = |p: u32| -> Vec<(u32, u32)> {
                left[x].iter().flat_map(|&s| (0..p).map(move |q| (s * p + q, self.ws(x, s)))).collect()
            };
            let area = bands(1).iter().map(|b| b.1 as usize).sum::<usize>() * ar.size() as usize;
            let (mut got, h0) = (None, maps[x].h as usize);
            let near: Vec<usize> = with[x]
                .iter()
                .filter(|b| maps[b.1 as usize].at == maps[x].at)
                .filter_map(|&(k, y, s)| {
                    if k == KU {
                        Some(self.base(y as usize, s, &maps[x], &call))
                    } else {
                        pieces[y as usize]
                            .iter()
                            .find(|p| p.0 == s * maps[x].p && p.2 as usize == h0)
                            .map(|p| p.3 as usize)
                    }
                })
                .collect();
            if x != 0 {
                let press = w.in_n < w.must;
                for pass in 0..2 {
                    for (rank, &(c, md)) in
                        ar.alt.iter().enumerate().take(if pieces[x].is_empty() { 9 } else { 1 })
                    {
                        let m = ar.map(md);
                        let (h, bd) = (m.h as usize, bands(m.p));
                        let key = (self.lvs[ar.lv].name, bd.clone());
                        let want = memo.get(&key);
                        let mut o = None;
                        if pass == 0 && (rank == 0 || (press && (hard || c <= ar.alt[0].0 + area / 4))) {
                            o = w.single(
                                h,
                                &bd,
                                0,
                                w0,
                                if rank == 0 { &near } else { &[] },
                                want,
                                &mut pieces[x],
                            )
                        }
                        if o.is_none()
                            && h <= w.tall
                            && (pass == 1 || (!press && rank == 0))
                            && (rank == 0 || h0 > w.tall)
                        {
                            o = w.single(
                                h,
                                &bd,
                                w0,
                                end,
                                if rank == 0 { &near } else { &[] },
                                want,
                                &mut pieces[x],
                            )
                        }
                        if let Some(o) = o {
                            modes[x] = md;
                            got = Some((m, key, o));
                            break;
                        }
                    }
                    if got.is_some() || (press && pass == 0 && h0 >= 4) {
                        break;
                    }
                }
            }
            match got {
                Some((m, key, o)) => {
                    maps[x] = m;
                    cols.push((key.clone(), o.clone()));
                    memo.entry(key).or_insert(o);
                }
                None => {
                    let mut bd = bands(maps[x].p);
                    bd.retain(|b| pieces[x].iter().all(|q| q.0 != b.0));
                    let from = pieces[x].len();
                    w.spread(h0, 0, bd, &mut pieces[x])?;
                    wide.extend(
                        (from..pieces[x].len()).filter(|&i| pieces[x][i].2 as usize == h0).map(|i| (x, i)),
                    );
                }
            }
        }
        let mut wire = vec![NONE; self.words];
        for (x, ps) in pieces.iter().enumerate() {
            self.scatter(x, KW, &maps[x], ps, |g, n, o| {
                for l in 0..self.wsz[g as usize] as u32 {
                    wire[(self.wstart[g as usize] + l) as usize] = COLS as u32 * n + o + l
                }
            });
        }
        let and = self.ands(lay, &maps, &abs)?;
        Some(Columns { wire, call, and, maps, cols, pieces, wide, modes })
    }
}
