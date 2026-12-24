//! Row instances: the families of arrays and the rows that share an instance.
use super::*;

impl Plan {
    /// Families of arrays that map their indices to lines alike; they share row instances.
    pub(super) fn families(&self, maps: &[Map]) -> Vec<Vec<usize>> {
        let mut out: Vec<Vec<usize>> = Vec::new();
        for x in self.order(maps) {
            match out
                .iter_mut()
                .find(|f| x != 0 && self.arrs[f[0]].ds == self.arrs[x].ds && maps[f[0]].at == maps[x].at)
            {
                Some(f) => f.push(x),
                None => out.push(vec![x]),
            }
        }
        for f in &mut out {
            f.sort_unstable()
        }
        out
    }
    /// The row instances of a family: one for each slot of calls with its fixed lanes; groups, plain rows and
    /// linear rows join the instance with which they share most column instances.
    pub(super) fn cluster(&self, fam: &[usize], lay: &Layout, c: &Columns) -> Vec<Ln> {
        let m = &c.maps[fam[0]];
        let inst = |&(k, i): &(u8, u32)| match k as usize {
            KW => c.wire[self.wstart[i as usize] as usize] / COLS as u32,
            KU => c.call[i as usize],
            KA => c.and[i as usize] / ANDS as u32,
            _ => {
                if i >> 30 == 1 {
                    lay.stmt_at() as u32 + (i & 0x3fff_ffff)
                } else {
                    i
                }
            }
        };
        // A full line near the end stands for all.
        let mut count = vec![0; m.h as usize];
        for a in &m.at {
            count[a.0 as usize] += 1
        }
        let line = count.iter().rposition(|&n| n == m.p).unwrap() as u32;
        let mut rep = vec![0usize; m.p as usize];
        for (j, a) in m.at.iter().enumerate() {
            if a.0 == line {
                rep[a.1 as usize] = j
            }
        }
        let set = |k: usize, q: u32, v: u32| -> Vec<u32> {
            let mut s: Vec<u32> = self
                .refs(k, self.arrs[fam[q as usize]].items[k][(v / m.p) as usize][rep[(v % m.p) as usize]])
                .iter()
                .map(inst)
                .collect();
            s.sort_unstable();
            s.dedup();
            s
        };
        let bands = |k: usize, p: u32| -> Vec<(u32, u32)> {
            fam.iter()
                .enumerate()
                .flat_map(|(q, &x)| (0..self.arrs[x].n(k) * p).map(move |v| (q as u32, v)))
                .collect()
        };
        let mut lns: Vec<Ln> =
            bands(KU, 1).into_iter().map(|u| Ln { u: Some(u), ..Default::default() }).collect();
        let owner: HashMap<(u32, u32), usize> =
            lns.iter().enumerate().map(|(i, l)| (l.u.unwrap(), i)).collect();
        let mut seen: Vec<HashMap<u32, u32>> = vec![HashMap::default(); lns.len()];
        let mut inv: HashMap<u32, Vec<u32>> = HashMap::default();
        let add =
            |ln: usize, s: &[u32], seen: &mut Vec<HashMap<u32, u32>>, inv: &mut HashMap<u32, Vec<u32>>| {
                for &i in s {
                    let n = seen[ln].entry(i).or_default();
                    *n += 1;
                    if *n == 1 {
                        inv.entry(i).or_default().push(ln as u32)
                    }
                }
            };
        let room = |k: usize, l: &Ln| match k {
            KG => l.g.is_none(),
            KP => l.p.len() < 15 + l.u.is_none() as usize,
            _ => l.l.len() - l.fixed < if l.u.is_some() { 20 } else { 32 },
        };
        let mut loose: Vec<(usize, u32, u32, usize, Vec<u32>)> = Vec::new();
        let slots = &self.memo.lock().unwrap().slot.clone();
        let known = |k: usize, q: u32, v: u32| {
            let p = if k == KG || k == KU { 1 } else { m.p };
            slots.get(&(self.names[fam[q as usize]][k][(v / p) as usize], p, v % p)).copied()
        };
        let mut label: HashMap<u32, usize> = lns
            .iter()
            .enumerate()
            .filter_map(|(i, l)| known(KU, l.u.unwrap().0, l.u.unwrap().1).map(|x| (x.0, i)))
            .collect();
        let mut rest = Vec::new();
        for (q, s) in bands(KL, 1) {
            let x = fam[q as usize];
            let it = &self.arrs[x].items[KL][s as usize];
            let (u, r) = self.lin_call[it[0] as usize];
            let same = u != NONE
                && it.iter().enumerate().all(|(j, &i)| {
                    let (v, q) = self.lin_call[i as usize];
                    v != NONE
                        && q == r
                        && self.own[KU][v as usize] == (x as u32, self.own[KU][u as usize].1, j as u32)
                });
            if !same {
                rest.extend((s * m.p..(s + 1) * m.p).map(|v| (q, v)));
                continue;
            }
            let ln = owner[&(q, self.own[KU][u as usize].1)];
            lns[ln].l.push((q, s, r as u32));
            lns[ln].fixed += 1;
            add(ln, &set(KL, q, s), &mut seen, &mut inv);
        }
        for (k, list) in [(KG, bands(KG, 1)), (KP, bands(KP, m.p)), (KL, rest)] {
            let mut cur: Option<usize> = None;
            for (q, v) in list {
                let s = set(k, q, v);
                let room = |l: &Ln| room(k, l);
                if let Some((lb, r)) = known(k, q, v) {
                    let ln = *label.entry(lb).or_insert_with(|| {
                        lns.push(Ln::default());
                        seen.push(HashMap::default());
                        lns.len() - 1
                    });
                    let l = &mut lns[ln];
                    if room(l)
                        && match k {
                            KG => true,
                            KP => l.p.iter().all(|x| x.2 != r),
                            _ => l.l.iter().all(|x| x.2 != r) && (l.u.is_none() || r >= 12),
                        }
                    {
                        match k {
                            KG => l.g = Some((q, v)),
                            KP => l.p.push((q, v, r)),
                            _ => l.l.push((q, v, r)),
                        }
                        add(ln, &s, &mut seen, &mut inv);
                        continue;
                    }
                }
                let mut best: Option<(usize, usize)> = None;
                for ln in cur.into_iter().chain(s.iter().flat_map(|i| {
                    inv.get(i).into_iter().flat_map(|l| l.iter().rev().take(12).map(|&x| x as usize))
                })) {
                    if !room(&lns[ln]) {
                        continue;
                    }
                    let more = s.iter().filter(|i| !seen[ln].contains_key(i)).count();
                    if best.is_none_or(|b| more < b.0) {
                        best = Some((more, ln))
                    }
                }
                let ln = match best
                    .map(|b| b.1)
                    .or_else(|| if fam[0] == 0 { None } else { lns.iter().position(room) })
                {
                    Some(l) => l,
                    None => {
                        lns.push(Ln::default());
                        seen.push(HashMap::default());
                        lns.len() - 1
                    }
                };
                cur = Some(ln);
                match k {
                    KG => lns[ln].g = Some((q, v)),
                    KP => lns[ln].p.push((q, v, NONE)),
                    _ => lns[ln].l.push((q, v, NONE)),
                }
                add(ln, &s, &mut seen, &mut inv);
                loose.push((k, q, v, ln, s));
            }
        }
        // Moves a row to another instance where that lowers the number of instances read.
        for _ in 0..3 {
            let mut moved = false;
            for (k, q, v, at, s) in loose.iter_mut() {
                let gain = s.iter().filter(|i| seen[*at][i] == 1).count();
                let mut best = (gain, *at);
                for ln in s.iter().flat_map(|i| inv[i].iter().rev().take(24).map(|&x| x as usize)) {
                    if ln == *at || !room(*k, &lns[ln]) {
                        continue;
                    }
                    let more = s.iter().filter(|i| seen[ln].get(i).is_none_or(|&n| n == 0)).count();
                    if more < best.0 {
                        best = (more, ln)
                    }
                }
                if best.1 == *at {
                    continue;
                }
                match *k {
                    KG => {
                        lns[*at].g = None;
                        lns[best.1].g = Some((*q, *v))
                    }
                    KP => {
                        lns[*at].p.retain(|x| (x.0, x.1) != (*q, *v));
                        lns[best.1].p.push((*q, *v, NONE))
                    }
                    _ => {
                        let f = lns[*at].fixed;
                        let i = f + lns[*at].l[f..].iter().position(|x| (x.0, x.1) == (*q, *v)).unwrap();
                        lns[*at].l.remove(i);
                        lns[best.1].l.push((*q, *v, NONE))
                    }
                }
                for i in s.iter() {
                    *seen[*at].get_mut(i).unwrap() -= 1
                }
                add(best.1, s, &mut seen, &mut inv);
                (*at, moved) = (best.1, true);
            }
            if !moved {
                break;
            }
        }
        // Rows as in an empty instance, from the top.
        for l in &mut lns {
            for (v, top) in [(&mut l.p, 16), (&mut l.l, 32)] {
                let mut free = mask(top) & !v.iter().filter(|s| s.2 != NONE).fold(0, |m, s| m | 1u64 << s.2);
                for s in v.iter_mut().filter(|s| s.2 == NONE) {
                    s.2 = 63 - free.leading_zeros();
                    free &= !(1 << s.2)
                }
            }
        }
        lns.retain(|l| l.g.is_some() || !l.p.is_empty() || !l.l.is_empty());
        lns
    }
    /// The rows. Then words of wide arrays change places where that lowers the number of instances that rows
    /// read, and the rows are laid again.
    pub(super) fn rows(&self, lay: &Layout, c: &mut Columns) -> Option<[Vec<u32>; 3]> {
        self.rows_within(lay, c, 1 << lay.mi)
    }
    /// The rows, in the first n row instances.
    pub(super) fn rows_within(&self, lay: &Layout, c: &mut Columns, n: usize) -> Option<[Vec<u32>; 3]> {
        for round in 0..3 {
            let go = |tied: bool| self.rows_at(lay, c, n, tied, round == 2);
            let r = go(lay.calls() <= 1 << lay.mi).or_else(|| go(false))?;
            if round == 2 {
                return Some(r);
            }
            self.refine(c, &r);
        }
        None
    }
    /// Moves words of wide arrays to the instances that their rows read most.
    pub(super) fn refine(&self, c: &mut Columns, rows: &[Vec<u32>; 3]) {
        let mut band: Vec<HashMap<u32, u32>> = vec![HashMap::default(); self.arrs.len()];
        for &(x, _) in &c.wide {
            if band[x].is_empty() {
                band[x] = c.pieces[x]
                    .iter()
                    .enumerate()
                    .filter(|p| p.1.2 == c.maps[x].h)
                    .map(|(i, p)| (p.0, i as u32))
                    .collect()
            }
        }
        let mut read: Vec<HashMap<(u32, u32), Vec<u32>>> = vec![HashMap::default(); self.arrs.len()];
        for k in [KP, KG, KL] {
            for (i, &a) in rows[k - KP].iter().enumerate() {
                for &(kind, g) in self.refs(k, i as u32) {
                    if kind as usize != KW {
                        continue;
                    }
                    let (x, s, j) = self.own[KW][g as usize];
                    let m = &c.maps[x as usize];
                    if let Some(&p) = band[x as usize].get(&(s * m.p + m.at[j as usize].1)) {
                        read[x as usize]
                            .entry((if k == KG { a } else { a >> 5 }, m.at[j as usize].0))
                            .or_default()
                            .push(p)
                    }
                }
            }
        }
        for (x, read) in read.into_iter().enumerate() {
            if read.is_empty() {
                continue;
            }
            // Readers of the same bands along a run count once.
            let mut by: HashMap<Vec<u32>, Vec<(u32, u32)>> = HashMap::default();
            for (k, mut v) in read {
                v.sort_unstable();
                v.dedup();
                by.entry(v).or_default().push(k)
            }
            let mut cls: Vec<(Vec<u32>, i32)> = by
                .into_iter()
                .map(|(v, mut p)| {
                    let mut n = 0;
                    cover(&mut p, |_, _, _| n += 1);
                    (v, n)
                })
                .collect();
            cls.sort();
            let ps = &mut c.pieces[x];
            let mut of: Vec<Vec<usize>> = vec![Vec::new(); ps.len()];
            let mut cnt: Vec<HashMap<u32, u32>> = vec![HashMap::default(); cls.len()];
            for (i, cl) in cls.iter().enumerate() {
                for &p in &cl.0 {
                    of[p as usize].push(i);
                    *cnt[i].entry(ps[p as usize].3).or_default() += 1
                }
            }
            let free: Vec<usize> = c.wide.iter().filter(|w| w.0 == x).map(|w| w.1).collect();
            let mut here: HashMap<u32, Vec<usize>> = HashMap::default();
            for &p in &free {
                here.entry(ps[p].3).or_default().push(p)
            }
            let width = |p: &Piece| self.ws(x, p.0 / c.maps[x].p);
            for _ in 0..4 {
                let mut moved = false;
                for &p in &free {
                    let a = ps[p].3;
                    let gain = |p: usize, other: usize, a: u32, b: u32| {
                        of[p]
                            .iter()
                            .filter(|i| !of[other].contains(i))
                            .map(|&i| {
                                cls[i].1
                                    * ((cnt[i][&a] == 1) as i32
                                        - cnt[i].get(&b).is_none_or(|&n| n == 0) as i32)
                            })
                            .sum::<i32>()
                    };
                    let mut to: Vec<u32> = of[p]
                        .iter()
                        .flat_map(|&i| cnt[i].iter().filter(|e| *e.1 > 0 && *e.0 != a).map(|e| *e.0))
                        .collect();
                    to.sort_unstable();
                    to.dedup();
                    let best = to
                        .iter()
                        .filter_map(|b| here.get(b))
                        .flatten()
                        .filter(|&&t| width(&ps[t]) == width(&ps[p]))
                        .map(|&t| (gain(p, t, a, ps[t].3) + gain(t, p, ps[t].3, a), std::cmp::Reverse(t)))
                        .max();
                    let Some((1.., std::cmp::Reverse(t))) = best else {
                        continue;
                    };
                    let b = ps[t].3;
                    for (q, from, to) in [(p, a, b), (t, b, a)] {
                        for &i in &of[q] {
                            *cnt[i].get_mut(&from).unwrap() -= 1;
                            *cnt[i].entry(to).or_default() += 1
                        }
                        let h = here.get_mut(&from).unwrap();
                        let at = h.iter().position(|&y| y == q).unwrap();
                        h[at] = p + t - q;
                    }
                    let (pp, tt) = (ps[p], ps[t]);
                    (ps[p].3, ps[p].4, ps[t].3, ps[t].4, moved) = (tt.3, tt.4, pp.3, pp.4, true);
                }
                if !moved {
                    break;
                }
            }
            let wire = &mut c.wire;
            self.scatter(x, KW, &c.maps[x], &c.pieces[x], |g, n, o| {
                for l in 0..self.wsz[g as usize] as u32 {
                    wire[(self.wstart[g as usize] + l) as usize] = COLS as u32 * n + o + l
                }
            });
        }
    }
}
