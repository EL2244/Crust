//! The plan: the arrays of a recording and the choice of their modes.
use super::super::context::GROUP;
use super::super::context::K_AND;
use super::super::context::K_CALL;
use super::super::context::K_STMT;
use super::super::context::K_WIRE;
use super::super::context::Var;
use super::*;
use crate::det::HashSet;
use std::hash::Hash;
use std::hash::Hasher;
use std::sync::Arc;

impl Plan {
    /// The plan of a recording, following the choices in the memo.
    pub fn with(sh: &Shape, memo: Memo) -> Self {
        assert!(sh.pend.is_empty(), "flush before planning");
        let root = tree(sh);
        let mut lvs = Vec::new();
        levels(&root, 0, 1, &mut lvs);
        let (mut wstart, mut wg, mut off) =
            (Vec::with_capacity(sh.wsz.len()), Vec::with_capacity(sh.words as usize), 0u32);
        for (g, &s) in sh.wsz.iter().enumerate() {
            wstart.push(off);
            off += s as u32;
            for _ in 0..s {
                wg.push(g as u32)
            }
        }
        let mut urun = vec![0u32; sh.lanes_set.len()];
        for (k, &u) in sh.run_order.iter().enumerate() {
            urun[u as usize] = k as u32
        }
        let end = cnt(&sh.mark());
        let col = |v: Var| -> (u8, u32, u8) {
            let x = v & ((1 << 60) - 1);
            match v >> 60 {
                K_WIRE => {
                    let g = wg[x as usize];
                    (KW as u8, g, (x as u32 - wstart[g as usize]) as u8)
                }
                K_CALL => (KU as u8, urun[(x >> 6) as usize], (x & 63) as u8),
                K_AND => (KA as u8, (x >> 2) as u32, (x & 3) as u8),
                K_STMT => (KF as u8, (x >> 6) as u32 | 1 << 30, (x & 63) as u8),
                _ => (KF as u8, (x >> 6) as u32, (x & 63) as u8),
            }
        };
        let mut ents: Vec<Raw> = Vec::new();
        let co = |e: &crate::outer::field::E| {
            e.0.iter().fold(0u64, |h, &w| (h.rotate_left(23) ^ w).wrapping_mul(0x9e37_79b9_7f4a_7c15))
        };
        let mut refs: [Refs; 3] = core::array::from_fn(|_| (vec![0], Vec::new()));
        let close = |refs: &mut Refs, es: &[Raw]| {
            let mut r: Vec<(u8, u32)> = es.iter().map(|x| (x.4.0, x.4.1)).collect();
            r.sort_unstable();
            r.dedup();
            refs.1.extend(r);
            refs.0.push(refs.1.len() as u32);
        };
        for i in 0..end[KP] {
            let s = ents.len();
            for k in 0..3 {
                for (v, e) in sh.plain[k].row(i as usize) {
                    ents.push((KP as u8, i, 0, k as u8, col(*v), co(e)))
                }
            }
            close(&mut refs[0], &ents[s..])
        }
        for g in 0..end[KG] {
            let s = ents.len();
            for k in 0..3 {
                for r in 0..GROUP {
                    for (v, e) in sh.grp[k].row(GROUP * g as usize + r) {
                        ents.push((KG as u8, g, r as u8, k as u8, col(*v), co(e)))
                    }
                }
            }
            close(&mut refs[1], &ents[s..])
        }
        for i in 0..end[KL] {
            let s = ents.len();
            for (v, e) in sh.lin.row(i as usize) {
                ents.push((KL as u8, i, 0, 3, col(*v), co(e)))
            }
            close(&mut refs[2], &ents[s..])
        }
        let nl = lvs.len();
        let mut p = Self {
            wsz: sh.wsz.clone(),
            wstart,
            words: off as usize,
            count: end.map(|x| x as usize),
            nstmt: sh.nstmt,
            lin_call: sh.lin_call.clone(),
            lvs,
            arrs: Vec::new(),
            own: Default::default(),
            refs,
            names: Vec::new(),
            inlined: Vec::new(),
            memo: std::sync::Mutex::new(memo),
        };
        let mut inline = vec![false; nl];
        let mut modes: Vec<Option<Mode>> = vec![None; nl];
        for round in 0..4 {
            let mut w = Walk {
                lvs: &p.lvs,
                inline: &inline,
                arrs: vec![Arr {
                    lv: 0,
                    ds: Vec::new(),
                    home: 0,
                    mode: Mode::Inline,
                    alt: Vec::new(),
                    items: Default::default(),
                }],
                ids: vec![usize::MAX; nl],
                own: core::array::from_fn(|k| vec![(NONE, 0, 0); end[k] as usize]),
            };
            w.go(&root, 0, &mut Vec::new(), 0, (0, 0), &mut [0; 6]);
            (p.arrs, p.own) = (w.arrs, w.own);
            assert!(
                p.arrs.iter().all(|a| a.items.iter().flatten().flatten().all(|&x| x != NONE)),
                "iterations of a level differ"
            );
            p.rehome();
            for x in 0..p.arrs.len() {
                let m = modes[p.arrs[x].lv]
                    .filter(|m| p.arrs[x].free() || matches!(m, Mode::Lay { p: 1, .. }))
                    .unwrap_or_else(|| p.first_mode(x));
                p.arrs[x].mode = m
            }
            let more = p.choose(&ents, round < 3);
            for ar in &p.arrs {
                modes[ar.lv] = Some(ar.mode)
            }
            if more.is_empty() {
                break;
            }
            for k in more {
                inline[k] = true
            }
        }
        let (paths, site) = sites(&sh.ev, end);
        let mut rank: HashMap<(usize, u32), u32> = HashMap::default();
        p.names = p.arrs.iter().map(|a| core::array::from_fn(|k| vec![0; a.n(k) as usize])).collect();
        for k in 0..6 {
            for (i, &(x, s, j)) in p.own[k].iter().enumerate() {
                if j == 0 {
                    let r = rank.entry((k, site[k][i])).or_default();
                    let mut h = crate::det::Mix::default();
                    (&paths[site[k][i] as usize], k, *r, if k == KW { p.wsz[i] } else { 0 }).hash(&mut h);
                    p.names[x as usize][k][s as usize] = h.finish();
                    *r += 1;
                }
            }
        }
        p
    }
    /// Moves into an array the linear rows outside loops that fix lanes of that array's calls, one row for
    /// each line.
    pub(super) fn rehome(&mut self) {
        let mut by: std::collections::BTreeMap<(u32, u32, u8), Vec<(u32, u32)>> = Default::default();
        for it in &self.arrs[0].items[KL] {
            let (u, r) = self.lin_call[it[0] as usize];
            if u != NONE {
                let (x, s, j) = self.own[KU][u as usize];
                if x != 0 {
                    by.entry((x, s, r)).or_default().push((j, it[0]))
                }
            }
        }
        for ((x, _, _), mut v) in by {
            let ar = &mut self.arrs[x as usize];
            v.sort_unstable();
            if v.len() != ar.size() as usize || v.iter().enumerate().any(|(j, e)| e.0 != j as u32) {
                continue;
            }
            for &(j, i) in &v {
                self.own[KL][i as usize] = (x, ar.n(KL), j)
            }
            ar.items[KL].push(v.iter().map(|e| e.1).collect());
        }
        let own = &mut self.own[KL];
        self.arrs[0].items[KL].retain(|it| own[it[0] as usize].0 == 0);
        for (s, it) in self.arrs[0].items[KL].iter().enumerate() {
            own[it[0] as usize].1 = s as u32
        }
    }
    /// The first instance of a slot of calls.
    pub(super) fn base(&self, x: usize, s: u32, m: &Map, call: &[u32]) -> usize {
        (call[self.arrs[x].items[KU][s as usize][0] as usize] - m.at[0].0) as usize
    }
    /// The memo with this circuit's choices added.
    pub fn memo(&self) -> Memo {
        self.memo.lock().unwrap().clone()
    }
    /// A name of a level that also holds the counts of its digits.
    pub(super) fn exact(&self, lv: usize, ds: &[u32]) -> u64 {
        let mut h = crate::det::Mix::default();
        (self.lvs[lv].uniq, ds).hash(&mut h);
        h.finish()
    }
    /// The digits of an array that a mode may run along.
    pub(super) fn digits(&self, x: usize) -> Vec<usize> {
        (0..self.arrs[x].ds.len()).collect()
    }
    /// The mode to start from: the outermost digit of size 8 or more runs fastest, or the widest if there is
    /// none, and a tall array without calls or groups takes a wider pitch.
    pub(super) fn first_mode(&self, x: usize) -> Mode {
        let (a, ch) = (&self.arrs[x], self.digits(x));
        let fd = ch
            .iter()
            .copied()
            .find(|&i| a.ds[i] >= 8)
            .or(ch.iter().copied().max_by_key(|&i| (a.ds[i], i)))
            .unwrap_or(0) as u8;
        let mut m = Mode::Lay { pd: fd, p: 1, fd, rev: false };
        if a.free() {
            for p in [2, 4, 8, 16] {
                if a.map(m).h > TALL && p <= a.ds[fd as usize] {
                    m = Mode::Lay { pd: fd, p: p as u8, fd, rev: false }
                }
            }
        }
        m
    }
    /// The words of a word slot (1, or ED for an element).
    pub(super) fn ws(&self, ar: usize, s: u32) -> u32 {
        self.wsz[self.arrs[ar].items[KW][s as usize][0] as usize] as u32
    }
    /// The (block, column) of each word slot and position when they fill instances in order.
    pub(super) fn offsets(&self, ar: usize, m: &Map) -> Vec<(u32, u8)> {
        let n = self.arrs[ar].n(KW);
        let (mut b, mut c) = (0, 0);
        (0..n * m.p)
            .map(|v| {
                let w = self.ws(ar, if m.inline { v % n } else { v / m.p });
                if c + w > 64 {
                    b += 1;
                    c = 0
                }
                c += w;
                (b, (c - w) as u8)
            })
            .collect()
    }
    /// The price of the entries between two arrays under the given maps: of the runs (each LINK plus a
    /// sixteenth of its length, rounded down) and of the template entries.
    pub(super) fn pair_price(&self, es: &[En], mr: &Map, mc: &Map, off: &[(u32, u8)]) -> (usize, usize) {
        let virt = |m: &Map, s: u32, j: u32, n: u32| {
            let (l, pos) = m.at[j as usize];
            (if m.inline { pos * n + s } else { s * m.p + pos }, l)
        };
        let mut v: Vec<(u64, u32, u32, u64)> = es
            .iter()
            .map(|x| {
                let ar = &self.arrs[x.ra as usize];
                let (s, r) = virt(mr, x.rs, x.rj, ar.n(x.rk as usize));
                let (rb, rr) = match x.rk as usize {
                    KG => (s, 16 + x.rr as u32),
                    KP => (s / 16, s % 16),
                    _ => {
                        if x.ru != NONE {
                            (virt(mr, x.ru, x.rj, ar.n(KU)).0, x.rr as u32)
                        } else {
                            (s / 20, 12 + s % 20)
                        }
                    }
                };
                let (cb, c, cc) = if x.ck as usize == KF {
                    (0, x.cs, x.cc as u32)
                } else {
                    let (s, c) = virt(mc, x.cs, x.cj, self.arrs[x.ca as usize].n(x.ck as usize));
                    match x.ck as usize {
                        KW => (off[s as usize].0, c, off[s as usize].1 as u32 + x.cc as u32),
                        KU => (s | 1 << 30, c, x.cc as u32),
                        _ => ((s / 8) | (1 << 29), c, s % 8 + 8 * x.cc as u32),
                    }
                };
                (
                    (rb as u64) << 32 | cb as u64,
                    r,
                    c,
                    (x.co ^ ((x.sel as u64) << 11 | (rr as u64) << 6 | cc as u64))
                        .wrapping_mul(0xff51_afd7_ed55_8ccd),
                )
            })
            .collect();
        v.sort_unstable();
        let mut t: Vec<(u64, u64, u32, u32, u32)> = Vec::new();
        let mut i = 0;
        while i < v.len() {
            let (mut k, mut h) = (i, 0u64);
            while k < v.len() && (v[k].0, v[k].1, v[k].2) == (v[i].0, v[i].1, v[i].2) {
                h = (h.rotate_left(7) ^ v[k].3).wrapping_mul(0x9e37_79b9_7f4a_7c15);
                k += 1
            }
            t.push((h, v[i].0, v[i].1, v[i].2, (k - i) as u32));
            i = k;
        }
        t.sort_unstable();
        let (mut cost, mut ents, mut i) = (0, 0, 0);
        while i < t.len() {
            if i == 0 || t[i - 1].0 != t[i].0 {
                ents += t[i].4 as usize
            }
            let mut k = i;
            while k < t.len() && (t[k].0, t[k].1) == (t[i].0, t[i].1) {
                k += 1
            }
            cover(&mut t[i..k].iter().map(|x| (x.2, x.3)).collect::<Vec<_>>(), |_, _, n| {
                cost += LINK + n as usize / 16
            });
            i = k;
        }
        (cost, ents)
    }
    /// Chooses the modes by coordinate descent on the price, and returns the levels that it chose to inline.
    pub(super) fn choose(&mut self, ents: &[Raw], may_inline: bool) -> Vec<usize> {
        let mut es: Vec<En> = ents
            .iter()
            .map(|&(rk, ri, mut rr, sel, (ck, ci, cc), co)| {
                let (ra, rs, rj) = self.own[rk as usize][ri as usize];
                let (ca, cs, cj) =
                    if ck as usize == KF { (NONE, ci, 0) } else { self.own[ck as usize][ci as usize] };
                let mut ru = NONE;
                if rk as usize == KL {
                    let (u, r) = self.lin_call[ri as usize];
                    if u != NONE && self.own[KU][u as usize].0 == ra {
                        ru = self.own[KU][u as usize].1;
                        rr = r
                    }
                }
                En { ra, rk, rr, sel, ck, rs, rj, ru, ca, cs, cj, cc, co }
            })
            .collect();
        es.sort_unstable_by_key(|x| (x.ra, x.ca));
        let n = self.arrs.len();
        let mut pairs: Vec<Vec<(usize, usize)>> = vec![Vec::new(); n];
        let mut all = Vec::new();
        let mut i = 0;
        while i < es.len() {
            let mut k = i;
            while k < es.len() && (es[k].ra, es[k].ca) == (es[i].ra, es[i].ca) {
                k += 1
            }
            pairs[es[i].ra as usize].push((i, k));
            if es[i].ca != NONE && es[i].ca != es[i].ra {
                pairs[es[i].ca as usize].push((i, k))
            }
            all.push((i, k));
            i = k;
        }
        type Made = Arc<(Map, Vec<(u32, u8)>)>;
        let mut made: HashMap<(usize, Mode, usize), Made> = HashMap::default();
        let mut make = |p: &Self, x: usize, m: Mode, home: Option<&Made>| -> Made {
            let id = made.len() + 1;
            made.entry((x, m, home.map_or(0, |h| h.0.id)))
                .or_insert_with(|| {
                    let a = &p.arrs[x];
                    let map = match home {
                        Some(h) => {
                            let rel = a.size() / p.arrs[a.home].size();
                            Map {
                                id,
                                at: (0..a.size()).map(|j| (h.0.at[(j / rel) as usize].0, j % rel)).collect(),
                                p: rel,
                                h: h.0.h,
                                inline: true,
                            }
                        }
                        None => lay_map(&a.ds, m, id),
                    };
                    let off = p.offsets(x, &map);
                    Arc::new((map, off))
                })
                .clone()
        };
        let mut mode: Vec<Mode> = self.arrs.iter().map(|a| a.mode).collect();
        let mut cur: Vec<Made> = (0..n).map(|x| make(self, x, mode[x], None)).collect();
        let fixed: Made = cur[0].clone();
        let mut order: Vec<usize> = (1..n).collect();
        order.sort_by_key(|&x| std::cmp::Reverse(pairs[x].iter().map(|p| p.1 - p.0).sum::<usize>()));
        let mut memo: HashMap<(usize, usize, usize), (usize, usize)> = HashMap::default();
        let (known, inlined) = {
            let m = self.memo.lock().unwrap();
            (m.mode.clone(), m.inline.clone())
        };
        let mut alts: Vec<Vec<(usize, Mode)>> = vec![Vec::new(); n];
        for _sweep in 0..3 {
            let mut changed = false;
            for &x in &order {
                for stage in 0..2 {
                    let (ar, ch) = (&self.arrs[x], self.digits(x));
                    let Mode::Lay { pd, p, fd, rev } =
                        (if mode[x] == Mode::Inline { ar.mode } else { mode[x] })
                    else {
                        unreachable!()
                    };
                    let was = known.get(&self.lvs[ar.lv].uniq).or(known.get(&self.lvs[ar.lv].name)).and_then(|&m| flip(m, ar.ds.len())).filter(|m| matches!(*m, Mode::Lay { pd, p, fd, .. } if ch.contains(&(pd as usize)) && ch.contains(&(fd as usize)) && p as u32 <= ar.ds[pd as usize] && (p == 1 || ar.free())));
                    let inl = inlined
                        .get(&(self.lvs[ar.lv].uniq, self.lvs[ar.lv].n))
                        .or(inlined.get(&(self.lvs[ar.lv].name, self.lvs[ar.lv].n)))
                        .copied();
                    let mut forced = None;
                    let mut cand = vec![Mode::Lay { pd, p, fd, rev }];
                    cand.extend(was);
                    if stage == 0 {
                        if ar.free() {
                            for &d in &ch {
                                for q in [1, 2, 4, 8, 16, ar.ds[d].min(16)] {
                                    if q <= ar.ds[d] {
                                        for f in [fd, d as u8] {
                                            cand.push(Mode::Lay {
                                                pd: if q == 1 { f } else { d as u8 },
                                                p: q as u8,
                                                fd: f,
                                                rev: rev && f == fd,
                                            })
                                        }
                                    }
                                }
                            }
                        }
                        let rel = ar.size() / self.arrs[ar.home].size();
                        let words: u32 = (0..ar.n(KW)).map(|s| self.ws(x, s)).sum();
                        if may_inline
                            && inl != Some(false)
                            && matches!(mode[ar.home], Mode::Lay { p: 1, .. })
                            && (ar.n(KP) + ar.n(KL)) * rel <= 128
                            && words * rel <= 512
                            && (ar.n(KU) + ar.n(KG)) * rel <= 8
                        {
                            cand.push(Mode::Inline)
                        }
                    } else {
                        if mode[x] == Mode::Inline {
                            continue;
                        }
                        for &d in &ch {
                            for r in [false, true] {
                                cand.push(Mode::Lay {
                                    pd: if p == 1 { d as u8 } else { pd },
                                    p,
                                    fd: d as u8,
                                    rev: r,
                                })
                            }
                        }
                    }
                    let same = self.exact(ar.lv, &ar.ds);
                    if inlined.get(&(same, 0)) == Some(&true) && cand.contains(&Mode::Inline) {
                        cand = vec![Mode::Inline]
                    } else if let Some(m) =
                        known.get(&same).and_then(|&m| flip(m, ar.ds.len())).filter(|m| Some(*m) == was)
                    {
                        cand.retain(|c| stage == 0 && matches!(c, Mode::Lay { fd, rev, .. } if matches!(m, Mode::Lay { fd: f, rev: r, .. } if (f, r) == (*fd, *rev))));
                        cand.insert(0, m);
                        forced = Some(m)
                    }
                    let mut seen = HashSet::default();
                    cand.retain(|m| seen.insert(*m));
                    if cand.len() == 1 && cand[0] == mode[x] {
                        continue;
                    }
                    let mut res: Vec<(usize, Mode, Made)> = Vec::new();
                    let mut made: Vec<(Mode, Made)> = cand
                        .iter()
                        .map(|&m| (m, make(self, x, m, (m == Mode::Inline).then_some(&cur[ar.home]))))
                        .collect();
                    made.retain(|(m, own)| {
                        Some(*m) == forced
                            || !(own.0.h > TALL
                                && ar.free()
                                && own.0.p < 16
                                && cand
                                    .iter()
                                    .any(|c| matches!(c, Mode::Lay { p, .. } if *p as u32 > own.0.p)))
                    });
                    let sides = |own: &Made, s: usize| -> (Made, Made) {
                        let (ra, ca) = (es[s].ra as usize, es[s].ca as usize);
                        (
                            (if ra == x { own } else { &cur[ra] }).clone(),
                            (if ca == x {
                                own
                            } else if es[s].ca == NONE {
                                &fixed
                            } else {
                                &cur[ca]
                            })
                            .clone(),
                        )
                    };
                    let jobs: Vec<(usize, usize, Made, Made)> = made
                        .iter()
                        .flat_map(|(_, own)| {
                            pairs[x].iter().map(|&(s, t)| {
                                let (r, c) = sides(own, s);
                                (s, t, r, c)
                            })
                        })
                        .filter(|j| !memo.contains_key(&(j.0, j.2.0.id, j.3.0.id)))
                        .collect();
                    let got: Vec<(usize, usize)> = jobs
                        .par_iter()
                        .map(|(s, t, r, c)| self.pair_price(&es[*s..*t], &r.0, &c.0, &c.1))
                        .collect();
                    for (j, v) in jobs.iter().zip(got) {
                        memo.insert((j.0, j.2.0.id, j.3.0.id), v);
                    }
                    for (m, own) in made {
                        let mut c: usize = pairs[x]
                            .iter()
                            .map(|&(s, _)| {
                                let (r, c) = sides(&own, s);
                                let v = memo[&(s, r.0.id, c.0.id)];
                                v.0 + if Some(m) == was || (m == Mode::Inline && inl == Some(true)) {
                                    0
                                } else {
                                    v.1
                                }
                            })
                            .sum();
                        if m == Mode::Inline {
                            c = c.saturating_sub(2 * LINK)
                        }
                        res.push((c, m, own));
                    }
                    let best = res
                        .iter()
                        .min_by_key(|r| (Some(r.1) != forced, r.0, r.1 != Mode::Inline, r.1 != mode[x]))
                        .unwrap();
                    if best.1 != mode[x] {
                        changed = true;
                        mode[x] = best.1
                    }
                    cur[x] = best.2.clone();
                    if stage == 0 {
                        alts[x] = res.iter().filter(|r| r.1 != Mode::Inline).map(|r| (r.0, r.1)).collect()
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let mut more = Vec::new();
        for x in 0..n {
            if mode[x] == Mode::Inline {
                let a = &self.arrs[x];
                more.push(a.lv);
                self.inlined.push(self.exact(a.lv, &a.ds));
                continue;
            }
            let base = alts[x].iter().map(|a| a.0).min().unwrap_or(0);
            let mut alt = vec![(base, mode[x])];
            alts[x].sort_by_key(|a| a.0);
            let mut ps = vec![cur[x].0.p];
            for &(c, m) in &alts[x] {
                if let Mode::Lay { p, .. } = m
                    && !ps.contains(&(p as u32))
                {
                    ps.push(p as u32);
                    alt.push((c, m))
                }
            }
            (self.arrs[x].mode, self.arrs[x].alt) = (mode[x], alt);
        }
        more
    }
}
