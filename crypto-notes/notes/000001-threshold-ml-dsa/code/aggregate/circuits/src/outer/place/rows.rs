//! Rows: the places of plain rows, groups and linear rows within the row instances of each family.
use super::*;
use crate::det::HashSet;

impl Plan {
    /// The rows in row instances from the first n, following the memo where it can. With last set, a
    /// placement that succeeds also writes its choices into the memo.
    pub(super) fn rows_at(
        &self,
        lay: &Layout,
        c: &Columns,
        n: usize,
        tied: bool,
        last: bool,
    ) -> Option<[Vec<u32>; 3]> {
        // One mask a row instance: plain rows in bits 0 to 15, linear rows in bits 16 to 47 and the group in
        // bit 48.
        let mut l = Lines(vec![mask(49); n]);
        l.0[0] &= !1;
        let mut out = [vec![NONE; self.count[KP]], vec![NONE; self.count[KG]], vec![NONE; self.count[KL]]];
        let mut memo = self.memo.lock().unwrap().rows.clone();
        let fams = self.families(&c.maps);
        let key = |f: &[usize]| -> Vec<_> {
            f.iter()
                .map(|&x| {
                    (
                        self.lvs[self.arrs[x].lv].name,
                        c.maps[x].p,
                        core::array::from_fn::<u32, 6, _>(|k| self.arrs[x].n(k)),
                    )
                })
                .collect()
        };
        let named = |f: &[usize]| {
            let m = self.memo.lock().unwrap();
            f.iter().any(|&x| {
                [KP, KG, KL]
                    .iter()
                    .any(|&k| self.names[x][k].iter().any(|&n| m.slot.contains_key(&(n, c.maps[x].p, 0))))
            })
        };
        let mut all: Vec<Vec<Ln>> = fams
            .iter()
            .map(|f| match memo.get(&key(f)).filter(|_| f[0] != 0 && !named(f)) {
                Some(l) => l.clone(),
                None => {
                    let l = self.cluster(f, lay, c);
                    memo.entry(key(f)).or_insert_with(|| l.clone());
                    l
                }
            })
            .collect();
        let want = |ln: &Ln| {
            ln.p.iter().fold(0, |m, s| m | 1u64 << s.2)
                | ln.l.iter().fold(0, |m, s| m | 1u64 << (16 + s.2))
                | (ln.g.is_some() as u64) << 48
        };
        // Rows for the bands that have none, or new rows for all but the fixed lanes.
        let settle = |ln: &Ln, m: u64, anew: bool| -> Option<Ln> {
            let bit = |s: &(u32, u32, u32), up: u32| if s.2 == NONE { 0 } else { 1u64 << (up + s.2) };
            let mut fx =
                ln.l[..ln.fixed].iter().fold(0, |m, s| m | bit(s, 16)) | (ln.g.is_some() as u64) << 48;
            if !anew {
                fx |= ln.p.iter().fold(0, |m, s| m | bit(s, 0)) | ln.l.iter().fold(0, |m, s| m | bit(s, 16))
            }
            if m & fx != fx
                || ((m & 0xffff).count_ones() as usize) < ln.p.len()
                || ((m >> 16 & mask(32)).count_ones() as usize) < ln.l.len()
            {
                return None;
            }
            let (mut mp, mut ml) = (m & !fx & 0xffff, (m & !fx) >> 16 & mask(32));
            let mut o = ln.clone();
            for s in o.p.iter_mut().filter(|s| anew || s.2 == NONE) {
                s.2 = 63 - mp.leading_zeros();
                mp &= !(1 << s.2)
            }
            for s in o.l[ln.fixed..].iter_mut().filter(|s| anew || s.2 == NONE) {
                s.2 = 63 - ml.leading_zeros();
                ml &= !(1 << s.2)
            }
            Some(o)
        };
        let abs = self.memo.lock().unwrap().at.get(&lay.lu).cloned().unwrap_or_default();
        let name = |fam: &[usize], ln: &Ln| {
            let p = c.maps[fam[0]].p;
            let (k, q, v) =
                ln.g.map(|g| (KG, g.0, g.1))
                    .or(ln.p.first().map(|e| (KP, e.0, e.1)))
                    .unwrap_or_else(|| (KL, ln.l[0].0, ln.l[0].1));
            (self.names[fam[q as usize]][k][(v / p) as usize], p, v % p)
        };
        let mut lines = Vec::new();
        for pass in 0..3 {
            for (fam, lns) in fams.iter().zip(&mut all) {
                let m = &c.maps[fam[0]];
                let h = m.h as usize;
                let mut cur = if tied { lay.calls().min(n - 1) } else { 0 };
                for ln in lns.iter_mut() {
                    let own = ln.u.filter(|_| tied).map(|(q, u)| self.base(fam[q as usize], u, m, &c.call));
                    let own = own.map(|b| (0, b)).or_else(|| {
                        abs.get(&name(fam, ln))
                            .filter(|a| a.0 == m.h && (a.0 + a.1) as usize <= n)
                            .map(|a| (1, a.1 as usize))
                    });
                    let own = own
                        .filter(|o| o.0 == 0 || pass == 1 && settle(ln, l.common(o.1, h), false).is_some());
                    if own.map_or(2, |o| o.0) != pass || std::mem::replace(&mut ln.done, true) {
                        continue;
                    }
                    let need = (ln.p.len() + ln.l.len()) as u32 + ln.g.is_some() as u32;
                    let (b, got) = match own {
                        Some((0, b)) => {
                            let f = l.common(b, h);
                            (b, settle(ln, f, false).or_else(|| settle(ln, f, true))?)
                        }
                        Some((_, b)) => (b, settle(ln, l.common(b, h), false)?),
                        _ => [(cur, false), (0, false), (0, true)]
                            .into_iter()
                            .find_map(|(from, anew)| l.find(h, from, n, need, |_, f| settle(ln, f, anew)))?,
                    };
                    *ln = got;
                    if own.is_none() && fam[0] == 0 {
                        cur = b
                    }
                    lines.push((name(fam, ln), (m.h, b as u32, 0)));
                    l.take(b, h, want(ln));
                    let put = |k: usize, q: u32, v: u32, f: &mut dyn FnMut(u32, u32)| {
                        for (j, &i) in
                            self.arrs[fam[q as usize]].items[k][(v / m.p) as usize].iter().enumerate()
                        {
                            if m.at[j].1 == v % m.p {
                                f(i, b as u32 + m.at[j].0)
                            }
                        }
                    };
                    for &(q, v, o) in &ln.p {
                        put(KP, q, v, &mut |i, n| out[0][i as usize] = o + 32 * n)
                    }
                    for &(q, v, o) in &ln.l {
                        put(KL, q, v, &mut |i, n| out[2][i as usize] = o + 32 * n)
                    }
                    if let Some((q, s)) = ln.g {
                        put(KG, q, s, &mut |i, n| out[1][i as usize] = n)
                    }
                }
            }
        }
        if !last {
            return Some(out);
        }
        let mut mm = self.memo.lock().unwrap();
        mm.rows = memo;
        for (k, o) in &c.cols {
            mm.cols.entry(k.clone()).or_insert_with(|| o.clone());
        }
        for (ar, &m) in self.arrs.iter().zip(&c.modes).skip(1) {
            if let Some(x) = flip(m, ar.ds.len()) {
                for k in [self.lvs[ar.lv].name, self.lvs[ar.lv].uniq, self.exact(ar.lv, &ar.ds)] {
                    mm.mode.entry(k).or_insert(x);
                }
            }
        }
        for &k in &self.inlined {
            mm.inline.entry((k, 0)).or_insert(true);
        }
        let abs = mm.at.entry(lay.lu).or_default();
        for (k, v) in lines {
            abs.entry(k).or_insert(v);
        }
        for (x, ar) in self.arrs.iter().enumerate() {
            let m = &c.maps[x];
            for s in 0..ar.n(KU) {
                let b = self.base(x, s, m, &c.call);
                abs.entry((self.names[x][KU][s as usize], 1, 0)).or_insert((m.h, b as u32, 0));
            }
            for q in c.pieces[x].iter().filter(|q| q.2 == m.h) {
                abs.entry((self.names[x][KW][(q.0 / m.p) as usize], m.p, q.0 % m.p))
                    .or_insert((m.h, q.3, q.4));
            }
            for (s, it) in ar.items[KA].iter().enumerate() {
                for (&i, a) in it.iter().zip(&m.at).filter(|e| e.1.0 == 0) {
                    abs.entry((self.names[x][KA][s], m.p, a.1)).or_insert((
                        m.h,
                        c.and[i as usize] / ANDS as u32,
                        c.and[i as usize] % ANDS as u32,
                    ));
                }
            }
        }
        let kept: HashSet<usize> = self.arrs.iter().map(|a| a.lv).collect();
        for (i, l) in self.lvs.iter().enumerate().skip(1) {
            for k in [l.name, l.uniq] {
                mm.inline.entry((k, l.n)).or_insert(!kept.contains(&i));
            }
        }
        let mut at: HashMap<u32, u32> = HashMap::default();
        for &(x, i) in &c.wide {
            let ((v, _, _, b, o), p) = (c.pieces[x][i], c.maps[x].p);
            let l = *at.entry(b).or_insert_with(|| {
                mm.labels += 1;
                mm.labels
            });
            mm.slot.entry((self.names[x][KW][(v / p) as usize], p, v % p)).or_insert((l, o));
        }
        for (fam, lns) in fams.iter().zip(&all) {
            for ln in lns {
                mm.labels += 1;
                let (l, p) = (mm.labels, c.maps[fam[0]].p);
                let mut put = |k: usize, q: u32, v: u32, p: u32, r: u32| {
                    mm.slot
                        .entry((self.names[fam[q as usize]][k][(v / p) as usize], p, v % p))
                        .or_insert((l, r));
                };
                for &(q, v, r) in &ln.p {
                    put(KP, q, v, p, r)
                }
                for &(q, v, r) in &ln.l[ln.fixed..] {
                    put(KL, q, v, p, r)
                }
                if let Some((q, s)) = ln.g {
                    put(KG, q, s, 1, 0)
                }
                if let Some((q, s)) = ln.u {
                    put(KU, q, s, 1, 0)
                }
            }
        }
        Some(out)
    }
}
