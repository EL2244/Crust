//! The encoder of the packed form's fields.
#![allow(
    clippy::type_complexity,
    reason = "short-lived tuples of indices and values, each used in one place"
)]
use super::*;
use std::collections::BTreeMap;

/// The fields of a list.
pub(super) fn sink(list: &Terms) -> Sink {
    let (cantor, moo) = k_maps();
    let aliases = moore_aliases();
    let mut kd: Vec<u64> = Vec::new();
    let mut kid: HashMap<u64, u64> = HashMap::default();
    let mut ed: Vec<E> = Vec::new();
    let mut eid: HashMap<E, u64> = HashMap::default();
    let mut coef = |e: E, kd: &mut Vec<u64>, kid: &mut HashMap<u64, u64>| -> u64 {
        if e == E::ONE {
            return 0;
        }
        if let Some(&i) = eid.get(&e) {
            return i + 1;
        }
        for &w in &e.0 {
            if w != 0 && !kid.contains_key(&w) {
                kid.insert(w, kd.len() as u64);
                kd.push(w)
            }
        }
        eid.insert(e, ed.len() as u64);
        ed.push(e);
        ed.len() as u64
    };
    // Patterns of rows and the rows of templates.
    let mut pd: Vec<Vec<(u8, u64)>> = Vec::new();
    let mut pid: HashMap<Vec<(u8, u64)>, u64> = HashMap::default();
    let mut tpl_rows: Vec<Vec<(u64, u64, u64)>> = Vec::new();
    for t in &list.tpls {
        let mut rows: BTreeMap<(u8, u8), Vec<(u8, E)>> = BTreeMap::new();
        for e in &t.ents {
            rows.entry((e.sel, e.r)).or_default().push((e.c, e.e()))
        }
        let mut out = Vec::new();
        for ((sel, r), cs) in rows {
            let shift = cs[0].0;
            let cs: Vec<(u8, E)> = cs.into_iter().map(|(c, e)| (c - shift, e)).collect();
            let mut items: Vec<(u8, u64)> = Vec::new();
            let mut i = 0;
            while i < cs.len() {
                let (c, k) = cs[i];
                let wire = i + ED <= cs.len()
                    && (1..ED).all(|l| cs[i + l].0 == c + l as u8 && cs[i + l].1 == k * E::basis(l));
                if wire {
                    let ci = coef(k, &mut kd, &mut kid);
                    items.push((ch::ITEM, c as u64 | 1 << 6 | ci << 8));
                    i += ED;
                    continue;
                }
                if let Some(g) = gen_run(&cs[i..], &aliases) {
                    items.push((
                        ch::ITEM,
                        c as u64 | 2 << 6 | (g.0 as u64) << 8 | (g.1 as u64) << 10 | (g.2 as u64) << 16,
                    ));
                    items.push((ch::GLEN, g.3 as u64));
                    i += g.3;
                    continue;
                }
                let ci = coef(k, &mut kd, &mut kid);
                items.push((ch::ITEM, c as u64 | ci << 8));
                i += 1;
            }
            let id = *pid.entry(items.clone()).or_insert_with(|| {
                pd.push(items);
                pd.len() as u64 - 1
            });
            out.push((sel as u64 | (r as u64) << 2, id, shift as u64));
        }
        out.sort();
        tpl_rows.push(out);
    }
    // Blocks: for each template, (run, coefficient) to tables, grouped by the set of tables.
    let mut by: Vec<BTreeMap<(Run, u64), Vec<u32>>> = vec![BTreeMap::new(); list.tpls.len()];
    for x in &list.terms {
        let c = coef(x.coef(), &mut kd, &mut kid);
        by[x.tpl as usize].entry((x.run, c)).or_default().push(x.ty)
    }
    let mut sets: Vec<Vec<u32>> = Vec::new();
    let mut sid: HashMap<Vec<u32>, u64> = HashMap::default();
    let blocks: Vec<Vec<(u64, Vec<(Run, u64)>)>> = by
        .into_iter()
        .map(|m| {
            let mut g: BTreeMap<Vec<u32>, Vec<(Run, u64)>> = BTreeMap::new();
            for (rc, mut tys) in m {
                tys.sort();
                tys.dedup();
                g.entry(tys).or_default().push(rc)
            }
            g.into_iter()
                .map(|(tys, runs)| {
                    let id = *sid.entry(tys.clone()).or_insert_with(|| {
                        sets.push(tys);
                        sets.len() as u64 - 1
                    });
                    (id, runs)
                })
                .collect()
        })
        .collect();
    let mut w = Sink { plain: Vec::new(), chs: Vec::new() };
    let st = &list.st;
    for x in [st.mu, st.m, st.lty, list.dims.len()] {
        w.v(ch::HDR, x as u64)
    }
    for d in &list.dims {
        for x in [d.mu, d.m, d.rb] {
            w.v(ch::HDR, x as u64)
        }
    }
    w.v(ch::CNT, kd.len() as u64);
    for &k in &kd {
        let (f, x) = k_code(k, &cantor, &moo);
        w.v(ch::KFAM, f as u64);
        w.v(ch::KARG, x)
    }
    w.v(ch::CNT, ed.len() as u64);
    for e in &ed {
        let nz: Vec<usize> = (0..ED).filter(|&l| e.0[l] != 0).collect();
        if nz.len() == 1 {
            w.v(ch::CLIMB, nz[0] as u64);
            w.v(ch::CKIDX, kid[&e.0[nz[0]]])
        } else {
            w.v(ch::CLIMB, ED as u64);
            for l in 0..ED {
                w.v(ch::CKIDX, if e.0[l] == 0 { 0 } else { kid[&e.0[l]] + 1 })
            }
        }
    }
    w.v(ch::CNT, pd.len() as u64);
    for p in &pd {
        w.v(ch::PITEMS, p.iter().filter(|x| x.0 == ch::ITEM).count() as u64);
        for &(c, x) in p {
            w.v(c, x)
        }
    }
    // Templates.
    w.v(ch::CNT, list.tpls.len() as u64);
    let mut holders: HashMap<(u64, u64, u64), Vec<usize>> = HashMap::default();
    let rows_lit = |w: &mut Sink, rows: &[(u64, u64, u64)]| {
        w.v(ch::ROWN, rows.len() as u64);
        let (mut prev, mut i) = (0u64, 0usize);
        while i < rows.len() {
            let (k, p, s) = rows[i];
            let mut n = 1;
            if i + 2 < rows.len() {
                let (dk, ds) = (rows[i + 1].0 - k, rows[i + 1].2 as i64 - s as i64);
                while i + n < rows.len()
                    && rows[i + n].1 == p
                    && rows[i + n].0 - rows[i + n - 1].0 == dk
                    && rows[i + n].2 as i64 - rows[i + n - 1].2 as i64 == ds
                {
                    n += 1
                }
                if n >= 3 {
                    w.v(ch::ROWOP, (n as u64) << 1 | 1);
                    w.v(ch::ROWOP, k - prev);
                    w.v(ch::PIDX, p);
                    w.v(ch::SHIFT, s);
                    w.v(ch::KSTEP, dk);
                    w.z(ch::SSTEP, ds);
                    prev = rows[i + n - 1].0;
                    i += n;
                    continue;
                }
            }
            w.v(ch::ROWOP, (k - prev) << 1);
            w.v(ch::PIDX, p);
            w.v(ch::SHIFT, s);
            prev = k;
            i += 1;
        }
    };
    for (j, (t, rows)) in list.tpls.iter().zip(&tpl_rows).enumerate() {
        let mut shared: HashMap<usize, usize> = HashMap::default();
        for r in rows {
            if let Some(h) = holders.get(r) {
                for &k in h {
                    if list.tpls[k].rb == t.rb {
                        *shared.entry(k).or_default() += 1
                    }
                }
            }
        }
        let best =
            shared.into_iter().max_by_key(|&(k, n)| (2 * n as i64 - (tpl_rows[k].len() - n) as i64, k));
        let mut lit = Sink { plain: Vec::new(), chs: Vec::new() };
        lit.v(ch::THEAD, (t.rb as u64) << 1);
        rows_lit(&mut lit, rows);
        let mut del = Sink { plain: Vec::new(), chs: Vec::new() };
        if let Some((k, _)) = best {
            let set: crate::det::HashSet<&(u64, u64, u64)> = rows.iter().collect();
            let kept: crate::det::HashSet<&(u64, u64, u64)> =
                tpl_rows[k].iter().filter(|r| set.contains(r)).collect();
            del.v(ch::THEAD, ((j - k) as u64) << 1 | 1);
            let gone: Vec<u64> = tpl_rows[k]
                .iter()
                .enumerate()
                .filter(|(_, r)| !kept.contains(r))
                .map(|(i, _)| i as u64)
                .collect();
            del.v(ch::DROPN, gone.len() as u64);
            let mut prev = 0u64;
            for &g in &gone {
                del.v(ch::DROP, g - prev);
                prev = g
            }
            let added: Vec<(u64, u64, u64)> = rows.iter().filter(|r| !kept.contains(r)).copied().collect();
            rows_lit(&mut del, &added);
        }
        let pick = if best.is_some() && del.plain.len() < lit.plain.len() { del } else { lit };
        w.plain.extend_from_slice(&pick.plain);
        w.chs.extend_from_slice(&pick.chs);
        for r in rows {
            holders.entry(*r).or_default().push(j)
        }
    }
    // Sets of tables.
    w.v(ch::SETN, sets.len() as u64);
    for s in &sets {
        w.v(ch::SETN, s.len() as u64);
        let mut prev = 0u32;
        for (i, &t) in s.iter().enumerate() {
            w.v(ch::SETT, if i == 0 { t as u64 } else { (t - prev) as u64 });
            prev = t
        }
    }
    // Terms by template.
    let zz = |x: i64| ((x << 1) ^ (x >> 63)) as u64;
    let (mut r0, mut off) = (0u32, 0i64);
    let mut mtf: Vec<(u64, u64, u64)> = Vec::new();
    let mut mtf2: Vec<(u64, u64, u64)> = Vec::new();
    let put = |w: &mut Sink, l: &mut Vec<(u64, u64, u64)>, c: u8, cv: u8, rec: (u64, u64, u64)| match l
        .iter()
        .position(|x| *x == rec)
    {
        Some(i) => {
            w.v(c, i as u64);
            let x = l.remove(i);
            l.insert(0, x)
        }
        None => {
            w.v(c, MTF as u64);
            w.v(cv, rec.0);
            w.v(cv + 1, rec.1);
            w.v(cv + 2, rec.2);
            l.insert(0, rec);
            l.truncate(MTF)
        }
    };
    for bl in &blocks {
        w.v(ch::NBLK, bl.len() as u64);
        for (b, (id, runs)) in bl.iter().enumerate() {
            w.v(ch::SETID, *id);
            w.v(ch::NRUN, runs.len() as u64);
            for (k, (r, c)) in runs.iter().enumerate() {
                let kind: u64 = if r.len == 1 {
                    0
                } else {
                    match (r.sr, r.sc) {
                        (1, 1) => 1,
                        (1, 0) => 2,
                        (0, 1) => 3,
                        _ => 4,
                    }
                };
                w.v(ch::THDR, kind | ((*c != 0) as u64) << 3);
                let q = if b > 0 { bl[b - 1].1.get(k).map(|x| x.0) } else { None };
                if let Some(q) = q {
                    put(
                        &mut w,
                        &mut mtf,
                        ch::MTF,
                        ch::TRI,
                        (
                            zz(r.r0 as i64 - q.r0 as i64),
                            zz(r.c0 as i64 - q.c0 as i64),
                            zz(r.len as i64 - q.len as i64),
                        ),
                    )
                } else {
                    put(
                        &mut w,
                        &mut mtf2,
                        ch::MTF2,
                        ch::REC,
                        (zz(r.r0 as i64 - r0 as i64), zz((r.c0 as i64 - r.r0 as i64) - off), r.len as u64),
                    )
                }
                if kind == 4 {
                    w.v(ch::STR, r.sr as u64);
                    w.v(ch::STR, r.sc as u64)
                }
                if *c != 0 {
                    w.v(ch::COEF, *c)
                }
                r0 = r.r0;
                off = r.c0 as i64 - r.r0 as i64;
            }
        }
    }
    w
}
