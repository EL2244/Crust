//! The decoder of the packed form's fields.
use super::*;
use crate::outer::layout::Stack;

/// Reads a list from its fields, within the work budget.
pub(super) fn parse(r: &mut dyn Source) -> Result<Terms, &'static str> {
    let mut budget = BUDGET_PER_BYTE * r.plain_len() + BUDGET_BASE;
    const CAP: usize = 1 << 24;
    let st = Stack { mu: r.n(ch::HDR, 64)?, m: r.n(ch::HDR, 64)?, lty: r.n(ch::HDR, 16)? };
    let nty = r.n(ch::HDR, 1 << 16)?;
    if nty != 1 << st.lty {
        return Err("type count");
    }
    let mut dims = Vec::with_capacity(nty);
    for _ in 0..nty {
        let d = Dim { mu: r.n(ch::HDR, st.mu)?, m: r.n(ch::HDR, st.m)?, rb: r.n(ch::HDR, RB_DATA)? };
        if d.mu < CB || d.m < d.rb || !(d.rb == RB || d.rb == RB_DATA) {
            return Err("dimensions");
        }
        dims.push(d)
    }
    let nk = r.n(ch::CNT, CAP)?;
    let mut kd = Vec::with_capacity(nk.min(1 << 16));
    for _ in 0..nk {
        let f = r.v(ch::KFAM)?;
        if f > 3 {
            return Err("bad K family");
        }
        let x = r.v(ch::KARG)?;
        kd.push(k_value(f as u8, x)?)
    }
    let ne = r.n(ch::CNT, CAP)?;
    let mut ed = Vec::with_capacity(ne.min(1 << 16));
    for _ in 0..ne {
        let l = r.u(ch::CLIMB)?;
        let mut e = E::ZERO;
        if l == ED {
            for x in 0..ED {
                let k = r.u(ch::CKIDX)?;
                if k > 0 {
                    e.0[x] = *kd.get(k - 1).ok_or("K index")?
                }
            }
        } else if l < ED {
            e.0[l] = *kd.get(r.u(ch::CKIDX)?).ok_or("K index")?
        } else {
            return Err("limb");
        }
        if e.is_zero() || e == E::ONE {
            return Err("coefficient");
        }
        ed.push(e);
    }
    let co = |i: usize| -> Result<E, &'static str> {
        if i == 0 { Ok(E::ONE) } else { ed.get(i - 1).copied().ok_or("coefficient index") }
    };
    let np = r.n(ch::CNT, CAP)?;
    let mut pd: Vec<Vec<(u8, E)>> = Vec::with_capacity(np.min(1 << 16));
    for _ in 0..np {
        let n = r.n(ch::PITEMS, 64)?;
        if n == 0 {
            return Err("empty pattern");
        }
        let mut p = Vec::new();
        for _ in 0..n {
            let x = r.v(ch::ITEM)?;
            let c = (x & 63) as u8;
            match x >> 6 & 3 {
                0 => {
                    budget = budget.checked_sub(1).ok_or("too large")?;
                    p.push((c, co(usize::try_from(x >> 8).map_err(|_| "index")?)?))
                }
                1 => {
                    budget = budget.checked_sub(ED).ok_or("too large")?;
                    let k = co(usize::try_from(x >> 8).map_err(|_| "index")?)?;
                    if c as usize + ED > 64 {
                        return Err("wire column");
                    }
                    for l in 0..ED {
                        p.push((c + l as u8, k * E::basis(l)))
                    }
                }
                2 => {
                    let (l, a, z, len) =
                        ((x >> 8 & 3) as usize, (x >> 10 & 63) as usize, (x >> 16) as usize, r.u(ch::GLEN)?);
                    if l >= ED || z >= 64 || len < 3 || len > 64 - z || len > 64 - c as usize {
                        return Err("generated run");
                    }
                    budget = budget.checked_sub(len).ok_or("too large")?;
                    for j in 0..len {
                        let mut e = E::ZERO;
                        e.0[l] = moore()[a][z + j];
                        p.push((c + j as u8, e))
                    }
                }
                _ => return Err("item kind"),
            }
        }
        pd.push(p);
    }
    let nt = r.n(ch::CNT, CAP)?;
    let mut tpls: Vec<Template> = Vec::with_capacity(nt.min(1 << 16));
    let mut trows: Vec<Vec<(u64, usize, u8)>> = Vec::with_capacity(nt.min(1 << 16));
    let mut nents = 0usize;
    let npd = pd.len();
    let lit = |r: &mut dyn Source, cap: usize| -> Result<Vec<(u64, usize, u8)>, &'static str> {
        let n = r.n(ch::ROWN, cap)?;
        let (mut key, mut v) = (0u64, Vec::with_capacity(n));
        while v.len() < n {
            let x = r.v(ch::ROWOP)?;
            if x & 1 == 0 {
                if !v.is_empty() && x >> 1 == 0 {
                    return Err("row key");
                }
                key = key.checked_add(x >> 1).ok_or("row")?;
                let (p, s) = (r.u(ch::PIDX)?, r.v(ch::SHIFT)?);
                if p >= npd || s >= 64 {
                    return Err("row");
                }
                v.push((key, p, s as u8));
            } else {
                let m = usize::try_from(x >> 1).map_err(|_| "row")?;
                if m < 3 || v.len() + m > n {
                    return Err("progression");
                }
                let dk0 = r.v(ch::ROWOP)?;
                if !v.is_empty() && dk0 == 0 {
                    return Err("row key");
                }
                key = key.checked_add(dk0).ok_or("row")?;
                let (p, s, dk, ds) = (r.u(ch::PIDX)?, r.v(ch::SHIFT)?, r.v(ch::KSTEP)?, r.z(ch::SSTEP)?);
                if p >= npd || s >= 64 || dk == 0 {
                    return Err("progression");
                }
                for q in 0..m as u64 {
                    let kk = key.checked_add(q.checked_mul(dk).ok_or("row")?).ok_or("row")?;
                    let ss = (q as i64)
                        .checked_mul(ds)
                        .and_then(|x| x.checked_add(s as i64))
                        .ok_or("progression")?;
                    if !(0..64).contains(&ss) {
                        return Err("progression");
                    }
                    v.push((kk, p, ss as u8));
                }
                key = v.last().unwrap().0;
            }
        }
        Ok(v)
    };
    for j in 0..nt {
        let x = r.v(ch::THEAD)?;
        let (rb, mut rows) = if x & 1 == 1 {
            let back = usize::try_from(x >> 1).map_err(|_| "reference")?;
            if back == 0 {
                return Err("reference");
            }
            let k = j.checked_sub(back).ok_or("reference")?;
            let base = &trows[k];
            let ng = r.n(ch::DROPN, base.len())?;
            let (mut gone, mut g) = (vec![false; base.len()], 0u64);
            for q in 0..ng {
                g = if q == 0 {
                    r.v(ch::DROP)?
                } else {
                    let d = r.v(ch::DROP)?;
                    if d == 0 {
                        return Err("dropped row");
                    }
                    g.checked_add(d).ok_or("row")?
                };
                *gone.get_mut(usize::try_from(g).map_err(|_| "row")?).ok_or("row")? = true
            }
            let mut rows: Vec<(u64, usize, u8)> =
                base.iter().zip(&gone).filter(|&(_, &d)| !d).map(|(x, _)| *x).collect();
            rows.extend(lit(r, 1 << 12)?);
            (tpls[k].rb, rows)
        } else {
            let rb = u8::try_from(x >> 1).map_err(|_| "rb")?;
            if !(rb as usize == RB || rb as usize == RB_DATA) {
                return Err("rb");
            }
            (rb, lit(r, 4 << rb)?)
        };
        budget = budget
            .checked_sub(rows.len() + rows.iter().map(|x| pd[x.1].len()).sum::<usize>())
            .ok_or("too large")?;
        if x & 1 == 1 {
            rows.sort()
        }
        if rows.windows(2).any(|w| w[0].0 >= w[1].0) {
            return Err("row key");
        }
        let ents = tpl_entries(rb, &rows, &pd)?;
        nents += ents.len();
        if nents > MAX_ENTRIES {
            return Err("too many template entries");
        }
        tpls.push(Template { rb, ents });
        trows.push(rows);
    }
    // Sets of tables: each non-empty and strictly increasing.
    let ns = r.n(ch::SETN, CAP)?;
    let mut sets: Vec<Vec<u32>> = Vec::with_capacity(ns.min(1 << 16));
    for _ in 0..ns {
        let n = r.n(ch::SETN, nty)?;
        if n == 0 {
            return Err("type set");
        }
        let mut s: Vec<u32> = Vec::with_capacity(n);
        for i in 0..n {
            let d = r.v(ch::SETT)?;
            if i > 0 && d == 0 {
                return Err("type set");
            }
            let t = if i == 0 { d } else { d.saturating_add(s[i - 1] as u64) };
            if t >= nty as u64 {
                return Err("type set");
            }
            s.push(t as u32)
        }
        sets.push(s);
    }
    // Terms by template.
    let uz = |v: u64| (v >> 1) as i64 ^ -((v & 1) as i64);
    let add = |a: i64, b: i64| a.checked_add(b).ok_or("run");
    let (mut r0, mut off) = (0i64, 0i64);
    let mut mtf: Vec<(u64, u64, u64)> = Vec::new();
    let mut mtf2: Vec<(u64, u64, u64)> = Vec::new();
    let get = |r: &mut dyn Source,
               l: &mut Vec<(u64, u64, u64)>,
               c: u8,
               cv: u8|
     -> Result<(u64, u64, u64), &'static str> {
        let i = r.u(c)?;
        if i < MTF {
            let x = *l.get(i).ok_or("record")?;
            l.remove(i);
            l.insert(0, x);
            Ok(x)
        } else if i == MTF {
            let x = (r.v(cv)?, r.v(cv + 1)?, r.v(cv + 2)?);
            l.insert(0, x);
            l.truncate(MTF);
            Ok(x)
        } else {
            Err("record")
        }
    };
    let mut by_ty: Vec<Vec<Term>> = vec![Vec::new(); nty];
    let (mut pairs, mut nterms) = (0u64, 0usize);
    for j in 0..nt {
        let nb = r.n(ch::NBLK, ns)?;
        let mut prev: Vec<Run> = Vec::new();
        for _ in 0..nb {
            let id = r.u(ch::SETID)?;
            // Borrowed, not cloned: a clone of a set of up to 2^16 tables for every block would be work that
            // no budget charges.
            let set = sets.get(id).ok_or("type set index")?;
            let n = r.n(ch::NRUN, CAP)?;
            // The encoder never writes an empty block. Refusing one keeps the number of blocks within
            // MAX_TERMS, since every block adds a term.
            if n == 0 {
                return Err("empty block");
            }
            let mut runs: Vec<Run> = Vec::with_capacity(n.min(1 << 16));
            for k in 0..n {
                let h = r.v(ch::THDR)?;
                if h > 15 || h & 7 > 4 {
                    return Err("term header");
                }
                let kind = h & 7;
                let (rr, c0, len) = if let Some(q) = prev.get(k) {
                    let t = get(r, &mut mtf, ch::MTF, ch::TRI)?;
                    (add(q.r0 as i64, uz(t.0))?, add(q.c0 as i64, uz(t.1))?, add(q.len as i64, uz(t.2))?)
                } else {
                    let t = get(r, &mut mtf2, ch::MTF2, ch::REC)?;
                    let rr = add(r0, uz(t.0))?;
                    (rr, add(add(rr, off)?, uz(t.1))?, i64::try_from(t.2).map_err(|_| "run")?)
                };
                let (sr, sc) = match kind {
                    0 => (0, 0),
                    1 => (1, 1),
                    2 => (1, 0),
                    3 => (0, 1),
                    _ => (
                        u32::try_from(r.v(ch::STR)?).map_err(|_| "run")?,
                        u32::try_from(r.v(ch::STR)?).map_err(|_| "run")?,
                    ),
                };
                if (kind == 0) != (len == 1) || len < 1 || rr < 0 || c0 < 0 {
                    return Err("run");
                }
                let run = Run {
                    r0: u32::try_from(rr).map_err(|_| "run")?,
                    sr,
                    c0: u32::try_from(c0).map_err(|_| "run")?,
                    sc,
                    len: u32::try_from(len).map_err(|_| "run")?,
                };
                if run.len > 1 && sr == 0 && sc == 0 {
                    return Err("run");
                }
                let coef = if h & 8 != 0 {
                    let i = r.u(ch::COEF)?;
                    if i == 0 {
                        return Err("coefficient");
                    }
                    co(i)?
                } else {
                    E::ONE
                };
                // The run must lie inside every table of the set before anything is built from it.
                for &ty in set {
                    let d = dims[ty as usize];
                    if tpls[j].rb as usize != d.rb {
                        return Err("run");
                    }
                    let last = (
                        run.r0 as u64 + sr as u64 * (run.len as u64 - 1),
                        run.c0 as u64 + sc as u64 * (run.len as u64 - 1),
                    );
                    if last.0 >> (d.m - d.rb) != 0 || last.1 >> (d.mu - CB) != 0 {
                        return Err("run leaves its type");
                    }
                    pairs += run.len as u64;
                    nterms += 1;
                    if pairs > 1 << 30 || nterms > MAX_TERMS {
                        return Err("too many pairs or terms");
                    }
                    by_ty[ty as usize].push(Term { ty, tpl: j as u32, run, coef: coef.0 });
                }
                runs.push(run);
                r0 = rr;
                off = c0 - rr;
            }
            prev = runs;
        }
    }
    // Each table's terms come in template order; a table may get runs of one template from several blocks.
    let mut terms: Vec<Term> = Vec::with_capacity(by_ty.iter().map(|v| v.len()).sum());
    for mut v in by_ty {
        if v.windows(2).any(|w| w[0] > w[1]) {
            v.sort()
        }
        terms.extend(v)
    }
    let t = Terms { st, dims, tpls, terms };
    t.check_form().map_err(|_| "form")?;
    Ok(t)
}
