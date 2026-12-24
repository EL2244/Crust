enum Row { Eq(Vec<Fv>), Skip(Vec<Fv>, Fv, Fv) }
enum Sel { Eq(Vec<Fv>), Tab(Vec<Fv>, Vec<Fv>) }
/// blk: a point, or (64 entries) the table itself
struct Cl { row: Row, sel: Sel, blk: Vec<Fv>, word: Vec<Fv>, v: Fv, mv: Vec<(usize, prover::fast::Pv)>, copy: usize }
fn pad(mut v: Vec<F>, n: usize) -> Vec<F> { v.resize(1 << n, F::ZERO); v }
fn rights(r: &Registry, ib: usize, ej: &[F], eb: &[F]) -> Vec<(usize, Mv)> { (0..1usize << ib).into_par_iter().filter_map(|id| Some((id, if id == 0 { Mv::blocks(ej, eb, 3) } else { Mv::glue(r.c[id].as_ref()?, ej, eb) }))).collect() }
pub fn decide(r: &Registry, d: Dims, acc: &[u64]) -> bool { let a: Vec<F> = acc.chunks(3).map(|c| F([c[0], c[1], c[2]])).collect(); let o = d.ng + d.nb;
    prover::fast::Pv::at(&a[..d.ng], &a[o..o + 8], &a[d.ng..o]).all(&r.c, &a[o + 8..o + 13 + d.ib]).val() == a[d.len() - 1] }
/// reference with full tables
pub fn decide_ref(r: &Registry, d: Dims, acc: &[u64]) -> bool { let a: Vec<F> = acc.chunks(3).map(|c| F([c[0], c[1], c[2]])).collect(); let (ng, nb) = (d.ng, d.nb);
    let e = |s: usize, n: usize| eq_table(&a[s..s + n], F::ONE); let (er, es) = (e(0, ng), e(ng + nb + 8, 5 + d.ib));
    rights(r, d.ib, &e(ng + nb, 8), &e(ng, nb)).iter().fold(F::ZERO, |s, (i, v)| s + v.dot(&es[NS * i..], &er)) == a[d.len() - 1] }
fn rounds(c: &mut Cx, tr: &mut Tr, t: &mut Fv, ps: &mut Vec<(Vec<F>, Vec<F>)>, n: usize, out: &mut Vec<Kv>) -> Vec<Fv> {
    (0..n).map(|_| { let m = ps.par_iter().map(|p| sc_msg(&p.0, &p.1)).reduce(|| [F::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]]);
        let r = round(c, tr, &mut Rd { p: &[m[0].0, m[1].0].concat(), i: 0 }, t); out.extend_from_slice(&tr.st[..3]);
        ps.par_iter_mut().for_each(|p| { p.0 = fold1(&p.0, r.v); p.1 = fold1(&p.1, r.v); }); r }).collect() }
fn eq_pad(c: &mut Cx, a: &[Fv], r: &[Fv]) -> Vec<Fv> { r.iter().enumerate().map(|(i, x)| c.not(&if i < a.len() { x.add(&a[i]) } else { x.clone() })).collect() }
fn accumulate(c: &mut Cx, reg: Option<&Registry>, dm: Dims, tr: &mut Tr, cl: &[Cl]) -> Vec<Kv> {
    let Dims { ng, ib, nb } = dm; let mu = powers(c, &tr.chal(), cl.len() - 1); let mut t = c.dot(cl.iter().map(|x| &x.v).zip(&mu), &Fv::default());
    // structured prover unless a claim's selector bits name another circuit than the one it was computed on (attack tests)
    let ok = cl.iter().all(|x| match &x.sel { Sel::Tab(_, id) => id.iter().enumerate().all(|(b, e)| e.v == F::k((x.mv[0].0 >> b & 1) as u64)) && x.mv[0].0 >> id.len() == 0, _ => true });
    let mut out = vec![]; let (pr, br, wr, sr, v) = match reg { Some(r) if ok => { let own: Vec<_> = cl.par_iter().map(|x| match (&x.row, &x.sel) { (Row::Eq(p), Sel::Eq(s)) => Some(prover::fast::Pv::at(&vals(p), &vals(&x.word), &vals(&x.blk)).all(&r.c, &vals(s))), _ => None }).collect();
            let mut p = vec![]; let v = prover::fast::accumulate(&r.c, (ng, ib, nb), &cl.iter().zip(&own).map(|(x, o)| o.as_ref().unwrap_or_else(|| &x.mv[0].1)).collect::<Vec<_>>(), &vals(&mu),
                |m| { let r = round(c, tr, &mut Rd { p: &[m[0].0, m[1].0].concat(), i: 0 }, &mut t); out.extend_from_slice(&tr.st[..3]); p.push(r); p[p.len() - 1].v });
            let (s, w, b) = (p.split_off(ng + nb + 8), p.split_off(ng + nb), p.split_off(ng)); (p, b, w, s, v) }
        _ => { let one = F::ONE; let cn = if reg.is_some() { cl } else { &cl[..0] }; let tab = |r: &[Fv]| eq_table(&vals(r), one);
    let tb: Vec<_> = cn.par_iter().map(|x| (match &x.sel { Sel::Eq(p) => tab(p), Sel::Tab(s, id) => tab(id).iter().flat_map(|i| pad(vals(s), 5).into_iter().map(move |y| y * *i)).collect() }, if x.blk.len() == 64 { vals(&x.blk) } else { tab(&x.blk) }, tab(&x.word))).collect();
    let mut ps: Vec<_> = (0..cn.len()).into_par_iter().map(|i| { let x = &tb[i]; let own; let r = if let Sel::Eq(p) = &cn[i].sel { own = rights(reg.unwrap(), p.len() - 5, &x.2, &x.1); &own } else { let id = cn[i].mv[0].0; own = vec![(id, if id == 0 { Mv::blocks(&x.2, &x.1, 3) } else { Mv::glue(reg.unwrap().c[id].as_ref().unwrap(), &x.2, &x.1) })]; &own };
        let er = match &cn[i].row { Row::Eq(p) => eq_table(&vals(p), mu[i].v), Row::Skip(p, z, _) => skip_rows(z.v, &vals(p)).iter().map(|e| *e * mu[i].v).collect() };
        let mut n = vec![F::ZERO; er.len()]; for (id, v) in r { v.expand(&x.0[NS * id..], &mut n); } (er, n) }).collect();
    let pr = rounds(c, tr, &mut t, &mut ps, ng, &mut out);
    // M(selector, pr; .) as entry lists (global, local) and the low row factors of each circuit
    let mut lm: Vec<[Vec<(u32, F)>; 2]> = vec![]; let mut rl = vec![];
    if let Some(r) = reg { let er = tab(&pr); let hi = pr[14..].iter().fold(one, |s, x| s * (one + x.v)); let mg: Vec<_> = (0..1 << ib).map(|id| marg(&er, r.c[id].as_ref().map_or(ng, |c| c.kb))).collect();
        lm = (0..NS << ib).into_par_iter().map(|s| { let mut o = [vec![], vec![]];
            if s < 6 { let mut cf = [F::ZERO; 3]; cf[s % 3] = one; o[0] = prover::fast::KINDS[s / 3].1(cf, &eq_table(&vals(&pr[8..14]), hi), &tab(&pr[..8])).iter().enumerate().filter(|e| !e.1.is_zero()).map(|(i, e)| (i as u32, *e)).collect(); }
            else if let Some(ci) = &r.c[s / NS] { left(ci, s % NS, one, &er, &mg[s / NS].0, |v, loc, u| o[loc as usize].push((v, u))); } o }).collect();
        rl = mg.into_iter().map(|m| m.1).collect();
        ps = tb.par_iter().zip(&ps).map(|(x, p)| { let mut n = vec![Wide::zero(); x.1.len()];
            for (id, es) in x.0.chunks(NS).enumerate() { let mut nl = vec![]; for (s, e) in es.iter().enumerate() { let o = &lm[id * NS + s]; if e.is_zero() || o[0].len() + o[1].len() == 0 { continue; } let ej: Vec<F> = x.2.iter().map(|y| *y * *e).collect();
                    for y in &o[0] { n[y.0 as usize >> 8].acc(y.1.wide(&ej[y.0 as usize & 255])); }
                    if !o[1].is_empty() { let kb = rl[id].len().trailing_zeros(); nl.resize(n.len() >> kb, Wide::zero()); for y in &o[1] { nl[y.0 as usize >> 8 >> kb].acc(y.1.wide(&ej[y.0 as usize & 255])); } } }
                for (o, u) in n.chunks_mut(rl[id].len()).zip(&nl) { let u = u.red(); for (a, e) in o.iter_mut().zip(&rl[id]) { a.acc(u.wide(e)); } } }
            (x.1.iter().map(|y| *y * p.0[0]).collect(), n.iter().map(|w| w.red()).collect()) }).collect(); }
    let br = rounds(c, tr, &mut t, &mut ps, nb, &mut out); let eb = tab(&br);
    let pm: Vec<Vec<F>> = lm.par_iter().enumerate().map(|(s, o)| { let mut w = vec![Wide::zero(); 256]; for y in &o[0] { w[y.0 as usize & 255].acc(y.1.wide(&eb[y.0 as usize >> 8])); }
        if !o[1].is_empty() { let kb = rl[s / NS].len().trailing_zeros() as usize; let eh = eq_table(&vals(&br[kb..]), dot(&tab(&br[..kb]), &rl[s / NS])); for y in &o[1] { w[y.0 as usize & 255].acc(y.1.wide(&eh[y.0 as usize >> 8 >> kb])); } }
        w.iter().map(|x| x.red()).collect() }).collect();
    ps = tb.par_iter().zip(&ps).map(|(x, p)| { let mut n = vec![F::ZERO; 256]; for (e, m) in x.0.iter().zip(&pm) { if !e.is_zero() { for j in 0..256 { n[j] += *e * m[j]; } } } (x.2.iter().map(|y| *y * p.0[0]).collect(), n) }).collect();
    let wr = rounds(c, tr, &mut t, &mut ps, 8, &mut out);
    if reg.is_some() { let mut v = vec![F::ZERO; NS << ib]; for (x, p) in tb.iter().zip(&ps) { for (a, e) in v.iter_mut().zip(&x.0) { *a += *e * p.0[0]; } } let ew = tab(&wr); ps = vec![(v, pm.iter().map(|m| dot(m, &ew)).collect())]; }
    let sr = rounds(c, tr, &mut t, &mut ps, 5 + ib, &mut out); (pr, br, wr, sr, ps.first().map_or(F::ZERO, |p| p.1[0])) } };
    let (e64, e32) = (eq_tab(c, &pr[8..14], 64), eq_tab(c, &sr[..5], NS)); let (z, b64) = (Fv::default(), eq_tab(c, &br[..6], 64));
    let us: Vec<Fv> = cl.iter().map(|x| c.copy(x.copy, |c| { let mut f = match &x.row { Row::Eq(p) => eq_pad(c, p, &pr), Row::Skip(p, y, s6) => { let l: Vec<Fv> = (0..64).map(|i| { let d = y.add(&c.cf(F::k(omega(i)))); c.div_by(s6, &d, if s6.v.is_zero() { F::ZERO } else { x.mv[0].1.uh[i as usize] }) }).collect();
                let mut f = eq_pad(c, p, &pr[..8]); f.push(c.dot(l.iter().zip(&e64), &z)); f.extend(eq_pad(c, &[], &pr[14..])); f } };
        match &x.sel { Sel::Eq(p) => f.extend(eq_pad(c, p, &sr)), Sel::Tab(t, id) => { f.push(c.dot(t.iter().zip(&e32), &z)); f.extend(eq_pad(c, id, &sr[5..])); } }
        if x.blk.len() == 64 { f.push(c.dot(x.blk.iter().zip(&b64), &z)); f.extend(eq_pad(c, &[], &br[6..])); } else { f.extend(eq_pad(c, &x.blk, &br)); } f.extend(eq_pad(c, &x.word, &wr)); prod(c, &f) })).collect();
    let s = c.dot(us.iter().zip(&mu), &z);
    let vw: Vec<Kv> = (0..3).map(|i| c.word(v.0[i])).collect(); base::chk(c, "agg.acc", |c| c.enforce(&s, &Fv::pack(&vw), &t)); out.extend(vw); out }
