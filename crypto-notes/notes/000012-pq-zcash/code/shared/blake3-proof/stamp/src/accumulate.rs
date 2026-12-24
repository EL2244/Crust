enum Row { Eq(Vec<Fv>), Skip(Vec<Fv>, Fv, Fv) }
/// Two: a point on (slot, join bit) over the block matrices and one circuit
enum Sel { Two(Vec<Fv>, Vec<Fv>, usize), Eq(Vec<Fv>), Tab(Vec<Fv>, Vec<Fv>) }
/// weights on the 12 lane variables: the point 0, a point, or (Lagrange at z) x (a point) with the region number and the verifier's tables
enum Lane { X(Vec<Fv>), Zero, Eq(Vec<Fv>), Reg(Vec<Fv>, usize, Vec<F>, Vec<F>) }
fn hi(p: &[F]) -> F { p.iter().fold(F::ONE, |s, x| s * (F::ONE + *x)) }
/// region k sits in slots 4k + 4.. of id 0: coefficients, row point and column point of a claim at a full point
fn rpt(q: &Region, es: &[F], row: &[F], word: &[F], blk: &[F]) -> ([F; 3], Vec<F>, Vec<F>) { let h = hi(&row[8 + q.s..]) * hi(&blk[q.s..]); ([es[0] * h, es[1] * h, es[2] * h], row[..8 + q.s].to_vec(), [word, &blk[..q.s]].concat()) }
struct Cl { lane: Lane, row: Row, sel: Sel, blk: Vec<Fv>, word: Vec<Fv>, v: Fv, mv: Vec<(usize, Mv)>, copy: usize }
fn pad(mut v: Vec<F>, n: usize) -> Vec<F> { v.resize(1 << n, F::ZERO); v }
fn rights(r: &Registry, ib: usize, ej: &[F], eb: &[F]) -> Vec<(usize, Mv)> {
    if !r.packed.is_empty() { assert!(ib == 8); let t = prover::packed::Columns::new(r.packed.iter().map(|p| &p.1), ej, eb); return rayon::iter::once((0, Mv::block(ej, eb))).chain(r.packed.par_iter().map(|(i, p)| (*i, t.glue(p)))).collect(); }
    (0..1usize << ib).into_par_iter().filter_map(|id| Some((id, if id == 0 { Mv::block(ej, eb) } else { Mv::glue(r.c[id].as_ref()?, ej, eb) }))).collect() }
pub fn decide(r: &Registry, d: Dims, acc: &[u64]) -> bool { let a: Vec<F> = acc.chunks(3).map(|c| F([c[0], c[1], c[2]])).collect(); let (ng, nb, (l, a)) = (d.ng, d.nb, a.split_at(d.nl));
    let e = |s: usize, n: usize| eq_table(&a[s..s + n], F::ONE); let (er, es) = (e(0, d.ngm()), e(ng + nb + 8, 5 + d.ib));
    let v = rights(r, d.ib, &e(ng + nb, 8), &e(ng, nb)).iter().fold(F::ZERO, |s, (i, v)| s + v.dot(&es[NS * i..], &er)) * hi(l) * hi(&a[d.ngm()..ng]);
    r.regs.iter().enumerate().fold(v, |s, (k, q)| { let (c, x, y) = rpt(q, &es[4 * k + 4..], &a[..ng], &a[ng + nb..ng + nb + 8], &a[ng..ng + nb]); s + dot(&q.pl.lanes(&q.pl.back(c, &x), &x, &y), &eq_table(l, F::ONE)) + q.x.as_ref().map_or(F::ZERO, |t| dot(&t.lanes(es[4 * k + 7] * hi(&a[t.e() + 2..ng]), a, &e(ng + nb, 8), &e(ng, nb)), &eq_table(l, F::ONE))) }) == a[a.len() - 1] }
fn rounds(c: &mut Cx, tr: &mut Tr, t: &mut Fv, ps: &mut Vec<(Vec<F>, Vec<F>)>, n: usize, out: &mut Vec<Kv>) -> Vec<Fv> {
    (0..n).map(|_| { let m = ps.par_iter().map(|p| sc_msg(&p.0, &p.1)).reduce(|| [F::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]]);
        let r = if tr.pd.p.is_empty() { round(c, tr, &mut Rd { p: &[m[0].0, m[1].0].concat(), i: 0 }, t) } else { let o = tr.pd.sent.len(); let p = [tr.pd.p[o].clone(), tr.pd.p[o + 1].clone()];
            let s: [F; 2] = std::array::from_fn(|i| *tr.pd.replay.get(o + i).unwrap_or(&(m[i] + p[i].v))); let e = tr.elems(c, &mut Rd { p: &[s[0].0, s[1].0].concat(), i: 0 }, 2); let (e0, e2) = (e[0].add(&p[0]), e[1].add(&p[1]));
            let r = tr.chal(); let u = c.mul_add(&r, &e2, &t.add(&e2)); *t = c.mul_add(&r, &u, &e0); tr.pd.sent.extend(s); tr.pd.real.extend(m); r }; out.extend_from_slice(&tr.st[..3]);
        ps.par_iter_mut().for_each(|p| { p.0 = fold1(&p.0, r.v); p.1 = fold1(&p.1, r.v); }); r }).collect() }
fn eq_pad(c: &mut Cx, a: &[Fv], r: &[Fv]) -> Vec<Fv> { r.iter().enumerate().map(|(i, x)| c.not(&if i < a.len() { x.add(&a[i]) } else { x.clone() })).collect() }
fn accumulate(c: &mut Cx, reg: Option<&Registry>, dm: Dims, tr: &mut Tr, cl: &[Cl]) -> Vec<Kv> {
    let (Dims { ng, ib, nb, nl }, ngm) = (dm, dm.ngm()); let mu = powers(c, &tr.chal(), cl.len() - 1); let mut t = c.dot(cl.iter().map(|x| &x.v).zip(&mu), &Fv::default());
    let mut out = vec![]; let one = F::ONE; let cn = if reg.is_some() { cl } else { &cl[..0] }; let tab = |r: &[Fv]| eq_table(&vals(r), one);
    let tb: Vec<_> = cn.par_iter().map(|x| (match &x.sel { Sel::Two(p, _, id) => { let (e, mut o) = (tab(p), vec![F::ZERO; NS * (id + 1)]); o[..4].copy_from_slice(&e[..4]); o[NS * id..].copy_from_slice(&e[NS..]); o } Sel::Eq(p) => tab(p), Sel::Tab(s, id) => tab(id).iter().flat_map(|i| pad(vals(s), 5).into_iter().map(move |y| y * *i)).collect() }, tab(&x.blk), tab(&x.word))).collect();
    let mut ps: Vec<_> = (0..cn.len()).into_par_iter().map(|i| { let x = &tb[i]; let own; let r = if let Sel::Eq(p) = &cn[i].sel { own = rights(reg.unwrap(), p.len() - 5, &x.2, &x.1); &own } else if let Sel::Two(_, _, id) = &cn[i].sel { own = vec![(0, Mv::block(&x.2, &x.1)), (*id, Mv::glue(reg.unwrap().c[*id].as_ref().unwrap(), &x.2, &x.1))]; &own } else { &cn[i].mv };
        let er = match &cn[i].row { Row::Eq(_) if r.is_empty() => vec![], Row::Eq(p) => { let (p, n) = (vals(p), p.len().min(ngm)); eq_table(&p[..n], mu[i].v * hi(&p[n..])) } Row::Skip(p, z, _) => skip_rows(z.v, &vals(p)).iter().map(|e| *e * mu[i].v).collect() };
        let mut n = vec![F::ZERO; er.len()]; for (id, v) in r { v.expand(&x.0[NS * id..], &mut n); } (er, n) }).collect();
    // region parts: (claim, region, coefficients, row point, column point, node weights)
    let (mut rp, regs) = (vec![], reg.map_or(&[][..], |r| &r.regs[..])); let xp: Vec<(usize, usize, F, Vec<F>)> = (0..cn.len() * regs.len()).filter_map(|j| { let (i, k) = (j / regs.len(), j % regs.len()); let (Lane::X(_) | Lane::Eq(_), Row::Eq(p), Some(t)) = (&cn[i].lane, &cn[i].row, &regs[k].x) else { return None };
        let (c, p) = (tb[i].0[4 * k + 7], vals(p)); (!c.is_zero()).then(|| (i, k, c * hi(&p[t.e() + 2..]), p[..t.e() + 2].to_vec())) }).collect(); let xl = |k: usize| regs[k].x.as_ref().unwrap();
    let mut pl: Vec<_> = cn.par_iter().enumerate().filter(|_| nl > 0).map(|(i, x)| { let pt = |k: usize| { let Row::Eq(p) = &x.row else { panic!() }; rpt(&regs[k], &tb[i].0[4 * k + 4..], &vals(p), &vals(&x.word), &vals(&x.blk)) };
        match &x.lane { Lane::X(p) => ((eq_table(&vals(p), mu[i].v), vec![F::ZERO; 4096]), vec![]), Lane::Zero => ((vec![mu[i].v], vec![x.v.v]), vec![]), Lane::Reg(p, k, _, g) => { let Row::Skip(_, z, _) = &cn[i - 2].row else { panic!() }; let l = lagrange(z.v); ((eq_table(&vals(p), mu[i].v).iter().flat_map(|e| l.iter().map(move |y| *y * *e)).collect(), g.clone()), vec![(i, *k, pt(*k), vec![])]) }
            Lane::Eq(p) => { let mut g = vec![F::ZERO; 4096]; g[0] = dot(&ps[i].0, &ps[i].1) * mu[i].v.inv(); let o = (0..regs.len()).map(|k| { let q = pt(k); let a = regs[k].pl.back(q.0, &q.1); for (s, e) in g.iter_mut().zip(regs[k].pl.lanes(&a, &q.1, &q.2)) { *s += e; } (i, k, q, a) }).collect(); ((eq_table(&vals(p), mu[i].v), g), o) } } }).collect::<Vec<_>>().into_iter().map(|x| { rp.extend(x.1); x.0 }).collect();
    for (x, g) in xp.iter().zip(xp.par_iter().map(|x| xl(x.1).lanes(x.2, &x.3, &tb[x.0].2, &tb[x.0].1)).collect::<Vec<_>>()) { for (a, b) in pl[x.0].1.iter_mut().zip(g) { *a += b; } }
    let lr = rounds(c, tr, &mut t, &mut pl, nl, &mut out); let l0 = hi(&vals(&lr)); let ph: Vec<_> = regs.iter().map(|q| q.pl.phi(&tab(&lr[..6]), &tab(&lr[6..]))).collect();
    ps.par_iter_mut().zip(&pl).enumerate().for_each(|(i, (p, l))| { let k = l.0[0] * l0 * mu[i].v.inv(); for e in &mut p.1 { *e = *e * k; } });
    let px: Vec<_> = regs.iter().map(|q| q.x.as_ref().map(|t| t.phi(&tab(&lr[..6]), &tab(&lr[6..])))).collect(); ps.par_extend(xp.par_iter().map(|x| (eq_table(&x.3, x.2 * pl[x.0].0[0]), xl(x.1).right(px[x.1].as_ref().unwrap(), &tb[x.0].2, &tb[x.0].1))));
    let mut rw: Vec<_> = rp.par_iter().map(|(i, k, q, a)| Rows::new(&regs[*k].pl, &ph[*k], q.0, &q.1, &q.2, if let Lane::Reg(_, _, a, _) = &cn[*i].lane { a } else { a }, pl[*i].0[0])).collect(); let mut pr = vec![];
    for b in 0..ng { if b < 6 { let m = rw.iter().fold([F::ZERO; 2], |s, x| { let m = x.msg(); [s[0] + m[0], s[1] + m[1]] }); ps.push((vec![one, F::ZERO], vec![m[0], m[0] + m[1]])); } else if b == 6 { ps.extend(rw.iter_mut().map(|x| x.ps.pop().unwrap())); }
        // a part whose table has ended continues on the rest of its claim's row point
        for (j, p) in ps.iter_mut().enumerate().filter(|p| p.1 .0.len() == 1) { if let Row::Eq(x) = &cn[if j < cn.len() { j } else if j < cn.len() + xp.len() { xp[j - cn.len()].0 } else { rp[j - cn.len() - xp.len()].0 }].row { if b < x.len() { p.0.push(p.0[0] * x[b].v * (one + x[b].v).inv()); } } }
        pr.extend(rounds(c, tr, &mut t, &mut ps, 1, &mut out)); if b < 6 { ps.pop(); rw.par_iter_mut().for_each(|x| x.fold(pr[b].v)); } }
    ps.truncate(cn.len()); for (i, p) in ps.iter_mut().enumerate() { if nl > 0 { let e = if let Row::Eq(x) = &cn[i].row { pr.iter().enumerate().fold(one, |s, (b, r)| s * (one + r.v + x.get(b).map_or(F::ZERO, |x| x.v))) } else { p.0[0] * mu[i].v.inv() }; p.0 = vec![e * pl[i].0[0]]; } }
    // M(selector, pr; .) as entry lists (global, local) and the low row factors of each circuit
    let mut lm: Vec<[Vec<(u32, F)>; 2]> = vec![]; let mut rl = vec![];
    if let Some(r) = reg { let (er, hg, hi) = (tab(&pr[..ngm]), l0 * hi(&vals(&pr[ngm..])), l0 * hi(&vals(&pr[14..]))); let mg: Vec<_> = (0..1 << ib).map(|id| match &r.c[id] { None if id > 0 => (vec![], vec![]), c => marg(&er, c.as_ref().map_or(ngm, |c| c.kb)) }).collect();
        lm = (0..NS << ib).into_par_iter().map(|s| { let mut o = [vec![], vec![]];
            if s < 3 { let mut cf = [F::ZERO; 3]; cf[s] = one; o[0] = left_mul(cf, &eq_table(&vals(&pr[8..14]), hi), &tab(&pr[..8])).iter().enumerate().filter(|e| !e.1.is_zero()).map(|(i, e)| (i as u32, *e)).collect(); }
            else if s < NS { if let (Some(Some(h)), 3) = (px.get((s / 4).wrapping_sub(1)), s % 4) { let t = xl(s / 4 - 1); o[0] = t.leftw(self::hi(&vals(&pr[t.e() + 2..])), &vals(&pr), h); } if let (Some(q), true) = (regs.get((s / 4).wrapping_sub(1)), s % 4 < 3) { let mut cf = [F::ZERO; 3]; cf[s % 4] = self::hi(&vals(&pr[8 + q.s..])); o[0] = q.pl.left(cf, &vals(&pr), &ph[s / 4 - 1]).iter().enumerate().filter(|e| !e.1.is_zero()).map(|(i, e)| (i as u32, *e)).collect(); } }
            else if let Some(ci) = &r.c[s / NS] { left(ci, s % NS, hg, &er, &mg[s / NS].0, |v, loc, u| o[loc as usize].push((v, u))); } o }).collect();
        rl = mg.into_iter().map(|m| m.1).collect();
        ps = tb.par_iter().zip(&ps).map(|(x, p)| { let mut n = vec![Wide::zero(); x.1.len()];
            for (id, es) in x.0.chunks(NS).enumerate() { let mut nl = vec![]; for (s, e) in es.iter().enumerate() { let o = &lm[id * NS + s]; if e.is_zero() || o[0].len() + o[1].len() == 0 { continue; } let ej: Vec<F> = x.2.iter().map(|y| *y * *e).collect();
                    for y in &o[0] { n[y.0 as usize >> 8].acc(y.1.wide(&ej[y.0 as usize & 255])); }
                    if !o[1].is_empty() { let kb = rl[id].len().trailing_zeros(); nl.resize(n.len() >> kb, Wide::zero()); for y in &o[1] { nl[y.0 as usize >> 8 >> kb].acc(y.1.wide(&ej[y.0 as usize & 255])); } } }
                for (o, u) in n.chunks_mut(rl[id].len().max(1)).zip(&nl) { let u = u.red(); for (a, e) in o.iter_mut().zip(&rl[id]) { a.acc(u.wide(e)); } } }
            (x.1.iter().map(|y| *y * p.0[0]).collect(), n.iter().map(|w| w.red()).collect()) }).collect(); }
    let br = rounds(c, tr, &mut t, &mut ps, nb, &mut out); let eb = tab(&br);
    let pm: Vec<Vec<F>> = lm.par_iter().enumerate().map(|(s, o)| { if o[0].len() + o[1].len() == 0 { return vec![]; } let mut w = vec![Wide::zero(); 256]; for y in &o[0] { w[y.0 as usize & 255].acc(y.1.wide(&eb[y.0 as usize >> 8])); }
        if !o[1].is_empty() { let kb = rl[s / NS].len().trailing_zeros() as usize; let eh = eq_table(&vals(&br[kb..]), dot(&tab(&br[..kb]), &rl[s / NS])); for y in &o[1] { w[y.0 as usize & 255].acc(y.1.wide(&eh[y.0 as usize >> 8 >> kb])); } }
        w.iter().map(|x| x.red()).collect() }).collect();
    ps = tb.par_iter().zip(&ps).map(|(x, p)| { let mut n = vec![F::ZERO; 256]; for (e, m) in x.0.iter().zip(&pm) { if !e.is_zero() && !m.is_empty() { for j in 0..256 { n[j] += *e * m[j]; } } } (x.2.iter().map(|y| *y * p.0[0]).collect(), n) }).collect();
    let wr = rounds(c, tr, &mut t, &mut ps, 8, &mut out);
    if reg.is_some() { let mut v = vec![F::ZERO; NS << ib]; for (x, p) in tb.iter().zip(&ps) { for (a, e) in v.iter_mut().zip(&x.0) { *a += *e * p.0[0]; } } let ew = tab(&wr); ps = vec![(v, pm.iter().map(|m| dot(m, &ew)).collect())]; }
    let sr = rounds(c, tr, &mut t, &mut ps, 5 + ib, &mut out); let (e64, e32) = (eq_tab(c, &pr[8..14], 64), eq_tab(c, &sr[..5], NS)); let z = Fv::default();
    let (el, l0, mut l) = (if nl > 0 { eq_tab(c, &lr[..6], 64) } else { vec![] }, { let f = eq_pad(c, &[], &lr); prod(c, &f) }, vec![]);
    let us: Vec<Fv> = cl.iter().map(|x| c.copy(x.copy, |c| { let mut f = match &x.row { Row::Eq(p) => eq_pad(c, p, &pr), Row::Skip(p, y, s6) => { l = (0..64).map(|i| { let d = y.add(&c.cf(F::k(omega(i)))); c.div(s6, &d) }).collect();
                let mut f = eq_pad(c, p, &pr[..8]); f.push(c.dot(l.iter().zip(&e64), &z)); f.extend(eq_pad(c, &[], &pr[14..])); f } };
        match &x.sel { Sel::Two(p, id, _) => { f.extend(eq_pad(c, p, &sr[..2])); let a = [eq_pad(c, &[], &p[2..]), eq_pad(c, &[], &sr[2..])].concat(); let b = [eq_pad(c, &p[2..], &sr[2..5]), vec![p[5].clone()], eq_pad(c, id, &sr[5..])].concat(); let (a, b) = (prod(c, &a), prod(c, &b)); f.push(a.add(&b)); }
            Sel::Eq(p) => f.extend(eq_pad(c, p, &sr)), Sel::Tab(t, id) => { f.push(c.dot(t.iter().zip(&e32), &z)); f.extend(eq_pad(c, id, &sr[5..])); } }
        match &x.lane { Lane::Zero => if nl > 0 { f.push(l0.clone()) }, Lane::Eq(p) | Lane::X(p) => f.extend(eq_pad(c, p, &lr)), Lane::Reg(p, ..) => { f.push(c.dot(l.iter().zip(&el), &z)); f.extend(eq_pad(c, p, &lr[6..])); } } // l: the same child's Lagrange basis
        f.extend(eq_pad(c, &x.blk, &br)); f.extend(eq_pad(c, &x.word, &wr)); prod(c, &f) })).collect();
    let s = c.dot(us.iter().zip(&mu), &z);
    let v = ps.first().map_or(F::ZERO, |p| p.1[0]); tr.pd.real.push(s.v * v + t.v); let vw: Vec<Kv> = (0..3).map(|i| c.word(v.0[i])).collect(); base::chk(c, "agg.acc", |c| c.enforce(&s, &Fv::pack(&vw), &t)); out.extend(vw); out }
