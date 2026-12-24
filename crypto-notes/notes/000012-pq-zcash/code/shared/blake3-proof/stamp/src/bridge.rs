/// Tail of the bridge circuit: the accumulator is moved to a public point by short seeds instead of being published.
#[derive(Clone, Default)] pub struct Star { pub kr: Vec<usize>, pub kb: Vec<usize>, pub g: u32, pub lam: u32,
    /// outputs: public values (key, root, seeds), the two tables of the last check and its value
    pub pubs: Vec<Fv>, pub ew: Vec<Fv>, pub es: Vec<(usize, Fv)>, pub y: Fv,
    /// test hooks, off when cheat = 0: bit 0 keeps a false claim consistent, and bit 1 takes the tables from the registry at address alt
    pub cheat: usize, pub alt: usize }
pub fn used(r: &Registry, s: usize) -> bool { s < 3 || r.c[s / NS].as_ref().is_some_and(|c| c.rep[s % NS].ent.len() + c.top[s % NS].ent.len() > 0) }
pub fn seed_point(p: F, k: usize) -> Vec<F> { (0..k).map(|i| p.frob(i)).collect() }
/// f(acc, column, local, value) over the entries of M(s, pr; .), one accumulator per selector; also the low row factors
fn scan<A: Send>(r: &Registry, ib: usize, pr: &[F], new: impl Fn(usize, &[F]) -> A + Sync, f: impl Fn(&mut A, u32, bool, F) + Sync) -> Vec<(usize, A)> { let one = F::ONE; let er = eq_table(pr, one); let hi = pr[14..].iter().fold(one, |s, x| s * (one + *x));
    let mg: Vec<_> = (0..6).map(|kb| (eq_table(&pr[kb..], one), eq_table(&pr[..kb], one))).collect();
    (0..NS << ib).into_par_iter().filter(|s| used(r, *s)).map(|s| { if s < 3 { let mut o = new(s, &mg[0].1); let mut cf = [F::ZERO; 3]; cf[s] = one; for (i, e) in left_mul(cf, &eq_table(&pr[8..14], hi), &eq_table(&pr[..8], one)).iter().enumerate() { f(&mut o, i as u32, false, *e); } (s, o) }
        else { let ci = r.c[s / NS].as_ref().unwrap(); let mut o = new(s, &mg[ci.kb].1); left(ci, s % NS, one, &er, &mg[ci.kb].0, |v, loc, u| f(&mut o, v, loc, u)); (s, o) } }).collect() }
/// T[s][j] = M~(s, pr; br, j) for the used selectors
pub fn table(r: &Registry, ib: usize, pr: &[F], br: &[F]) -> Vec<(usize, Vec<F>)> { let eh: Vec<Vec<F>> = (0..6).map(|kb| eq_table(&br[kb..], dot(&eq_table(&br[..kb], F::ONE), &eq_table(&pr[..kb], F::ONE)))).collect();
    scan(r, ib, pr, |_, rl| (rl.len().trailing_zeros() as usize, vec![Wide::zero(); 256]), |o, v, loc, u| { let k = if loc { o.0 } else { 0 }; o.1[v as usize & 255].acc(u.wide(&eh[k][v as usize >> 8 >> k])) }).into_iter().map(|(s, o)| (s, o.1.iter().map(|x| x.red()).collect())).collect() }
fn star(c: &mut Cx, reg: &Registry, live: bool, dm: Dims, tr: &mut Tr, acc: &[Kv], s: &mut Star) { let reg = if s.cheat > 1 { unsafe { &*(s.alt as *const Registry) } } else { reg }; let Dims { ng, ib, nb, nl } = dm; assert!(nl == 0, "the bridge takes a registry without regions"); let a: Vec<Fv> = acc.chunks(3).map(Fv::pack).collect(); let one = F::ONE;
    assert!(s.kr.iter().sum::<usize>() == ng && s.kb.iter().sum::<usize>() == nb); let (wr, sr) = (&a[ng + nb..ng + nb + 8], &a[ng + nb + 8..dm.len() - 1]); let mut y = a[dm.len() - 1].clone();
    let (ew, es) = (eq_table(&vals(wr), one), eq_table(&vals(sr), one)); let mut pt: Vec<F> = vec![];
    for (ph, ks) in [s.kr.clone(), s.kb.clone()].iter().enumerate() { let mut r = if ph == 0 { &a[..ng] } else { &a[ng..ng + nb] }; let mut n = vec![F::ZERO; 1 << r.len()];
        if live && ph == 0 { for (id, v) in rights(reg, ib, &ew, &eq_table(&vals(&a[ng..ng + nb]), one)) { v.expand(&es[NS * id..], &mut n); } }
        if live && ph == 1 { for (_, o) in scan(reg, ib, &pt, |s, rl| (ew.iter().map(|e| *e * es[s]).collect::<Vec<F>>(), rl.to_vec(), vec![]), |o, v, loc, u| o.2.push((v >> 8, loc, u * o.0[v as usize & 255]))) {
            let mut nl = vec![F::ZERO; n.len() / o.1.len()]; for (b, loc, u) in o.2 { if loc { nl[b as usize / o.1.len()] += u } else { n[b as usize] += u } }
            if o.1.len() > 1 { for (x, u) in n.chunks_mut(o.1.len()).zip(nl) { if !u.is_zero() { for (a, e) in x.iter_mut().zip(&o.1) { *a += u * *e; } } } } } }
        for &k in ks { let e = eq_table(&vals(&r[k..]), one); let mut t: Vec<F> = (0..1 << k).into_par_iter().map(|u| { let mut s = Wide::zero(); for (h, x) in e.iter().enumerate() { s.acc(x.wide(&n[u + (h << k)])); } s.red() }).collect();
            if s.cheat & 1 == 1 { let q = eq_table(&vals(&r[..k]), one); let d = dot(&t, &q) + y.v; t[0] += d * q[0].inv(); } // tests: keep a false claim consistent
            let t: Vec<Fv> = tr.fresh(c, &t.iter().flat_map(|x| x.0).collect::<Vec<_>>()).chunks(3).map(Fv::pack).collect(); let u = mle(c, &t, &r[..k]); chk(c, "star.table", |c| c.eq(&u, &y));
            let nonce = if live { grind(tr.next_tweak(), &base::val(&tr.st), &[0x243f6a8885a308d3, 0, 0, 0, 0, 0, 0, 0], s.g).unwrap() } else { 0 }; let pi = c.ck(0x243f6a8885a308d3); tr.step(c, (0..8).map(|i| if i == 7 { In::New(nonce) } else if i == 0 { In::Wire(&pi) } else { In::Zero }).collect());
            let top = base::andc(c, &tr.st[2], (1 << (s.lam + k as u32 - 128)) - 1); let p = Fv::pack(&[tr.st[0].clone(), tr.st[1].clone(), top]); s.pubs.push(p.clone());
            let mut q = vec![p]; for i in 1..k { let x = c.mul(&q[i - 1], &q[i - 1]); q.push(x); } y = mle(c, &t, &q); for x in vals(&q) { n = fold1(&n, x); pt.push(x); } r = &r[k..]; } }
    let words = reg.c[..1 << ib].iter().flatten().map(|c| c.sh.words()).max().unwrap(); s.ew = eq_tab(c, wr, words); let e32 = eq_tab(c, &sr[..5], NS);
    for id in 0..1 << ib { if (0..NS).any(|j| used(reg, id * NS + j)) { let e = eq_at(c, &sr[5..], id); for j in 0..NS { if used(reg, id * NS + j) { let x = c.mul(&e, &e32[j]); s.es.push((id * NS + j, x)); } } } } s.y = y; }
