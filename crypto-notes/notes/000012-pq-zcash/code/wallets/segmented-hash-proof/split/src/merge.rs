//! A merge proof over split wallet proofs, as in Section F of the page on the BLAKE3 wallet proof. The halves have the ids 2 and 3 in the registry, and the merge circuit the id 4.
//! The accumulation follows prover::recursion, whose outer verifier checks the result. The one change is the selector of a child's second claim, which covers both halves.
use crate::verify::{key2, verify_in, Claims, SHIFT}; use prover::{block::*, circuit::*, field::*, hash::*, prove::*, recursion::*, verify::*}; use rayon::prelude::*;
const ID: usize = 4; const IB: usize = 2;
fn rounds(c: &mut Cx, tr: &mut Tr, t: &mut Fv, ps: &mut Vec<(Vec<F>, Vec<F>)>, n: usize, out: &mut Vec<Kv>) -> Vec<Fv> {
    (0..n).map(|_| { let m = ps.par_iter().map(|p| sc_msg(&p.0, &p.1)).reduce(|| [F::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]]);
        let r = round(c, tr, &mut Rd { p: &[m[0].0, m[1].0].concat(), i: 0 }, t); out.extend_from_slice(&tr.st[..3]);
        ps.par_iter_mut().for_each(|p| { p.0 = fold1(&p.0, r.v); p.1 = fold1(&p.1, r.v); }); r }).collect() }
fn eq_pad(c: &mut Cx, a: &[Fv], r: &[Fv]) -> Vec<Fv> { r.iter().enumerate().map(|(i, x)| c.not(&if i < a.len() { x.add(&a[i]) } else { x.clone() })).collect() }
/// Weights of claim j (0: v1, 1: v2) on the pairs (id, slot).
fn selector(k: &Claims, j: usize) -> Vec<F> { let mut s = vec![F::ZERO; NS << IB]; if j == 0 { s[..3].copy_from_slice(&[k.alpha[0].v, k.alpha[1].v, F::ONE]); return s; }
    for h in 0..2 { for i in 0..NS { s[NS * (2 + h) + i] = k.w[h].v * if i == S_PORT { k.port.v } else { k.hb[h].v * k.coef[i].v }; } } s }
/// One sumcheck over rows, blocks, words and selectors; claim 2i + j is claim j of child i. Returns the point and the value.
fn accumulate(c: &mut Cx, ci: Option<&[Circuit; 2]>, dm: Dims, tr: &mut Tr, ks: &[Claims]) -> Vec<Kv> {
    let n = 2 * ks.len(); let col = |i: usize| if i % 2 == 0 { &ks[i / 2].rl } else { &ks[i / 2].rw }; let (one, z) = (F::ONE, Fv::default());
    let v: Vec<Fv> = ks.iter().flat_map(|k| [Fv::pack(&k.v1), Fv::pack(&k.v2)]).collect(); let mu = powers(c, &tr.chal(), n - 1); let mut t = c.dot(v.iter().zip(&mu), &z);
    let mut out = vec![]; let live = if ci.is_some() { n } else { 0 }; let tab = |r: &[Fv]| eq_table(&vals(r), one);
    let tb: Vec<_> = (0..live).into_par_iter().map(|i| (selector(&ks[i / 2], i % 2), tab(&col(i)[8..]), tab(&col(i)[..8]))).collect();
    let mut ps: Vec<_> = (0..live).into_par_iter().map(|i| { let k = &ks[i / 2]; let er: Vec<F> = if i % 2 == 0 { skip_rows(k.z.v, &vals(&k.xw)).iter().map(|e| *e * mu[i].v).collect() } else { eq_table(&vals(&k.xg), mu[i].v) };
        let mut m = vec![F::ZERO; er.len()]; if i % 2 == 0 { k.mv[0].expand(&tb[i].0, &mut m); } else { for h in 0..2 { k.mv[1 + h].expand(&tb[i].0[NS * (2 + h)..], &mut m); } } (er, m) }).collect();
    let pr = rounds(c, tr, &mut t, &mut ps, dm.ng, &mut out); let mut lm: Vec<Vec<(u32, F)>> = vec![];
    if let Some(ci) = ci { let er = tab(&pr); let hi = pr[14..].iter().fold(one, |s, x| s * (one + x.v));
        lm = (0..NS << IB).into_par_iter().map(|s| { let mut o = vec![];
            if s < 3 { let mut cf = [F::ZERO; 3]; cf[s] = one; o = left_mul(cf, &eq_table(&vals(&pr[8..14]), hi), &tab(&pr[..8])).iter().enumerate().filter(|e| !e.1.is_zero()).map(|(i, e)| (i as u32, *e)).collect(); }
            else if s >= 2 * NS { left(&ci[s / NS - 2], s % NS, one, &er, &[], |v, _, u| o.push((v, u))); } o }).collect();
        ps = tb.par_iter().zip(&ps).map(|(x, p)| { let mut m = vec![Wide::zero(); x.1.len()];
            for (e, o) in x.0.iter().zip(&lm) { if e.is_zero() || o.is_empty() { continue; } let ej: Vec<F> = x.2.iter().map(|y| *y * *e).collect(); for y in o { m[y.0 as usize >> 8].acc(y.1.wide(&ej[y.0 as usize & 255])); } }
            (x.1.iter().map(|y| *y * p.0[0]).collect(), m.iter().map(|w| w.red()).collect()) }).collect(); }
    let br = rounds(c, tr, &mut t, &mut ps, dm.nb, &mut out); let eb = tab(&br);
    let pm: Vec<Vec<F>> = lm.par_iter().map(|o| { let mut w = vec![Wide::zero(); 256]; for y in o { w[y.0 as usize & 255].acc(y.1.wide(&eb[y.0 as usize >> 8])); } w.iter().map(|x| x.red()).collect() }).collect();
    ps = tb.par_iter().zip(&ps).map(|(x, p)| { let mut m = vec![F::ZERO; 256]; for (e, q) in x.0.iter().zip(&pm) { if !e.is_zero() { for j in 0..256 { m[j] += *e * q[j]; } } } (x.2.iter().map(|y| *y * p.0[0]).collect(), m) }).collect();
    let wr = rounds(c, tr, &mut t, &mut ps, 8, &mut out);
    if live > 0 { let mut v = vec![F::ZERO; NS << IB]; for (x, p) in tb.iter().zip(&ps) { for (a, e) in v.iter_mut().zip(&x.0) { *a += *e * p.0[0]; } } let ew = tab(&wr); ps = vec![(v, pm.iter().map(|m| dot(m, &ew)).collect())]; }
    let sr = rounds(c, tr, &mut t, &mut ps, 5 + IB, &mut out); let (e64, e32) = (eq_tab(c, &pr[8..14], 64), eq_tab(c, &sr[..5], NS));
    let us: Vec<Fv> = (0..n).map(|i| c.copy(i / 2, |c| { let k = &ks[i / 2]; let mut f;
        if i % 2 == 0 { let l: Vec<Fv> = (0..64).map(|j| { let d = k.z.add(&c.cf(F::k(omega(j)))); c.div(&k.s6, &d) }).collect();
            f = eq_pad(c, &k.xw, &pr[..8]); f.push(c.dot(l.iter().zip(&e64), &z)); f.extend(eq_pad(c, &[], &pr[14..])); f.push(c.dot(k.alpha.iter().zip(&e32), &e32[2])); f.extend(eq_pad(c, &[], &sr[5..])); }
        else { f = eq_pad(c, &k.xg, &pr); let (d, p) = (c.dot(k.coef.iter().zip(&e32), &z), c.mul(&k.port, &e32[S_PORT])); let id = [c.not(&sr[5]), sr[5].clone()];
            let u = [0, 1].map(|h| (c.mul_add(&k.hb[h], &d, &p), c.mul(&k.w[h], &id[h]))); f.push(c.dot(u.iter().map(|x| (&x.0, &x.1)), &z)); f.push(sr[6].clone()); }
        f.extend(eq_pad(c, &col(i)[8..], &br)); f.extend(eq_pad(c, &col(i)[..8], &wr)); prod(c, &f) })).collect();
    let s = c.dot(us.iter().zip(&mu), &z); let (mut v, on) = (ps.first().map_or(F::ZERO, |p| p.1[0]), base::on("merge.fold")); if on && !SHIFT.lock().unwrap().is_zero() { v = t.v * s.v.inv(); }
    let vw: Vec<Kv> = (0..3).map(|i| c.word(v.0[i])).collect(); if on { c.enforce(&s, &Fv::pack(&vw), &t); } out.extend(vw); out }
fn build(c: &mut Cx, r: &Registry, ci: &[Circuit; 2], live: bool, ch: &[(Dg, &[u64])]) -> Agg { let dm = r.node[ID].as_ref().unwrap().1; c.parallel(96 + 3 * ch.len(), ch.len());
    let key = c.digest(&r.key); let (mut ks, mut bind, mut st) = (vec![], vec![], vec![]);
    for (i, a) in ch.iter().enumerate() { c.copy(i, |c| { let (d, vk) = (c.digest(&a.0), c.cd(&key2(ci))); st.extend(d.clone());
        let k = verify_in(c, ci, vk, &std::array::from_fn(|i| if i < 4 { d[i].clone() } else { Kv::default() }), a.1); bind.extend([&k.st[..], &k.v1, &k.v2].concat()); ks.push(k); }); }
    let mut tr = Tr::new(key.clone(), T_ACC, (ID as u64) << 32); tr.wired(c, &bind); let acc = accumulate(c, live.then_some(ci), dm, &mut tr, &ks);
    st.push(Kv::default()); let mut cur = vec![Kv::default(); 4]; for (i, w) in st.chunks(8).enumerate() { cur.extend_from_slice(w); cur = c.hw(tweak(T_ROOT, 15, ID as u64, i as u64), &cur).to_vec(); }
    let mut h = Tr::new(Default::default(), T_ACC + 1, (acc.len() as u64) << 32); h.wired(c, &[key.to_vec(), cur.clone(), acc.clone()].concat());
    for i in 0..4 { c.public(1 + i, &h.st[i]); } for (i, v) in [ID as u64, 1, 0].iter().enumerate() { let k = c.ck(*v); c.public(5 + i, &k); }
    Agg { proof: vec![], stmt: std::array::from_fn(|i| cur[i].v()), acc: acc.iter().map(|x| x.v()).collect(), id: ID, height: 1 } }
pub fn setup(ci: &[Circuit; 2], sh: &Shape, k: usize) -> Registry { let mut r = registry(vec![(2, ci[0].clone()), (3, ci[1].clone())], vec![]); let nb = ci[0].sh.nb;
    r.node[ID] = Some((Node { sh: sh.clone(), k, child: 2, two: false, ib: IB }, Dims { ng: (nb + 2).max(14), ib: IB, nb }));
    let mut c = Cx::new(Mode::Setup, sh); build(&mut c, &r, ci, false, &vec![([0; 4], &[][..]); k]); r.n[ID] = c.n.clone(); r.c[ID] = c.finish().1;
    r.key = h3(crate::pcs::own_tweak(5, 2, 0, ID as u64), &r.key, &r.c[ID].as_ref().unwrap().vk, &[0; 4]); r }
pub fn merge(r: &Registry, ci: &[Circuit; 2], ch: &[(Dg, &[u64])]) -> Option<Agg> { let n = r.c[ID].as_ref()?; if ch.len() != r.node[ID].as_ref()?.0.k { return None; } let mut c = Cx::new(Mode::Witness, &n.sh); let mut a = build(&mut c, r, ci, true, ch);
    if !c.ok { return None; } a.proof = prove(n, &r.key, c.finish().0, &[0; 4], false)?; Some(a) }
