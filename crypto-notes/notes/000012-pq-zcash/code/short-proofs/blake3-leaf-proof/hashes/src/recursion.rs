//! Recursion: k-to-1 aggregation with the public matrix claims accumulated into one point claim on a registry polynomial.
//! Reg(row; slot, id; blk; word): id 0 = block matrices, id i > 0 = glue matrices of circuit i.
//! A node's accumulator ranges over ids below 2^ib and embeds in larger ones by zero coordinates.
use crate::block::*; use crate::circuit::*; use crate::field::*; use crate::hash::*; use crate::prove::*; use crate::verify::*;
use rayon::prelude::*;
#[derive(Clone, Copy, PartialEq, Debug)] pub struct Dims { pub ng: usize, pub ib: usize, pub nb: usize }
impl Dims { pub fn len(&self) -> usize { self.ng + 4 + self.ib + self.nb + LW + 1 } }
/// Aggregation circuit: k children with id child (or child + a private bit when two).
#[derive(Clone)] pub struct Node { pub sh: Shape, pub k: usize, pub child: usize, pub two: bool, pub ib: usize }
pub struct Registry { pub c: Vec<Option<Circuit>>, pub node: Vec<Option<(Node, Dims)>>, pub key: Dg, pub n: Vec<Count> }
/// acc = point (rows | slot (4), id | blocks | words (LW)), then the value; empty for leaf proofs
#[derive(Clone)] pub struct Agg { pub proof: Vec<u64>, pub stmt: Dg, pub acc: Vec<u64>, pub id: usize, pub height: u64 }
enum Row { Eq(Vec<Fv>), Skip(Vec<Fv>, Fv, Fv) }
enum Sel { Eq(Vec<Fv>), Tab(Vec<Fv>, Vec<Fv>) }
struct Cl { row: Row, sel: Sel, blk: Vec<Fv>, word: Vec<Fv>, v: Fv, mv: Vec<(usize, Vec<F>)> }
fn pad(mut v: Vec<F>, n: usize) -> Vec<F> { v.resize(1 << n, F::ZERO); v }
fn rights(r: &Registry, ib: usize, ej: &[F], eb: &[F]) -> Vec<(usize, Vec<F>)> { (0..1usize << ib).into_par_iter().flat_map(|id| {
    let v = if id == 0 { block_right(ej, eb) } else if let Some(Some(c)) = r.c.get(id) { right_mul(c, ej, eb) } else { vec![] };
    v.into_iter().enumerate().map(|(s, v)| (16 * id + s, v)).collect::<Vec<_>>() }).collect() }
pub fn decide(r: &Registry, d: Dims, acc: &[u64]) -> bool { let a: Vec<F> = acc.chunks(D).map(F::from).collect(); let (ng, ns) = (d.ng, 4 + d.ib);
    let e = |s: usize, n: usize| eq_table(&a[s..s + n], F::ONE); let (er, es) = (e(0, ng), e(ng, ns));
    rights(r, d.ib, &e(ng + ns + d.nb, LW), &e(ng + ns, d.nb)).iter().fold(F::ZERO, |s, (i, v)| s + es[*i] * dot(v, &er)) == a[d.len() - 1] }
fn rounds(c: &mut Cx, tr: &mut Tr, t: &mut Fv, ps: &mut Vec<(Vec<F>, Vec<F>)>, n: usize, out: &mut Vec<Kv>) -> Vec<Fv> {
    (0..n).map(|_| { let m = ps.par_iter().map(|p| sc_msg(&p.0, &p.1)).reduce(|| [F::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]]);
        let r = round(c, tr, &mut Rd { p: &[m[0].0, m[1].0].concat(), i: 0 }, t); out.extend_from_slice(&tr.st[..D]);
        ps.par_iter_mut().for_each(|p| { p.0 = fold1(&p.0, r.v); p.1 = fold1(&p.1, r.v); }); r }).collect() }
fn eq_pad(c: &mut Cx, a: &[Fv], r: &[Fv]) -> Vec<Fv> { r.iter().enumerate().map(|(i, x)| c.not(&if i < a.len() { x.add(&a[i]) } else { x.clone() })).collect() }
fn accumulate(c: &mut Cx, reg: Option<&Registry>, dm: Dims, tr: &mut Tr, cl: &[Cl]) -> Vec<Kv> {
    let Dims { ng, ib, nb } = dm; let mu = tr.chal(); let mut t = cl.last().unwrap().v.clone(); for x in cl.iter().rev().skip(1) { t = c.mul_add(&t, &mu, &x.v); }
    let mut out = vec![]; let one = F::ONE; let cn = if reg.is_some() { cl } else { &cl[..0] };
    let tb: Vec<_> = cn.par_iter().map(|x| { let er = match &x.row { Row::Eq(p) => eq_table(&vals(p), one), Row::Skip(p, z, _) => { let e = eq_table(&vals(p), one); lagrange(z.v).iter().flat_map(|l| e.iter().map(|y| *y * *l).collect::<Vec<_>>()).collect() } };
        let es = match &x.sel { Sel::Eq(p) => eq_table(&vals(p), one), Sel::Tab(s, id) => eq_table(&vals(id), one).iter().flat_map(|i| pad(vals(s), 4).into_iter().map(move |y| y * *i)).collect() };
        (er, es, eq_table(&vals(&x.blk), one), eq_table(&vals(&x.word), one)) }).collect();
    let mut mp = vec![one]; for i in 1..cn.len() { mp.push(mp[i - 1] * mu.v); }
    let mut ps: Vec<_> = (0..cn.len()).into_par_iter().map(|i| { let x = &tb[i]; let own; let r = if let Sel::Eq(p) = &cn[i].sel { own = rights(reg.unwrap(), p.len() - 4, &x.3, &x.2); &own } else { &cn[i].mv };
        let mut n = vec![F::ZERO; x.0.len()]; for (j, v) in r { let s = x.1[*j] * mp[i]; for (a, b) in n.iter_mut().zip(v) { *a += s * *b; } } (x.0.clone(), n) }).collect();
    let pr = rounds(c, tr, &mut t, &mut ps, ng, &mut out); let er = eq_table(&vals(&pr), one);
    // selectors: every selector is needed for every claim; go through the left products
    let mut lm: Vec<Vec<(u32, F)>> = vec![vec![]; 16 << ib]; let mut dense = vec![];
    if let Some(r) = reg { let hi = pr[LB..].iter().fold(one, |s, x| s * (one + x.v)); let (ew, ei) = (eq_table(&vals(&pr[..LW]), one), eq_table(&vals(&pr[LW..LB]), hi));
        lm.par_iter_mut().enumerate().for_each(|(s, o)| { let (id, l, k) = (s / 16, s % 16 / 4, s % 4);
            if id == 0 { if s < 3 { let mut cf = [F::ZERO; 3]; cf[s] = one; *o = left_mul(cf, &ei, &ew).iter().enumerate().filter(|e| !e.1.is_zero()).map(|(i, e)| (i as u32, *e)).collect(); } }
            else if let Some(Some(ci)) = r.c.get(id) { let ln = ci.sh.lanes; if l < ln { for n in (l..ci.m[k].ptr.len()).step_by(ln) { for e in ci.m[k].row(n) { o.push((e.0, cmul(&e.1, &er[n / ln]))); } }
                o.sort_unstable_by_key(|e| e.0); o.dedup_by(|b, a| if a.0 == b.0 { a.1 += b.1; true } else { false }); } } });
        let ws: Vec<F> = ps.iter().zip(&mp).map(|(p, w)| p.0[0] * *w).collect();
        ps = tb.par_iter().zip(&ws).map(|(x, s)| (x.1.iter().map(|y| *y * *s).collect(), lm.iter().map(|o| { let mut t = Wide::zero();
            for g in o.chunk_by(|a, b| a.0 >> LW == b.0 >> LW) { if let Some(e) = x.2.get(g[0].0 as usize >> LW) { let mut u = Wide::zero(); for y in g { u.acc(y.1.wide(&x.3[y.0 as usize % BW])); } t.acc(u.red().wide(e)); } } t.red() }).collect())).collect(); }
    let sr = rounds(c, tr, &mut t, &mut ps, 4 + ib, &mut out);
    if reg.is_some() { let es = eq_table(&vals(&sr), one); let mut all: Vec<(u32, F)> = lm.iter().zip(&es).flat_map(|(o, e)| o.iter().map(move |y| (y.0, y.1 * *e))).collect();
        all.par_sort_unstable_by_key(|e| e.0); all.dedup_by(|b, a| if a.0 == b.0 { a.1 += b.1; true } else { false }); dense = all;
        ps = tb.par_iter().zip(&ps).map(|(x, p)| { let mut n = vec![F::ZERO; 1 << nb]; for g in dense.chunk_by(|a, b| a.0 >> LW == b.0 >> LW) { let mut u = Wide::zero(); for y in g { u.acc(y.1.wide(&x.3[y.0 as usize % BW])); } n[g[0].0 as usize >> LW] = u.red(); }
            (x.2.iter().map(|y| *y * p.0[0]).collect(), n) }).collect(); }
    let br = rounds(c, tr, &mut t, &mut ps, nb, &mut out);
    if reg.is_some() { let eb = eq_table(&vals(&br), one); let (mut m, mut v) = (vec![F::ZERO; BW], vec![F::ZERO; BW]); for y in &dense { m[y.0 as usize % BW] += y.1 * eb[y.0 as usize >> LW]; }
        for (x, p) in tb.iter().zip(&ps) { for j in 0..BW { v[j] += x.3[j] * p.0[0]; } } ps = vec![(v, m)]; }
    let wr = rounds(c, tr, &mut t, &mut ps, LW, &mut out);
    let mut s = Fv::default();
    for x in cl.iter().rev() { let mut f = match &x.row { Row::Eq(p) => eq_pad(c, p, &pr), Row::Skip(p, z, s6) => { let l: Vec<Fv> = (0..64).map(|i| { let d = z.add(&c.cf(F::k(omega(i)))); c.div(s6, &d) }).collect();
                let mut f = eq_pad(c, p, &pr[..LW]); f.push(fold(c, &l, &pr[LW..LB])); f.extend(eq_pad(c, &[], &pr[LB..])); f } };
        match &x.sel { Sel::Eq(p) => f.extend(eq_pad(c, p, &sr)), Sel::Tab(t, id) => { f.push(fold(c, t, &sr[..4])); f.extend(eq_pad(c, id, &sr[4..])); } }
        f.extend(eq_pad(c, &x.blk, &br)); f.extend(eq_pad(c, &x.word, &wr)); let u = prod(c, &f); s = c.mul_add(&s, &mu, &u); }
    let v = ps.first().map_or(F::ZERO, |p| p.1[0]); let vw: Vec<Kv> = (0..D).map(|i| c.word(v.0[i])).collect(); c.enforce(&s, &Fv::pack(&vw), &t); out.extend(vw); out }
fn header(key: &Dv) -> Tr { Tr::new(key.clone(), T_HDR) }
fn build(c: &mut Cx, r: &Registry, live: bool, id: usize, ch: &[&Agg]) -> Agg { let (nd, dm) = r.node[id].clone().unwrap(); let cd = r.node[nd.child].as_ref().map(|x| x.1); assert_eq!(ch.len(), nd.k);
    let key = c.digest(&r.key); let (mut cl, mut bind, mut st) = (vec![], vec![], vec![]); let ht = c.word(1 + ch.iter().map(|a| a.height).max().unwrap());
    for a in ch { c.ok &= a.id == nd.child || (nd.two && a.id == nd.child + 1); let b = if nd.two { c.bit(a.id & 1 == 1) } else { Kv::default() }; let ci = r.c[a.id].as_ref().unwrap();
        let k = if let Some(Dims { ng, ib, nb }) = cd { let mut h = header(&key); let w = h.fresh(c, &[&a.stmt[..], &a.acc].concat()); let p: Vec<Fv> = w[DW..].chunks(D).map(Fv::pack).collect(); let o = ng + 4 + ib;
            let hc = c.word(a.height); let l = c.less(&[hc.clone()], &[ht.clone()]); let one = c.ck(1); c.eqk(&l, &one); st.extend_from_slice(&w[..DW]);
            cl.push(Cl { row: Row::Eq(p[..ng].to_vec()), sel: Sel::Eq(p[ng..o].to_vec()), blk: p[o..o + nb].to_vec(), word: p[o + nb..o + nb + LW].to_vec(), v: p[o + nb + LW].clone(), mv: vec![] });
            let x = std::array::from_fn(|i| if i < DW { h.st[i].clone() } else if i == DW { b.xor(&c.ck(nd.child as u64)) } else if i == DW + 1 { hc.clone() } else { Kv::default() }); verify_in(c, ci, key.clone(), &x, &a.proof) }
        else { let d = c.digest(&a.stmt); let v0 = r.c[nd.child].as_ref().unwrap().vk; let mut vk = c.cd(&v0); if nd.two { for i in 0..DW { vk[i].acc_bit(&b, v0[i] ^ r.c[nd.child + 1].as_ref().unwrap().vk[i]); } }
            st.extend(d.clone()); verify_in(c, ci, vk, &std::array::from_fn(|i| if i < DW { d[i].clone() } else { Kv::default() }), &a.proof) };
        let idb: Vec<Fv> = (0..dm.ib).map(|i| if i == 0 && nd.two { b.f().clone() } else { c.cf(F::k((nd.child >> i & 1) as u64)) }).collect(); let [m1, m2] = k.mv;
        bind.extend(k.st); bind.extend(k.v1.clone()); bind.extend(k.v2.clone());
        cl.push(Cl { row: Row::Skip(k.xw, k.z, k.s6), sel: Sel::Tab(vec![k.alpha[0].clone(), k.alpha[1].clone(), c.cf(F::ONE)], vec![]), blk: k.rl[LW..].to_vec(), word: k.rl[..LW].to_vec(), v: Fv::pack(&k.v1), mv: m1.into_iter().enumerate().collect() });
        cl.push(Cl { row: Row::Eq(k.xg), sel: Sel::Tab(k.coef, idb), blk: k.rw[LW..].to_vec(), word: k.rw[..LW].to_vec(), v: Fv::pack(&k.v2), mv: m2.into_iter().enumerate().map(|(s, v)| (16 * a.id + s, v)).collect() }); }
    let mut tr = Tr::new(key.clone(), T_ACC); tr.wired(c, &bind); let acc = accumulate(c, live.then_some(r), dm, &mut tr, &cl);
    let cur = c.chain(tweak(T_ROOT, 15, id as u64, 0), &st);
    let mut h = header(&key); h.wired(c, &[cur.clone(), acc.clone()].concat());
    for i in 0..DW { c.public(1 + i, &h.st[i]); } let k = c.ck(id as u64); c.public(DW + 1, &k); c.public(DW + 2, &ht);
    Agg { proof: vec![], stmt: std::array::from_fn(|i| cur[i].v()), acc: acc.iter().map(|x| x.v()).collect(), id, height: ht.v() } }
/// leaves and nodes by id (ids start at 1)
pub fn registry(leaves: Vec<(usize, Circuit)>, nodes: Vec<(usize, Node)>) -> Registry { let mut r = Registry { c: vec![None; 16], node: vec![None; 16], key: [0; DW], n: vec![Count::default(); 16] };
    for (i, c) in leaves { r.c[i] = Some(c); } for (i, n) in &nodes { r.c[*i] = Some(Circuit { sh: n.sh.clone(), m: Default::default(), vk: [0; DW] }); }
    for (i, n) in &nodes { let nb = r.c[..1 << n.ib].iter().flatten().map(|c| c.sh.nb).max().unwrap(); r.node[*i] = Some((n.clone(), Dims { ng: (nb + QB).max(LB), ib: n.ib, nb })); }
    for (i, n) in &nodes { let cd = r.node[n.child].as_ref().map(|x| x.1); assert!(n.child + (n.two as usize) < 1 << n.ib && cd.map_or(0, |d| d.ib) <= n.ib && !n.sh.zk);
        if n.two { assert!(n.child % 2 == 0 && r.c[n.child].as_ref().unwrap().sh == r.c[n.child + 1].as_ref().unwrap().sh && cd == r.node[n.child + 1].as_ref().map(|x| x.1)); }
        let d = Agg { proof: vec![], stmt: [0; DW], acc: vec![0; D * cd.map_or(0, |d| d.len())], id: n.child, height: 0 };
        let mut c = Cx::new(Mode::Setup, &n.sh); build(&mut c, &r, false, *i, &vec![&d; n.k]); r.n[*i] = c.n.clone(); r.c[*i] = c.finish().1; }
    for (i, c) in r.c.iter().enumerate() { if let Some(c) = c { r.key = hp(tweak(T_TR, 14, 0, i as u64), &[r.key, c.vk].concat()); } } r }
pub fn aggregate(r: &Registry, id: usize, ch: &[&Agg], log: bool) -> Option<Agg> { let t = std::time::Instant::now(); let ci = r.c.get(id)?.as_ref()?; let nd = &r.node[id].as_ref()?.0; let al = D * r.node[nd.child].as_ref().map_or(0, |x| x.1.len());
    if ch.len() != nd.k || ch.iter().any(|a| !(a.id == nd.child || nd.two && a.id == nd.child + 1) || a.acc.len() != al || a.height == u64::MAX) { return None; }
    let mut c = Cx::new(Mode::Witness, &ci.sh); let mut a = build(&mut c, r, true, id, ch);
    if log { eprint!("witness {:.1} | ", t.elapsed().as_secs_f64() * 1e3); } if !c.ok { return None; } a.proof = prove(ci, &r.key, c.finish().0, &[0; 4], log)?; Some(a) }
pub fn verify_agg(r: &Registry, a: &Agg, max_height: u64) -> bool { let Some(Some((_, d))) = r.node.get(a.id) else { return false }; if a.height > max_height || a.acc.len() != D * d.len() { return false; }
    let mut c = Cx::native(); let key = c.cd(&r.key); let mut h = header(&key); h.fresh(&mut c, &[&a.stmt[..], &a.acc].concat());
    let x = std::array::from_fn(|i| if i < DW { h.st[i].clone() } else { c.ck([a.id as u64, a.height, 0][(i - DW).min(2)]) });
    verify_in(&mut c, r.c[a.id].as_ref().unwrap(), key, &x, &a.proof); c.ok && decide(r, *d, &a.acc) }
