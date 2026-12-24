//! Recursion: k-to-1 aggregation with the public matrix claims accumulated into one point claim on a registry polynomial.
//! Reg(row; slot, id; blk; word): id 0 = block matrices, id i > 0 = glue matrices of circuit i.
//! A node's accumulator ranges over ids below 2^ib and embeds in larger ones by zero coordinates.
use crate::block::*; use crate::circuit::*; use crate::field::*; use crate::hash::*; use crate::prove::*; use crate::verify::*;
use rayon::prelude::*;
#[derive(Clone, Copy, PartialEq, Debug)] pub struct Dims { pub ng: usize, pub ib: usize, pub nb: usize }
impl Dims { pub fn len(&self) -> usize { self.ng + 5 + self.ib + self.nb + 9 } }
/// Aggregation circuit: k children with id child (or child + a private bit when two).
#[derive(Clone)] pub struct Node { pub sh: Shape, pub k: usize, pub child: usize, pub two: bool, pub ib: usize }
pub struct Registry { pub c: Vec<Option<Circuit>>, pub node: Vec<Option<(Node, Dims)>>, pub key: Dg, pub n: Vec<Count> }
/// acc = point (rows | blocks | words (8) | slot (5), id), then the value; empty for leaf proofs
#[derive(Clone)] pub struct Agg { pub proof: Vec<u64>, pub stmt: Dg, pub acc: Vec<u64>, pub id: usize, pub height: u64 }
pub enum Row { Eq(Vec<Fv>), Skip(Vec<Fv>, Fv, Fv) }
pub enum Sel { Eq(Vec<Fv>), Tab(Vec<Fv>, Vec<Fv>) }
pub struct Cl { pub row: Row, pub sel: Sel, pub blk: Vec<Fv>, pub word: Vec<Fv>, pub v: Fv, pub mv: Vec<(usize, Mv)>, pub copy: usize }
/// One-time pads for the challenges (pw) or the round messages (p); test hooks (replayed messages, records, a false final value).
#[derive(Default)] pub struct Pads { pub pw: Vec<Kv>, pub p: Vec<Fv>, pub replay: Vec<F>, pub sent: Vec<F>, pub real: Vec<F>, pub cheat: bool, pub gap: F }
fn pad(mut v: Vec<F>, n: usize) -> Vec<F> { v.resize(1 << n, F::ZERO); v }
fn rights(r: &Registry, ib: usize, ej: &[F], eb: &[F]) -> Vec<(usize, Mv)> { (0..1usize << ib).into_par_iter().filter_map(|id| Some((id, if id == 0 { Mv::block(ej, eb) } else { Mv::glue(r.c[id].as_ref()?, ej, eb) }))).collect() }
pub fn decide(r: &Registry, d: Dims, acc: &[u64]) -> bool { value(r, d, acc).0[..] == acc[3 * d.len() - 3..] }
pub fn value(r: &Registry, d: Dims, acc: &[u64]) -> F { let a: Vec<F> = acc.chunks(3).map(|c| F([c[0], c[1], c[2]])).collect(); let (ng, nb) = (d.ng, d.nb);
    let e = |s: usize, n: usize| eq_table(&a[s..s + n], F::ONE); let (er, es) = (e(0, ng), e(ng + nb + 8, 5 + d.ib));
    rights(r, d.ib, &e(ng + nb, 8), &e(ng, nb)).iter().fold(F::ZERO, |s, (i, v)| s + v.dot(&es[NS * i..], &er)) }
fn rounds(c: &mut Cx, tr: &mut Tr, t: &mut Fv, ps: &mut Vec<(Vec<F>, Vec<F>)>, n: usize, out: &mut Vec<Kv>, pd: &mut Pads) -> Vec<Fv> {
    (0..n).map(|_| { let m = ps.par_iter().map(|p| sc_msg(&p.0, &p.1)).reduce(|| [F::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]]);
        let (o, z) = (pd.sent.len(), Fv::default()); let p = [pd.p.get(o).unwrap_or(&z), pd.p.get(o + 1).unwrap_or(&z)];
        let s: [F; 2] = std::array::from_fn(|i| *pd.replay.get(o + i).unwrap_or(&(m[i] + p[i].v))); let e = tr.elems(c, &mut Rd { p: &[s[0].0, s[1].0].concat(), i: 0 }, 2); let (e0, e2) = (e[0].add(p[0]), e[1].add(p[1]));
        c.note("FLOW G_i reads pad or salt (bit 2)", tr.chal().t & 2); let rw: Vec<Kv> = (0..3).map(|i| pd.pw.get(o / 2 * 3 + i).map_or(tr.st[i].clone(), |p| p.xor(&tr.st[i]))).collect(); let mut r = Fv::pack(&rw); r.d = 1 << c.nv; c.nv += 1; let u = c.mul_add(&r, &e2, &t.add(&e2)); *t = c.mul_add(&r, &u, &e0); pd.sent.extend(s); pd.real.extend(m); out.extend(rw);
        ps.par_iter_mut().for_each(|p| { p.0 = fold1(&p.0, r.v); p.1 = fold1(&p.1, r.v); }); r }).collect() }
fn eq_pad(c: &mut Cx, a: &[Fv], r: &[Fv]) -> Vec<Fv> { r.iter().enumerate().map(|(i, x)| c.not(&if i < a.len() { x.add(&a[i]) } else { x.clone() })).collect() }
pub fn accumulate(c: &mut Cx, reg: Option<&Registry>, dm: Dims, tr: &mut Tr, cl: &[Cl], pd: &mut Pads) -> Vec<Kv> {
    let Dims { ng, ib, nb } = dm; let mu = powers(c, &tr.chal(), cl.len() - 1); let mut t = c.dot(cl.iter().map(|x| &x.v).zip(&mu), &Fv::default());
    let mut out = vec![]; let one = F::ONE; let cn = if reg.is_some() { cl } else { &cl[..0] }; let tab = |r: &[Fv]| eq_table(&vals(r), one);
    let tb: Vec<_> = cn.par_iter().map(|x| (match &x.sel { Sel::Eq(p) => tab(p), Sel::Tab(s, id) => tab(id).iter().flat_map(|i| pad(vals(s), 5).into_iter().map(move |y| y * *i)).collect() }, tab(&x.blk), tab(&x.word))).collect();
    let mut ps: Vec<_> = (0..cn.len()).into_par_iter().map(|i| { let x = &tb[i]; let own; let r = if let Sel::Eq(p) = &cn[i].sel { own = rights(reg.unwrap(), p.len() - 5, &x.2, &x.1); &own } else { &cn[i].mv };
        let er = match &cn[i].row { Row::Eq(p) => eq_table(&vals(p), one), Row::Skip(p, z, _) => skip_rows(z.v, &vals(p)) };
        let mut n = vec![F::ZERO; er.len()]; for (id, v) in r { v.expand(&x.0[NS * id..], &mut n); } (er, n) }).collect();
    for (i, p) in ps.iter_mut().enumerate() { c.ok &= pd.cheat || dot(&p.0, &p.1) == cn[i].v.v; for e in p.0.iter_mut() { *e = *e * mu[i].v; } } // every claim is decided alone, before any coin enters
    let pr = rounds(c, tr, &mut t, &mut ps, ng, &mut out, pd);
    // M(selector, pr; .) as entry lists (global, local) and the low row factors of each circuit
    let mut lm: Vec<[Vec<(u32, F)>; 2]> = vec![]; let mut rl = vec![];
    if let Some(r) = reg { let er = tab(&pr); let hi = pr[14..].iter().fold(one, |s, x| s * (one + x.v)); let mg: Vec<_> = (0..1 << ib).map(|id| marg(&er, r.c[id].as_ref().map_or(ng, |c| c.kb))).collect();
        lm = (0..NS << ib).into_par_iter().map(|s| { let mut o = [vec![], vec![]];
            if s < 3 { let mut cf = [F::ZERO; 3]; cf[s] = one; o[0] = left_mul(cf, &eq_table(&vals(&pr[8..14]), hi), &tab(&pr[..8])).iter().enumerate().filter(|e| !e.1.is_zero()).map(|(i, e)| (i as u32, *e)).collect(); }
            else if let Some(ci) = &r.c[s / NS] { left(ci, s % NS, one, &er, &mg[s / NS].0, |v, loc, u| o[loc as usize].push((v, u))); } o }).collect();
        rl = mg.into_iter().map(|m| m.1).collect();
        ps = tb.par_iter().zip(&ps).map(|(x, p)| { let mut n = vec![Wide::zero(); x.1.len()];
            for (id, es) in x.0.chunks(NS).enumerate() { let mut nl = vec![]; for (s, e) in es.iter().enumerate() { let o = &lm[id * NS + s]; if e.is_zero() || o[0].len() + o[1].len() == 0 { continue; } let ej: Vec<F> = x.2.iter().map(|y| *y * *e).collect();
                    for y in &o[0] { n[y.0 as usize >> 8].acc(y.1.wide(&ej[y.0 as usize & 255])); }
                    if !o[1].is_empty() { let kb = rl[id].len().trailing_zeros(); nl.resize(n.len() >> kb, Wide::zero()); for y in &o[1] { nl[y.0 as usize >> 8 >> kb].acc(y.1.wide(&ej[y.0 as usize & 255])); } } }
                for (o, u) in n.chunks_mut(rl[id].len()).zip(&nl) { let u = u.red(); for (a, e) in o.iter_mut().zip(&rl[id]) { a.acc(u.wide(e)); } } }
            (x.1.iter().map(|y| *y * p.0[0]).collect(), n.iter().map(|w| w.red()).collect()) }).collect(); }
    let br = rounds(c, tr, &mut t, &mut ps, nb, &mut out, pd); let eb = tab(&br);
    let pm: Vec<Vec<F>> = lm.par_iter().enumerate().map(|(s, o)| { let mut w = vec![Wide::zero(); 256]; for y in &o[0] { w[y.0 as usize & 255].acc(y.1.wide(&eb[y.0 as usize >> 8])); }
        if !o[1].is_empty() { let kb = rl[s / NS].len().trailing_zeros() as usize; let eh = eq_table(&vals(&br[kb..]), dot(&tab(&br[..kb]), &rl[s / NS])); for y in &o[1] { w[y.0 as usize & 255].acc(y.1.wide(&eh[y.0 as usize >> 8 >> kb])); } }
        w.iter().map(|x| x.red()).collect() }).collect();
    ps = tb.par_iter().zip(&ps).map(|(x, p)| { let mut n = vec![F::ZERO; 256]; for (e, m) in x.0.iter().zip(&pm) { if !e.is_zero() { for j in 0..256 { n[j] += *e * m[j]; } } } (x.2.iter().map(|y| *y * p.0[0]).collect(), n) }).collect();
    let wr = rounds(c, tr, &mut t, &mut ps, 8, &mut out, pd);
    if reg.is_some() { let mut v = vec![F::ZERO; NS << ib]; for (x, p) in tb.iter().zip(&ps) { for (a, e) in v.iter_mut().zip(&x.0) { *a += *e * p.0[0]; } } let ew = tab(&wr); ps = vec![(v, pm.iter().map(|m| dot(m, &ew)).collect())]; }
    let sr = rounds(c, tr, &mut t, &mut ps, 5 + ib, &mut out, pd); let (e64, e32) = (eq_tab(c, &pr[8..14], 64), eq_tab(c, &sr[..5], NS)); let z = Fv::default();
    let us: Vec<Fv> = cl.iter().map(|x| c.copy(x.copy, |c| { let mut f = match &x.row { Row::Eq(p) => eq_pad(c, p, &pr), Row::Skip(p, y, s6) => { let l: Vec<Fv> = (0..64).map(|i| { let d = y.add(&c.cf(F::k(omega(i)))); c.div(s6, &d) }).collect(); c.ok &= reg.is_none() || vals(&l) == lagrange(y.v);
                let mut f = eq_pad(c, p, &pr[..8]); f.push(c.dot(l.iter().zip(&e64), &z)); f.extend(eq_pad(c, &[], &pr[14..])); f } };
        match &x.sel { Sel::Eq(p) => f.extend(eq_pad(c, p, &sr)), Sel::Tab(t, id) => { f.push(c.dot(t.iter().zip(&e32), &z)); f.extend(eq_pad(c, id, &sr[5..])); } }
        f.extend(eq_pad(c, &x.blk, &br)); f.extend(eq_pad(c, &x.word, &wr)); prod(c, &f) })).collect();
    for u in &us { let ok = u.d == (1 << c.nv) - 1; c.note(if ok { "DEG E multilinear in all variables" } else { "DEG FAILS" }, 1); } c.note("FLOW G_0 reads pad or salt (bit 2)", mu[1].t & 2);
    let s = c.dot(us.iter().zip(&mu), &z);
    { let k = format!("DEG formal degree of y U and of the last running value: {} {}", dg(&s) + 1, dg(&t)); c.note(&k, 1);
      let (mut a, mut b, mut p) = (F::ZERO, F::ZERO, one); for (x, u) in cl.iter().zip(&us) { a += p * x.v.v; b += p * u.v; p = p * mu[1].v; }
      for (i, r) in pr.iter().chain(&br).chain(&wr).chain(&sr).enumerate() { let (g0, g2) = (pd.sent[2 * i], pd.sent[2 * i + 1]); a = g0 + (a + g2) * r.v + g2 * r.v * r.v; }
      if !pd.replay.is_empty() { println!("random messages: running value and U agree with the displayed formulas: {}", a == t.v && b == s.v && !a.is_zero()); } }
    let v = if pd.cheat { t.v * s.v.inv() } else { ps.first().map_or(F::ZERO, |p| p.1[0]) }; pd.gap = s.v * v + t.v; let vw: Vec<Kv> = (0..3).map(|i| c.word(v.0[i])).collect(); c.enforce(&s, &Fv::pack(&vw), &t); out.extend(vw); out }
/// The header chain starts from the zero key and absorbs (registry key, statement, accumulator).
pub fn header(len: usize) -> Tr { Tr::new(Default::default(), T_ACC + 1, (len as u64) << 32) }
fn build(c: &mut Cx, r: &Registry, live: bool, id: usize, ch: &[&Agg]) -> Agg { let (nd, dm) = r.node[id].clone().unwrap(); let cd = r.node[nd.child].as_ref().map(|x| x.1); assert_eq!(ch.len(), nd.k);
    if nd.k > 1 && nd.k.is_power_of_two() { c.parallel(96 + 3 * nd.k, nd.k); }
    let key = c.digest(&r.key); let (mut cl, mut bind, mut st) = (vec![], vec![], vec![]); let ht = if cd.is_some() { c.word(1 + ch.iter().map(|a| a.height).max().unwrap()) } else { c.ck(1) }; let mut kinds = Kv::default();
    for (copy, a) in ch.iter().enumerate() { c.copy(copy, |c| { c.ok &= a.id == nd.child || (nd.two && a.id == nd.child + 1); let b = if nd.two { c.bit(a.id & 1 == 1) } else { Kv::default() }; let ci = r.c[a.id].as_ref().unwrap(); kinds.acc_bit(&b, 1 << copy);
        let k = if let Some(Dims { ng, ib, nb }) = cd { let mut h = header(a.acc.len()); let w = h.fresh(c, &[&r.key[..], &a.stmt, &a.acc].concat()); for i in 0..4 { c.eqk(&w[i], &key[i]); } let w = &w[4..]; let p: Vec<Fv> = w[4..].chunks(3).map(Fv::pack).collect(); let o = ng + nb + 8;
            let hc = c.word(a.height); let l = c.less(&[hc.clone()], &[ht.clone()]); let one = c.ck(1); c.eqk(&l, &one); st.extend_from_slice(&w[..4]);
            cl.push(Cl { row: Row::Eq(p[..ng].to_vec()), sel: Sel::Eq(p[o..o + 5 + ib].to_vec()), blk: p[ng..ng + nb].to_vec(), word: p[ng + nb..o].to_vec(), v: p[o + 5 + ib].clone(), mv: vec![], copy });
            let x = [h.st[0].clone(), h.st[1].clone(), h.st[2].clone(), h.st[3].clone(), b.xor(&c.ck(nd.child as u64)), hc, Kv::default()]; verify_in(c, ci, key.clone(), &x, &a.proof) }
        else { let d = c.digest(&a.stmt); let v0 = r.c[nd.child].as_ref().unwrap().vk; let mut vk = c.cd(&v0); if nd.two { for i in 0..4 { vk[i].acc_bit(&b, v0[i] ^ r.c[nd.child + 1].as_ref().unwrap().vk[i]); } }
            st.extend(d.clone()); verify_in(c, ci, vk, &std::array::from_fn(|i| if i < 4 { d[i].clone() } else { Kv::default() }), &a.proof) };
        let idb: Vec<Fv> = (0..dm.ib).map(|i| if i == 0 && nd.two { b.f().clone() } else { c.cf(F::k((nd.child >> i & 1) as u64)) }).collect(); let [m1, m2] = k.mv;
        bind.extend(k.st); bind.extend(k.v1.clone()); bind.extend(k.v2.clone());
        cl.push(Cl { row: Row::Skip(k.xw, k.z, k.s6), sel: Sel::Tab(vec![k.alpha[0].clone(), k.alpha[1].clone(), c.cf(F::ONE)], vec![]), blk: k.rl[8..].to_vec(), word: k.rl[..8].to_vec(), v: Fv::pack(&k.v1), mv: vec![(0, m1)], copy });
        cl.push(Cl { row: Row::Eq(k.xg), sel: Sel::Tab(k.coef, idb), blk: k.rw[8..].to_vec(), word: k.rw[..8].to_vec(), v: Fv::pack(&k.v2), mv: vec![(a.id, m2)], copy }); }); }
    let mut tr = Tr::new(key.clone(), T_ACC, (id as u64) << 32); tr.wired(c, &bind); let acc = accumulate(c, live.then_some(r), dm, &mut tr, &cl, &mut Pads::default());
    // stmt = chain from the zero key over the children's statements and the word of their kind bits
    st.push(kinds); let mut cur = vec![Kv::default(); 4]; for (i, ch) in st.chunks(8).enumerate() { cur.extend_from_slice(ch); cur = c.hw(tweak(T_ROOT, 15, id as u64, i as u64), &cur).to_vec(); }
    let mut h = header(acc.len()); h.wired(c, &[key.to_vec(), cur.clone(), acc.clone()].concat());
    for i in 0..4 { c.public(1 + i, &h.st[i]); } let k = c.ck(id as u64); c.public(5, &k); c.public(6, &ht); c.public(7, &Kv::default());
    Agg { proof: vec![], stmt: std::array::from_fn(|i| cur[i].v()), acc: acc.iter().map(|x| x.v()).collect(), id, height: ht.v() } }
/// leaves and nodes by id (ids start at 1)
pub fn registry(leaves: Vec<(usize, Circuit)>, nodes: Vec<(usize, Node)>) -> Registry { let mut r = Registry { c: vec![None; 16], node: vec![None; 16], key: [0; 4], n: vec![Count::default(); 16] };
    for (i, c) in leaves { assert!(i > 0 && r.c[i].is_none()); r.c[i] = Some(c); } for (i, n) in &nodes { assert!(*i > 0 && r.c[*i].is_none() && n.child > 0 && n.k <= 64); r.c[*i] = Some(Circuit::empty(&n.sh)); }
    for (i, n) in &nodes { let nb = r.c[..1 << n.ib].iter().flatten().map(|c| c.sh.nb).max().unwrap(); r.node[*i] = Some((n.clone(), Dims { ng: (nb + 2).max(14), ib: n.ib, nb })); }
    for (i, n) in &nodes { let cd = r.node[n.child].as_ref().map(|x| x.1); assert!(n.child + (n.two as usize) < 1 << n.ib && cd.map_or(0, |d| d.ib) <= n.ib && !n.sh.zk);
        if n.two { assert!(n.child % 2 == 0 && r.c[n.child].as_ref().unwrap().sh == r.c[n.child + 1].as_ref().unwrap().sh && cd == r.node[n.child + 1].as_ref().map(|x| x.1)); }
        let d = Agg { proof: vec![], stmt: [0; 4], acc: vec![0; 3 * cd.map_or(0, |d| d.len())], id: n.child, height: 0 };
        let mut c = Cx::new(Mode::Setup, &n.sh); build(&mut c, &r, false, *i, &vec![&d; n.k]); r.n[*i] = c.n.clone(); r.c[*i] = c.finish().1; }
    for a in r.c.iter().flatten() { for b in r.c.iter().flatten() { assert!(a.sh == b.sh || a.sh.sid() != b.sh.sid(), "shape id clash"); } }
    for (i, c) in r.c.iter().enumerate() { if let Some(c) = c { r.key = h3(tweak(T_TR, 14, 0, i as u64), &r.key, &c.vk, &[0; 4]); } } r }
pub fn aggregate(r: &Registry, id: usize, ch: &[&Agg], log: bool) -> Option<Agg> { let t = std::time::Instant::now(); let ci = r.c[id].as_ref()?; let nd = &r.node[id].as_ref()?.0;
    if ch.len() != nd.k || ch.iter().any(|a| a.id | nd.two as usize != nd.child | nd.two as usize || a.acc.len() != r.node[nd.child].as_ref().map_or(0, |x| 3 * x.1.len())) { return None; }
    let mut c = Cx::new(Mode::Witness, &ci.sh); let mut a = build(&mut c, r, true, id, ch);
    if log { eprint!("witness {:.1} | ", t.elapsed().as_secs_f64() * 1e3); } if !c.ok { return None; } a.proof = prove(ci, &r.key, c.finish().0, &[0; 4], log)?; Some(a) }
pub fn verify_agg(r: &Registry, a: &Agg, max_height: u64) -> bool { let Some(Some((_, d))) = r.node.get(a.id) else { return false }; if a.height > max_height || a.acc.len() != 3 * d.len() { return false; }
    let mut c = Cx::native(); let key = c.cd(&r.key); let mut h = header(a.acc.len()); h.fresh(&mut c, &[&r.key[..], &a.stmt, &a.acc].concat());
    let x = std::array::from_fn(|i| if i < 4 { h.st[i].clone() } else { c.ck([a.id as u64, a.height, 0][i - 4]) });
    verify_in(&mut c, r.c[a.id].as_ref().unwrap(), key, &x, &a.proof); c.ok && decide(r, *d, &a.acc) }
