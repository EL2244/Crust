//! The merge circuit's witness, in the order of `build` and `accumulate` in the base system's recursion.rs.
use crate::circuit::*; use crate::claims::*; use crate::verify::*;
use base::block::*; use base::field::*; use base::hash::*; use base::recursion::{copies, Agg};
use wide::circuit::Table; use wide::f8::{Sum, F8, W8}; use wide::merge::{Merge, MERGE}; use wide::shape::WORDS;
/// Sumcheck tables for eight claims at a time, one in each lane. Entries beyond the end are zero.
struct Pair { a: Vec<F8>, b: Vec<F8> }
fn rounds(c: &mut Cx, tr: &mut Tr, t: &mut Fv, ps: &mut [Pair], n: usize, out: &mut Vec<Kv>) -> Vec<Fv> { let z = F8::zero();
    (0..n).map(|_| { let (mut m0, mut m2) = (Sum::zero(), Sum::zero());
        for p in ps.iter() { for (a, b) in p.a.chunks(2).zip(p.b.chunks(2)) { m0.acc(&a[0].wide(&b[0])); m2.acc(&a[0].add(a.get(1).unwrap_or(&z)).wide(&b[0].add(b.get(1).unwrap_or(&z)))); } }
        let r = round(c, tr, &mut Rd { p: &[m0.get().0, m2.get().0].concat(), i: 0 }, t); out.extend_from_slice(&tr.st[..3]); let x = F8::splat(r.v);
        for p in ps.iter_mut() { for v in [&mut p.a, &mut p.b] { let h = v.len().div_ceil(2); for i in 0..h { v[i] = v[2 * i].fold(v.get(2 * i + 1).unwrap_or(&z), &x); } v.truncate(h); } } r }).collect() }
/// lane i of entry j is f(i)[j]
fn lanes<'a>(n: usize, len: usize, f: impl Fn(usize) -> &'a [F]) -> Vec<F8> { let mut o = vec![F8::zero(); len]; for i in 0..n { for (x, y) in o.iter_mut().zip(f(i)) { x.set(i, *y); } } o }
/// s eq(r, .) in each lane
fn eq_lanes(r: &[F8], s: F8) -> Vec<F8> { let mut t = vec![s]; for rb in r { for i in 0..t.len() { let p = t[i].mul(rb); t[i] = t[i].add(&p); t.push(p); } } t }
fn eq_pad(c: &Cx, a: &[Fv], r: &[Fv]) -> Vec<Fv> { r.iter().enumerate().map(|(i, x)| c.not(&if i < a.len() { x.add(&a[i]) } else { *x })).collect() }
/// A claim as the circuit sees it: selector table over the slots, and points for the blocks and words of the column.
struct Cl { k: Claim, skip: Option<(Fv, Fv)>, row: Vec<Fv>, sel: Vec<Fv>, blk: Vec<F>, word: Vec<F>, v: Fv, copy: usize }

pub struct Phase<'a> { merge: &'a Merge, leaf: Leaf }
impl<'a> Phase<'a> {
    pub fn new(merge: &'a Merge) -> Phase<'a> { Phase { merge, leaf: Leaf::new(merge.wallet()) } }
    pub fn empty(&self) -> Table { let c = self.merge.circuit(); Table { w: vec![0; c.shape.blocks() * WORDS], a: vec![F8::zero(); c.groups()], b: vec![F8::zero(); c.groups()], x: [0; 8] } }
    /// The full check of one wallet proof, with the matrix claims computed as in the witness phase.
    pub fn check(&self, a: &Agg) -> bool { let mut c = Cx::native(); c.leaf = Some(&self.leaf); let (vk, d) = (c.cd(&self.merge.wallet().vk), c.cd(&a.stmt));
        verify_in(&mut c, self.merge.wallet(), vk, &std::array::from_fn(|i| if i < 4 { d[i] } else { Kv::default() }), &a.proof); c.ok }
    /// Fills t, which is empty or was filled by an earlier run, and returns the merge without its proof. None if a wallet proof is rejected.
    pub fn run(&self, ch: &[&Agg], t: &mut Table) -> Option<Agg> { let m = self.merge; let (ci, kk) = (m.wallet(), copies(m.n)); if ch.len() != m.n { return None; }
        let c = &mut Cx::new(m.circuit(), t, &self.leaf); let key = c.digest(&m.reg.key); let (mut cl, mut bind, mut st) = (vec![], vec![], vec![]);
        for (n, a) in ch.iter().enumerate() { let copy = n % kk; c.copy(copy, |c| { let d = c.digest(&a.stmt); st.extend(d); let vk = c.cd(&ci.vk);
            let k = verify_in(c, ci, vk, &std::array::from_fn(|i| if i < 4 { d[i] } else { Kv::default() }), &a.proof); bind.extend(k.st); bind.extend(k.v1); bind.extend(k.v2);
            let (k2, k1) = (c.claims.pop().unwrap(), c.claims.pop().unwrap());
            cl.push(Cl { k: k1, skip: Some((k.z, k.s6)), row: k.xw, sel: vec![k.alpha[0], k.alpha[1], c.cf(F::ONE)], blk: vals(&k.rl[8..]), word: vals(&k.rl[..8]), v: Fv::pack(&k.v1), copy });
            cl.push(Cl { k: k2, skip: None, row: k.xg, sel: k.coef, blk: vals(&k.rw[8..]), word: vals(&k.rw[..8]), v: Fv::pack(&k.v2), copy }); }); if !c.ok { return None; } }
        let mut tr = Tr::new(key, T_ACC, (MERGE as u64) << 32); tr.wired(c, &bind); let acc = self.accumulate(c, &mut tr, &cl);
        st.extend(vec![Kv::default(); m.n.div_ceil(64)]); let mut cur = vec![Kv::default(); 4];
        for (i, w) in st.chunks(8).enumerate() { cur.extend_from_slice(w); cur = c.hw(tweak(T_ROOT, 15, MERGE as u64, i as u64), &cur).to_vec(); }
        let mut h = Tr::new(Default::default(), T_ACC + 1, (acc.len() as u64) << 32); h.wired(c, &[&key[..], &cur, &acc].concat());
        for (i, v) in h.st.iter().chain(&[c.ck(MERGE as u64), c.ck(1), c.ck(0)]).enumerate() { c.public(1 + i, v); }
        c.ok.then(|| Agg { proof: vec![], stmt: std::array::from_fn(|i| cur[i].v()), acc: acc.iter().map(|x| x.v()).collect(), id: MERGE, height: 1 }) }

    fn accumulate(&self, c: &mut Cx, tr: &mut Tr, cl: &[Cl]) -> Vec<Kv> { let dm = self.merge.reg.node[MERGE].as_ref().unwrap().1; let (z, one) = (Fv::default(), F::ONE); assert!(dm.ng == 14 && dm.ib == 1);
        let mu = powers(c, &tr.chal(), cl.len() - 1); let mut t = c.dot(cl.iter().map(|x| &x.v).zip(&mu), &z); let mut out = vec![]; let tab = |r: &[Fv]| eq_table(&vals(r), one);
        // groups of up to eight claims of one kind
        let gs: Vec<Vec<usize>> = (0..2).flat_map(|k| (0..cl.len() / 2).step_by(8).map(move |s| (s..(s + 8).min(cl.len() / 2)).map(|i| 2 * i + k).collect())).collect();
        let pt = |g: &[usize], f: &dyn Fn(&Cl) -> &[F]| lanes(g.len(), f(&cl[g[0]]).len(), |i| f(&cl[g[i]]));
        // rows: the low eight bits, then the others
        let mut ps: Vec<Pair> = gs.iter().map(|g| Pair { a: eq_lanes(&pt(g, &|x| &x.k.x), F8::from(&g.iter().map(|&i| mu[i].v).collect::<Vec<_>>())), b: pt(g, &|x| &x.k.low) }).collect();
        let mut pr = rounds(c, tr, &mut t, &mut ps, 8, &mut out); let e = tab(&pr);
        ps = gs.iter().zip(&ps).map(|(g, p)| { let b: Vec<Vec<F>> = g.iter().map(|&i| cl[i].k.bind(&e)).collect(); Pair { a: pt(g, &|x| &x.k.high).iter().map(|h| h.mul(&p.a[0])).collect(), b: lanes(g.len(), b[0].len(), |i| &b[i]) } }).collect();
        pr.extend(rounds(c, tr, &mut t, &mut ps, 6, &mut out));
        // the matrices at the row point, by slot of the registry: (slot, entries (block, word, value))
        let er = tab(&pr); let mut lm: [Vec<(usize, Vec<(u16, u16, F)>)>; 2] = Default::default();
        for s in 0..3 { let mut cf = [F::ZERO; 3]; cf[s] = one; lm[0].push((s, left_mul(cf, &tab(&pr[8..]), &e).iter().enumerate().filter(|x| !x.1.is_zero()).map(|(i, x)| ((i >> 8) as u16, i as u16 & 255, *x)).collect())); }
        for (s, _, ent) in &self.leaf.slots { let mut d = vec![F::ZERO; 32 * self.leaf.blocks]; for &(r, v, a) in ent { d[v as usize] += cmul(&a, &er[r as usize]); }
            lm[1].push((*s, d.iter().enumerate().filter(|x| !x.1.is_zero()).map(|(i, x)| ((i >> 5) as u16, (i as u16 & 31) + J_IO as u16, *x)).collect())); }
        let sel: Vec<Vec<F8>> = gs.iter().map(|g| { let s: Vec<Vec<F>> = g.iter().map(|&i| vals(&cl[i].sel)).collect(); lanes(g.len(), s[0].len(), |i| &s[i]) }).collect();
        let ej: Vec<Vec<F8>> = gs.iter().map(|g| eq_lanes(&pt(g, &|x| &x.word), F8::splat(one))).collect();
        ps = gs.iter().enumerate().map(|(n, g)| { let id = g[0] & 1; let len = [64, self.leaf.blocks][id]; let mut b = vec![W8::zero(); len];
            for (s, ent) in &lm[id] { let lo = [0, J_IO][id]; let w: Vec<F8> = ej[n][lo..J_IO + 32].iter().map(|x| x.mul(&sel[n][*s])).collect(); for (blk, j, v) in ent { b[*blk as usize].acc(&w[*j as usize - lo].wide(&F8::splat(*v))); } }
            Pair { a: eq_lanes(&pt(g, &|x| &x.blk), ps[n].a[0]), b: b.iter().map(|x| x.red()).collect() } }).collect();
        let br = rounds(c, tr, &mut t, &mut ps, dm.nb, &mut out); let eb = tab(&br);
        let pm: Vec<Vec<(usize, Vec<F>)>> = lm.iter().map(|l| l.iter().map(|(s, ent)| { let mut w = vec![Wide::zero(); 256]; for (blk, j, v) in ent { w[*j as usize].acc(v.wide(&eb[*blk as usize])); } (*s, w.iter().map(|x| x.red()).collect()) }).collect()).collect();
        ps = gs.iter().enumerate().map(|(n, g)| Pair { a: ej[n].iter().map(|x| x.mul(&ps[n].a[0])).collect(),
            b: (0..256).map(|j| { let mut w = W8::zero(); for (s, m) in &pm[g[0] & 1] { if !m[j].is_zero() { w.acc(&sel[n][*s].wide(&F8::splat(m[j]))); } } w.red() }).collect() }).collect();
        let wr = rounds(c, tr, &mut t, &mut ps, 8, &mut out); let ew = tab(&wr);
        // slots and the circuit's number: one table, in lane 0
        let mut p = Pair { a: vec![F8::zero(); 2 * NS], b: vec![F8::zero(); 2 * NS] };
        for (n, g) in gs.iter().enumerate() { for (s, x) in sel[n].iter().enumerate() { p.a[NS * (g[0] & 1) + s].add_at(0, x.mul(&ps[n].a[0]).sum()); } }
        for id in 0..2 { for (s, m) in &pm[id] { p.b[NS * id + s].set(0, dot(m, &ew)); } }
        let mut ps = [p]; let sr = rounds(c, tr, &mut t, &mut ps, 6, &mut out); let (e64, e32) = (eq_tab(c, &pr[8..14], 64), eq_tab(c, &sr[..5], NS)); let fv = |v: &[F]| -> Vec<Fv> { v.iter().map(|&v| Fv { v }).collect() };
        let us: Vec<Fv> = cl.iter().map(|x| c.copy(x.copy, |c| { let mut f = match &x.skip { None => eq_pad(c, &x.row, &pr),
                Some((y, s6)) => { let l: Vec<Fv> = (0..64).map(|i| { let d = y.add(&c.cf(F::k(omega(i)))); c.quotient(s6, &d, x.k.high[i as usize]) }).collect(); let mut f = eq_pad(c, &x.row, &pr[..8]); f.push(c.dot(l.iter().zip(&e64), &z)); f } };
            f.push(c.dot(x.sel.iter().zip(&e32), &z)); f.push(if x.skip.is_some() { c.not(&sr[5]) } else { sr[5] });
            f.extend(eq_pad(c, &fv(&x.blk), &br)); f.extend(eq_pad(c, &fv(&x.word), &wr)); prod(c, &f) })).collect();
        let s = c.dot(us.iter().zip(&mu), &z); let v = ps[0].b[0].get(0); let vw: Vec<Kv> = (0..3).map(|i| c.word(v.0[i])).collect(); c.enforce(&s, &Fv::pack(&vw), &t); out.extend(vw); out }
}
