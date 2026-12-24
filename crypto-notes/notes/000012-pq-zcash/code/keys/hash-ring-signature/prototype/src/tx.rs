// notes, wallet, prover, verifier. Input s sits on its own tree s, in forest pt(s): 0 is A and 1 is B.
use crate::{base::*, relation::*};
pub type Fold<'a> = &'a dyn Fn(&[K; 2], &[Sel]) -> Option<Vec<Vec<[K; 2]>>>;
fn xr(a: &[K], b: &[K]) -> Vec<K> {
    a.iter().zip(b).map(|(x, y)| x ^ y).collect()
}
pub fn xh(p: &Par, sh: &Sh, h: &Dg, n: &Dg, c: u32) -> Option<Vec<K>> {
    setcx(p, sh.ring);
    let v = if sh.ring { chal(9, &[h], c, p.gam, 2) } else { chal(10, &[h, n], c, p.gam, 3) }?;
    Some(sh.pw().iter().zip(v).map(|(w, x)| x & msk(*w)).collect())
}
fn leaf(d: &Dg, c: &[Vec<K>]) -> Dg {
    hd(4, &[d, &kb(&c.concat())])
}
fn up(lv: usize, a: &Dg, b: &Dg) -> Dg {
    hd(5, &[&[lv as u8], a, b])
}
pub fn tag(ck: &Dg, r: &Row) -> K {
    xk(43, &[ck, &kb(r)], 1)[0]
}
#[derive(Clone)]
pub struct Note {
    pub a: Vec<K>,
    pub sd: Dg,
    pub id: u64,
    pub ring: bool,
    pub ni: std::cell::Cell<u32>,
    pub perm: Vec<usize>,
    pub lv: Vec<Dg>,
    pub h: Dg,
}
#[derive(Clone)]
pub struct Inv {
    pub n: Dg,
    pub c: u32,
    pub al: Vec<K>,
    pub ck: Dg,
} // (al,ck) goes to the payer
// all randomness of a note from one call: the committed secret, then per copy iv, root, sort key
fn g3(p: &Par, sd: &Dg, id: u64) -> Vec<u8> {
    let mut v = vec![0u8; 48 + (80 << p.kd)];
    xof(40, &[sd, &id.to_le_bytes()], &mut v);
    v
}
impl Note {
    pub fn tree(&self, p: &Par, i: usize) -> Tree {
        if let Some(o) = unsafe { OVR.iter().find(|o| o.0 == self.h) } {
            return o.1.clone();
        }
        setcx(p, self.ring);
        let v = g3(p, &self.sd, self.id);
        let v = &v[48 + 80 * i..];
        Tree::grow(p, v[..32].try_into().unwrap(), &[(0, cut(p, &v[32..64]))], &[])
    }
    pub fn new(p: &Par, sh: &Sh, sd: Dg) -> Note {
        Note::at(p, sh, sd, 0)
    }
    pub fn at(p: &Par, sh: &Sh, sd: Dg, id: u64) -> Note {
        setcx(p, sh.ring);
        let k = 1 << p.kd;
        let g = g3(p, &sd, id);
        let wk = |o: usize| K::from_le_bytes(g[o..o + 16].try_into().unwrap());
        let v: Vec<K> = (0..3).map(|i| wk(16 * i)).chain((0..k).map(|i| wk(48 + 80 * i + 64))).collect();
        let a: Vec<K> = sh.pw().iter().zip(&v).map(|(w, x)| x & msk(*w)).collect();
        let mut perm: Vec<usize> = (0..k).collect();
        perm.sort_by_key(|&i| v[3 + i]);
        let mut n = Note { a, sd, id, ring: sh.ring, ni: 0.into(), perm, lv: vec![[0; 32]; k], h: [0; 32] };
        for i in 0..k {
            let tr = n.tree(p, i);
            let t = tr.vole(p, 6, &[], &sh.pw(), 0).0;
            n.lv[n.perm[i]] = leaf(&tr.dig, &t.iter().map(|x| xr(x, &n.a)).collect::<Vec<_>>())
        }
        n.h = n.path(0).0;
        n
    }
    pub fn path(&self, mut x: usize) -> (Dg, Vec<Dg>) {
        if let Some(o) = unsafe { OVR.iter().find(|o| o.0 == self.h) } {
            return (o.0, o.2.clone());
        }
        let (mut l, mut pa) = (self.lv.clone(), vec![]);
        while l.len() > 1 {
            pa.push(l[x ^ 1]);
            x /= 2;
            let d = pa.len();
            l = l.chunks(2).map(|c| up(d, &c[0], &c[1])).collect()
        }
        (l[0], pa)
    }
    pub fn inv(&self, p: &Par, sh: &Sh) -> Inv {
        setcx(p, sh.ring);
        let j = self.ni.get();
        self.ni.set(j + 1);
        let mut v = [0u8; 64];
        xof(42, &[&self.sd, &self.id.to_le_bytes(), &j.to_le_bytes()], &mut v);
        let n: Dg = if sh.ring { [0; 32] } else { v[..32].try_into().unwrap() };
        (0u32..)
            .find_map(|c| {
                xh(p, sh, &self.h, &n, c).map(|x| Inv { n, c, al: xr(&x, &self.a), ck: v[32..].try_into().unwrap() })
            })
            .unwrap()
    }
}
#[derive(Clone)]
pub struct In {
    pub note: Note,
    pub n: Dg,
    pub c: u32,
    pub cp: usize,
    pub top: K,
    pub bot: K,
    pub ti: usize,
    pub tile: Vec<Row>,
    pub v: K,
}
#[derive(Clone)]
pub struct St {
    pub r0: usize,
    pub anc: Dg,
    pub msg: Dg,
    pub fee: u32,
    pub pay: i64,
}
impl St {
    fn net(&self) -> i64 {
        self.fee as i64 + self.pay
    }
}
type Po = (Dg, K, Dg, u32, Vec<K>); // h,pos,n,ctr,xhat
// form and shape: raw in the stage label, ch1..ch3 and the three challenge calls
fn fs(p: &Par, sh: &Sh) -> [u8; 10] {
    [sh.split as usize, 1, 16, p.topen, p.w1 as usize, p.w2 as usize, p.mb, p.db, p.mt, p.dt].map(|x| x as u8)
}
fn ch1(p: &Par, sh: &Sh, st: &St, po: &[Po], c: &[K], salt: &[u8], cs: &[K]) -> Dg {
    let mut b = vec![];
    for x in po {
        b.extend(x.0);
        b.extend(x.2);
        b.extend(kb(&[x.1, x.3 as K]));
        b.extend(kb(&x.4))
    }
    let s = fs(p, sh);
    hd(
        11,
        &[&s, &kb(&[st.r0 as K, st.fee as K, (st.pay + (1 << 51)) as K]), &st.anc, &st.msg, &b, &kb(c), salt, &kb(cs)],
    )
}
fn xd(p: &Par, sh: &Sh, t: u8, s: &Dg, c: u32) -> Option<K> {
    chal(t, &[&fs(p, sh), s], c, p.w2, 1).map(|v| v[0] & msk(p.tau * p.l)).filter(|d| copath(p, *d).len() <= p.topen)
}
fn grind(p: &Par, sh: &Sh, t: u8, s: &Dg) -> Option<(u32, K)> {
    if let Some(f) = unsafe { FIX } {
        return Some((0, f[(t == 15) as usize]));
    }
    (unsafe { SKIP }..unsafe { STOP })
        .find_map(|c| {
            xd(p, sh, t, s, c)
                .filter(|d| unsafe { OVR.iter().all(|o| copath(p, *d).iter().all(|x| o.1.node[*x].is_some())) })
                .map(|d| (c, d))
        })
        .inspect(|g| unsafe { USED = g.0 })
}
pub fn dom(sh: &Sh, t: usize) -> u8 {
    if sh.ring {
        50
    } else if sh.split {
        52 + t as u8
    } else {
        51
    }
}
// linear maps applied to a joint row of forest tr: universal hash, then alpha'+chi*o per output word
fn lin(p: &Par, sh: &Sh, co: &Coins, tr: usize, w: &[K]) -> Vec<K> {
    assert!(w.len() <= 33);
    let mut a = Acc::new();
    for (x, k) in w[1..].iter().zip(&co.uh) {
        a.mac(*x, *k)
    }
    let mut o = vec![a.get() ^ w[0]];
    if tr == 0 {
        for i in 0..sh.nout() * 2 {
            o.push(if mu(3) { 0 } else { w[sh.o_al(p) + i] ^ mul(co.chi[i], w[sh.o_o(p) + i / 2]) })
        }
    }
    o
}
fn bits(w: &[K]) -> Vec<K> {
    cols(&[w.to_vec()])
}
fn at(v: &[K], w: &[K], d: K) -> Vec<K> {
    v.iter().zip(w).map(|(a, b)| a ^ if *b == 1 { d } else { 0 }).collect()
}
fn bsel(p: &Par, sh: &Sh, q: &[Vec<K>], s: usize) -> Vec<K> {
    let (t, o) = sh.bot(p, s);
    sels(&q[t][128 * o..][..p.mb], p.db)
}
fn wd(q: &[K], i: usize) -> K {
    pack(&q[128 * i..128 * i + 128])
}
fn last(p: &Par, sh: &Sh, cx: &Cx, g: K, qa: &[K], dp: &[K]) -> K {
    let da = sh.da(p);
    let mut r = g;
    for j in 0..dp.len() {
        r ^= mul(mul(cx.pb[j], cx.pa[da - 1]), wd(qa, da + j) ^ mul(dp[j], cx.pa[1]))
    }
    for i in 0..da - 1 {
        r ^= mul(cx.pa[i], wd(qa, 1 + i))
    }
    r
}
fn mkrow(co: &Coins, u: &[K], i: usize, c: K) -> Row {
    let z = |e| u[1 + 2 * i + e] ^ mul(co.chi[2 * i + e], c);
    [co.chi[2 * i], co.chi[2 * i + 1], z(0), z(1), c]
}
// cheat=(l,word,mask): flips one stage correction in lanes 1..l; force skips the self-check
pub fn prove(
    p: &Par,
    sh: &Sh,
    st: &St,
    salt: &Dg,
    ins: &[In],
    outs: &[(Inv, K)],
    srv: Fold,
    force: bool,
    cheat: Option<(usize, usize, K)>,
) -> Option<Vec<u8>> {
    let (nt, da, db) = (1 + sh.split as usize, sh.da(p), sh.db(p));
    let tr: Vec<Tree> = ins.iter().map(|i| i.note.tree(p, i.cp)).collect();
    setcx(p, sh.ring);
    let mut w = Wr::default();
    if !sh.ring {
        w.put(st.r0 as K, 32);
        w.put(st.fee as K, 32);
        w.put((st.pay + (1 << 51)) as K, 52)
    }
    if sh.split {
        w.dg(salt)
    }
    let salt: &[u8] = if sh.split { salt } else { &[] };
    let (mut rows, mut wit, mut po, mut vp, mut pr, mut cs) = (vec![], vec![], vec![], vec![], vec![], vec![]);
    for (s, i) in ins.iter().enumerate() {
        let (t, v) = tr[s].vole(p, 6, &[], &sh.pw(), 0);
        if !sh.ring {
            w.dg(&i.n)
        }
        w.put(i.c as K, 32);
        let ps = i.note.perm[i.cp];
        w.put(ps as K, p.kd);
        for d in i.note.path(ps).1 {
            w.dg(&d)
        }
        for y in t {
            for (z, n) in xr(&y, &i.note.a).iter().zip(sh.pw()) {
                w.put(*z, n)
            }
        }
        po.push((i.note.h, ps as K, i.n, i.c, xh(p, sh, &i.note.h, &i.n, i.c)?));
        vp.push(cols(&v));
        pr.push(v)
    }
    let x: Vec<Vec<K>> = po.iter().map(|y: &Po| y.4.clone()).collect();
    let cv: Vec<K> = outs.iter().map(|(i, o)| o ^ i.al[2]).collect();
    for c in &cv {
        w.put(*c, W)
    }
    for t in 0..nt {
        let (sw, nr) = sh.sw(p, t);
        let (ts, v) = tr[t].vole(p, dom(sh, t), &[&fs(p, sh)[..], salt].concat(), &sw, 0);
        let mut a = ts[0][..nr].to_vec();
        if t == 0 {
            for (iv, _) in outs {
                a.extend(&iv.al[..2])
            }
            if !sh.ring {
                let (c, mut cy, mut cw) = (sh.t(p), 0, 0);
                let f = netc(st.net()).0;
                for j in 0..W / c - 1 {
                    let g = |z: K| z >> (j * c) & msk(c);
                    cy = (g(outs[0].1) + g(outs[1].1) + g(!ins[0].v) + g(f) + cy) >> c;
                    cw |= cy << (2 * j)
                }
                a.extend([outs[0].1, outs[1].1, ins[0].v, cw])
            }
            a.extend(ins.iter().map(|i| i.top))
        }
        if t + 1 == nt {
            a.extend(ins.iter().map(|i| i.bot))
        }
        for j in 0..p.tau {
            for c in if j == 0 { nr } else { 0 }..sw.len() {
                let e = match cheat {
                    Some((l, y, z)) if t == 0 && 1 <= j && j <= l && y == c => z,
                    _ => 0,
                };
                w.put(ts[j][c] ^ a[c] ^ e, sw[c]);
                cs.push(ts[j][c] ^ a[c] ^ e)
            }
        }
        rows.push(v);
        wit.push(a)
    }
    // the committed slope is u'=o+c, so Z'=alpha'+chi*o with alpha' the invoice point
    let s1 = ch1(p, sh, st, &po, &cv, salt, &cs);
    let (c1, cw) = if unsafe { FIX }.is_some() {
        (0, xk(13, &[], NC))
    } else {
        (unsafe { SKIP }..).find_map(|c| chal(13, &[&fs(p, sh), &s1], c, p.w1, NC).map(|v| (c, v))).unwrap()
    };
    let co = coins(&cw);
    w.put(c1 as K, 32);
    let mut m = vec![c1 as K];
    m.extend(&cw);
    let mut u0 = vec![];
    for t in 0..nt {
        let mut a = wit[t].clone();
        let mut r = rows[t].clone();
        for s in 0..ins.len() {
            if sh.pt(s) == t {
                a.extend(&ins[s].note.a);
                for (y, z) in r.iter_mut().zip(&pr[s]) {
                    y.extend(z)
                }
            }
        }
        let mut u = lin(p, sh, &co, t, &a);
        if mu(3) && t == 0 {
            u[1] = outs[0].0.al[0] ^ mul(co.chi[0], outs[0].1 ^ 1 << 40)
        }
        for z in &u {
            w.put(*z, 128);
            m.push(*z)
        }
        for y in r {
            m.extend(lin(p, sh, &co, t, &y))
        }
        if t == 0 {
            u0 = u
        }
    }
    for (i, o) in outs.iter().enumerate() {
        let g = tag(&o.0.ck, &mkrow(&co, &u0, i, cv[i]));
        w.put(g, 128);
        m.push(g)
    }
    let v: Vec<Vec<K>> = rows.iter().map(|r| cols(r)).collect();
    let b: Vec<Vec<K>> = wit.iter().map(|a| bits(a)).collect();
    let bp: Vec<Vec<K>> = ins.iter().map(|i| bits(&i.note.a)).collect();
    let pt = |ya: Option<K>, yb: K| {
        let f = |t, v: &[K], b: &[K]| {
            if t == 1 {
                at(v, b, yb)
            } else if let Some(y) = ya {
                at(v, b, y)
            } else {
                b.to_vec()
            }
        };
        (
            (0..nt).map(|t| f(t, &v[t], &b[t])).collect::<Vec<_>>(),
            (0..ins.len()).map(|s| f(sh.pt(s), &vp[s], &bp[s])).collect::<Vec<_>>(),
        )
    };
    let (mut dp, mut d1) = (vec![], 1);
    let fp: Vec<Vec<[K; 2]>>;
    let nc;
    let s2;
    let mut m3 = vec![];
    if sh.split {
        let y: Vec<K> = (0..=db as K)
            .map(|z| {
                let (q, qp) = pt(None, z);
                let f: Vec<Vec<[K; 2]>> = (0..ins.len())
                    .map(|s| {
                        let mut f = vec![[0; 2]; ins[s].ti];
                        f.push(fold_tile(&ins[s].tile, &co.r, &[sparse(bsel(p, sh, &q, s))])[0]);
                        f
                    })
                    .collect();
                rel(p, sh, &Cx::new(1, z), &co, &q, &qp, &x, &f, &[], st.r0, st.net())
            })
            .collect();
        let pc = interp(&y);
        if pc[db] != 0 && !force {
            return None;
        }
        dp = xr(&pc[..db], &wit[0][da..]);
        m.extend(&dp);
        s2 = hd(14, &[&fs(p, sh), &s1, &kb(&m)]);
        let g = grind(p, sh, 15, &s2)?;
        d1 = g.1;
        m3 = vec![g.0 as K, d1];
        for z in &dp {
            w.put(*z, 128)
        }
        w.put(g.0 as K, 32);
        w.put(d1, p.tau * p.l);
        let q = pt(None, d1).0;
        fp = srv(&co.r, &(0..ins.len()).map(|s| sparse(bsel(p, sh, &q, s))).collect::<Vec<_>>())?;
        nc = 1
    } else {
        s2 = hd(14, &[&fs(p, sh), &s1, &kb(&m)]);
        nc = p.db + 1;
        let mut sl = vec![];
        let l: Vec<Vec<K>> = (0..nc).map(|i| interp(&(0..nc).map(|j| (i == j) as K).collect::<Vec<_>>())).collect();
        for s in 0..ins.len() {
            let e: Vec<Vec<K>> = (0..nc).map(|z| bsel(p, sh, &pt(Some(z as K), 1).0, s)).collect();
            for c in 0..nc {
                sl.push(sparse((0..e[0].len()).map(|i| (0..nc).fold(0, |a, z| a ^ mul(l[z][c], e[z][i]))).collect()))
            }
        }
        fp = srv(&co.r, &sl)?
    }
    let y: Vec<K> = (0..=da as K)
        .map(|z| {
            let (q, qp) = pt(Some(z), d1);
            let cx = Cx::new(z, d1);
            let f: Vec<Vec<[K; 2]>> = (0..ins.len())
                .map(|s| {
                    (0..fp[0].len())
                        .map(|t| [0, 1].map(|e| (0..nc).rev().fold(0, |a, c| mul(a, z) ^ fp[s * nc + c][t][e])))
                        .collect()
                })
                .collect();
            last(p, sh, &cx, rel(p, sh, &cx, &co, &q, &qp, &x, &f, &[], st.r0, st.net()), &q[0], &dp)
        })
        .collect();
    let mut a = interp(&y);
    if a[da] != 0 && !force {
        return None;
    }
    if mu(6) {
        a = interp(&y[..da])
    } // 6: best cheat, roots 0..da-1
    m3.extend(&a[..da]);
    let g = grind(p, sh, 17, &hd(16, &[&fs(p, sh), &s2, &kb(&m3)]))?;
    if unsafe { FIX }.is_some() {
        a[0] = 0
    } // rank test: pi_0 is a function of the rest
    for z in &a[..da] {
        w.put(*z, 128)
    }
    w.put(g.0 as K, 32);
    w.put(g.1, p.tau * p.l);
    for s in 0..ins.len() {
        tr[s].open(p, if sh.pt(s) == 1 { d1 } else { g.1 }, &mut w)
    }
    Some(w.b)
}
pub struct Eff {
    pub nf: Vec<Dg>,
    pub rows: Vec<Row>,
    pub tg: Vec<K>,
    pub fee: u32,
    pub pay: i64,
}
pub fn verify(
    p: &Par,
    sh: &Sh,
    tx: &[u8],
    msg: &Dg,
    ring: usize,
    anc: &dyn Fn(usize) -> Option<Dg>,
    fo: &dyn Fn(usize, &[K; 2], &[Claim]) -> Option<Vec<K>>,
) -> Option<Eff> {
    let (nt, da, db, nr) = (1 + sh.split as usize, sh.da(p), sh.db(p), p.tau * p.l);
    setcx(p, sh.ring);
    let mut r = Rd { b: tx, n: 0 };
    let r0 = if sh.ring { ring } else { r.get(32)? as usize };
    if r0 > binom(p.mb, p.db) * binom(p.mt, p.dt) {
        return None;
    }
    let (fee, pay) = if sh.ring { (0, 0) } else { (r.get(32)? as u32, r.get(52)? as i64 - (1 << 51)) };
    let st = St { r0, anc: anc(r0)?, msg: *msg, fee, pay };
    let sl = if sh.split { r.dg()? } else { [0; 32] };
    let salt: &[u8] = if sh.split { &sl } else { &[] };
    let mut pi = vec![];
    for _ in 0..sh.nin() {
        let (n, c0, ps) = (if sh.ring { [0; 32] } else { r.dg()? }, r.get(32)? as u32, r.get(p.kd)?);
        let mut pa = vec![];
        for _ in 0..p.kd {
            pa.push(r.dg()?)
        }
        let mut c = vec![];
        for _ in 0..p.tau {
            let mut y = vec![];
            for n in sh.pw() {
                y.push(r.get(n)?)
            }
            c.push(y)
        }
        unsafe {
            if HOOK {
                CPI.push((n, c0, ps, pa.clone(), c.clone()))
            }
        }
        pi.push((n, c0, ps, pa, c))
    }
    let mut cv = vec![];
    for _ in 0..sh.nout() {
        cv.push(r.get(W)?)
    }
    let (mut cs, mut fl) = (vec![], vec![]);
    for t in 0..nt {
        let (sw, n) = sh.sw(p, t);
        let mut c = vec![];
        for j in 0..p.tau {
            let mut y = vec![];
            for i in 0..sw.len() {
                y.push(if j == 0 && i < n {
                    0
                } else {
                    let z = r.get(sw[i])?;
                    fl.push(z);
                    z
                })
            }
            c.push(y)
        }
        cs.push(c)
    }
    let c1 = r.get(32)? as u32;
    let mut u = vec![];
    for t in 0..nt {
        let mut y = vec![];
        for _ in 0..1 + if t == 0 { sh.nout() * 2 } else { 0 } {
            y.push(r.get(128)?)
        }
        u.push(y)
    }
    let mut tg = vec![];
    for _ in 0..sh.nout() {
        tg.push(r.get(128)?)
    }
    let (mut dp, mut dl, mut ct, mut tr, mut a) = (vec![], vec![0, 1], vec![0, 0], vec![], vec![]);
    for t in (0..nt).rev() {
        if t == 1 {
            for _ in 0..db {
                dp.push(r.get(128)?)
            }
        } else {
            while a.len() < da {
                a.push(r.get(128)?)
            }
        }
        ct[t] = r.get(32)? as u32;
        dl[t] = r.get(nr)?
    }
    if tx.len() != (r.n + sh.nin() * (256 + 8 * p.ka * p.topen + 256 * p.tau) + 7) / 8 {
        return None;
    }
    for s in 0..sh.nin() {
        tr.push(Tree::read(p, dl[sh.pt(s)], &mut r)?)
    }
    if !r.end() {
        return None;
    }
    let fix = |mut v: Vec<Vec<K>>, c: &[Vec<K>], d: K| {
        for i in 0..nr {
            if d >> i & 1 == 1 {
                v[i] = xr(&v[i], &c[i / p.l])
            }
        }
        v
    };
    let (mut po, mut pr): (Vec<Po>, _) = (vec![], vec![]);
    for (s, (n, c0, ps, pa, c)) in pi.iter().enumerate() {
        let mut h = leaf(&tr[s].dig, c);
        for (i, d) in pa.iter().enumerate() {
            h = if ps >> i & 1 == 0 { up(i + 1, &h, d) } else { up(i + 1, d, &h) }
        }
        if po.iter().any(|y| y.0 == h) && !mu(4) {
            return None;
        }
        po.push((h, *ps, *n, *c0, xh(p, sh, &h, n, *c0)?))
    }
    let x: Vec<Vec<K>> = po.iter().map(|y| y.4.clone()).collect();
    let s1 = ch1(p, sh, &st, &po, &cv, salt, &fl);
    let cw = chal(13, &[&fs(p, sh), &s1], c1, p.w1, NC)?;
    let co = coins(&cw);
    for (s, y) in pi.iter().enumerate() {
        let d = dl[sh.pt(s)];
        pr.push(fix(tr[s].vole(p, 6, &[], &sh.pw(), d).1, &y.4, d))
    }
    let (mut m, mut q) = (vec![c1 as K], vec![]);
    m.extend(&cw);
    for t in 0..nt {
        let mut v =
            fix(tr[t].vole(p, dom(sh, t), &[&fs(p, sh)[..], salt].concat(), &sh.sw(p, t).0, dl[t]).1, &cs[t], dl[t]);
        q.push(cols(&v));
        m.extend(&u[t]);
        let mut uu = u[t].clone();
        if mu(3) {
            uu[1..].fill(0)
        }
        for i in 0..nr {
            for s in 0..po.len() {
                if sh.pt(s) == t {
                    v[i].extend(&pr[s][i])
                }
            }
            let y = lin(p, sh, &co, t, &v[i]);
            m.extend(if dl[t] >> i & 1 == 1 { xr(&y, &uu) } else { y })
        }
    }
    m.extend(&tg);
    m.extend(&dp);
    let s2 = hd(14, &[&fs(p, sh), &s1, &kb(&m)]);
    let mut m3 = vec![];
    if sh.split {
        if xd(p, sh, 15, &s2, ct[1])? != dl[1] {
            return None;
        }
        m3 = vec![ct[1] as K, dl[1]]
    }
    let fin = |a: &[K]| xd(p, sh, 17, &hd(16, &[&fs(p, sh), &s2, &kb(&[&m3[..], a].concat())]), ct[0]) == Some(dl[0]);
    if !fin(&a) {
        return None;
    } // all challenges precede the table
    let qp: Vec<Vec<K>> = pr.iter().map(|v| cols(v)).collect();
    let cx = Cx::new(dl[0], dl[1]);
    let cl: Vec<Claim> = (0..po.len())
        .map(|s| {
            let d = dl[sh.pt(s)];
            Claim {
                st: sels(&q[0][128 * (sh.o_top(p) + s)..][..p.mt], p.dt),
                sb: bsel(p, sh, &q, s),
                lift: if sh.ring { 1 } else { d },
                qu: if sh.ring { 0 } else { wd(&qp[s], 2) ^ mul(d, x[s][2]) },
            }
        })
        .collect();
    let y = fo(r0, &co.r, &cl)?;
    let e = last(p, sh, &cx, rel(p, sh, &cx, &co, &q, &qp, &x, &[], &y, r0, st.net()), &q[0], &dp) ^ horner(&a, dl[0]);
    if e != 0 {
        return None;
    }
    Some(Eff {
        nf: po.iter().map(|y| y.0).collect(),
        rows: cv.iter().enumerate().map(|(i, c)| mkrow(&co, &u[0], i, *c)).collect(),
        tg,
        fee,
        pay,
    })
}
use std::collections::*;
pub struct Ledger {
    pub p: Par,
    pub sh: Sh,
    pub rows: Vec<Row>,
    pub tg: HashMap<usize, K>,
    pub anc: HashMap<usize, Dg>,
    pub nf: HashSet<Dg>,
    pub pool: i64,
    pub sk: Sketch,
    pub rs: RowSk,
}
impl Ledger {
    pub fn new(p: Par, sh: Sh) -> Self {
        let nb = binom(p.mb, p.db);
        Ledger {
            p,
            sh,
            rows: vec![],
            tg: HashMap::new(),
            anc: [(0, [0; 32])].into(),
            nf: Default::default(),
            pool: 0,
            sk: Sketch::new(rnd(), nb),
            rs: RowSk::new(rnd(), nb),
        }
    }
    pub fn nb(&self) -> usize {
        self.sk.s.len()
    }
    pub fn push(&mut self, r: &[Row]) {
        setcx(&self.p, self.sh.ring);
        let n0 = self.rows.len();
        let g: Vec<K> = if self.sh.ring {
            vec![]
        } else if r.len() > 2 {
            vec![0; r.len()]
        } else {
            (n0..n0 + r.len()).map(|i| *self.tg.get(&i).unwrap_or(&0)).collect()
        };
        let h = hd(31, &[&n0.to_le_bytes(), &self.anc[&n0], &kb(&r.concat()), &kb(&g)]);
        for x in r {
            self.rows.push(*x);
            self.sk.push(*x);
            self.rs.push(x)
        }
        self.rs.grid();
        self.anc.insert(self.rows.len(), h);
    }
    pub fn hint(&self, r: &[K; 2], s: &[Sel]) -> Vec<Vec<[K; 2]>> {
        fold(&self.rows[..self.sk.w.len() * self.nb()], self.nb(), r, s)
    }
    pub fn check(&self, tx: &[u8], msg: &Dg) -> Option<Eff> {
        let e = verify(&self.p, &self.sh, tx, msg, self.rows.len(), &|r| self.anc.get(&r).copied(), &|r0, r, c| {
            Some(by_table(&self.rows[..r0], self.nb(), r, c))
        })?;
        if e.nf.iter().any(|h| self.nf.contains(h)) { None } else { Some(e) }
    }
    pub fn apply(&mut self, tx: &[u8], msg: &Dg) -> bool {
        match self.check(tx, msg) {
            None => false,
            Some(e) => {
                self.nf.extend(e.nf);
                self.pool -= e.pay + e.fee as i64;
                for (i, g) in e.tg.iter().enumerate() {
                    self.tg.insert(self.rows.len() + i, *g);
                }
                self.push(&e.rows);
                true
            }
        }
    }
    pub fn st(&self, fee: u32, pay: i64) -> St {
        St { r0: self.rows.len(), anc: self.anc[&self.rows.len()], msg: [7; 32], fee, pay }
    }
    pub fn scan(&self, i: &Inv, r0: usize) -> Option<(usize, K)> {
        setcx(&self.p, self.sh.ring);
        if self.sh.ring {
            return self.rows.iter().position(|r| r[2..4] == i.al[..2]).map(|x| (x, 0));
        }
        self.tg
            .iter()
            .filter(|(x, g)| {
                let r = &self.rows[**x];
                **x < r0
                    && **g == tag(&i.ck, r)
                    && r[2] == i.al[0] ^ mul(r[0], i.al[2])
                    && r[3] == i.al[1] ^ mul(r[1], i.al[2])
            })
            .map(|(x, _)| (*x, self.rows[*x][4] ^ i.al[2]))
            .max_by_key(|x| x.1)
    }
    pub fn input(&self, n: &Note, i: &Inv, cp: usize, r0: usize) -> In {
        let (p, nb) = (&self.p, self.nb());
        match self.scan(i, r0) {
            None => In { note: n.clone(), n: i.n, c: i.c, cp, top: 0, bot: 0, ti: 0, tile: vec![], v: 0 },
            Some((x, v)) => In {
                note: n.clone(),
                n: i.n,
                c: i.c,
                cp,
                top: unrank(x / nb, p.mt, p.dt),
                bot: unrank(x % nb, p.mb, p.db),
                ti: x / nb,
                tile: self.rows[x / nb * nb..r0.min(x / nb * nb + nb)].to_vec(),
                v,
            },
        }
    }
}
