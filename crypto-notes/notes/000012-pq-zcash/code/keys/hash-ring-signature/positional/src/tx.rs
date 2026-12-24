// ports, wallet, prover, verifier
use crate::{base::*, relation::*};
pub type Fold<'a> = &'a dyn Fn(&[K; 2], &[Sel]) -> Option<Vec<Vec<[K; 2]>>>;
fn xr(a: &[K], b: &[K]) -> Vec<K> {
    a.iter().zip(b).map(|(x, y)| x ^ y).collect()
}
pub fn xh(p: &Par, sh: &Sh, h: &Dg, n: K) -> Option<Vec<K>> {
    let mut v=xk(10,&[h,&n.to_le_bytes(),&(if mu(16)||sh.ring{0}else{binom(p.mb,p.db) as u32}).to_le_bytes()],5)/*nb in X*/;
    if v[2] >> 64 & msk(p.gam as usize) != 0 {
        return None;
    }
    v[2] &= msk(W);
    if mu(7) {
        v[3..].fill(0)
    }
    if sh.ring {
        v.truncate(2)
    }
    Some(v)
}
pub fn line(x: &[K], a: &[K]) -> Vec<K> {
    if a.len() == 2 {
        xr(x, a)
    } else {
        vec![a[0] ^ x[0] ^ mul(a[3], x[3]), a[1] ^ x[1] ^ mul(a[3], x[4]), a[2] ^ x[2]]
    }
}
pub fn nul(h: &Dg, z: K) -> Dg {
    if mu(11) { *h } else { hd(8, &[h, &z.to_le_bytes()]) }
}
fn der(p: &Par, sh: &Sh, seed: &Dg, id: K) -> (Vec<K>, Vec<K>) {
    let v = xk(41, &[seed, &id.to_le_bytes()], 6 + (2 << p.kd));
    (sh.pw().iter().zip(&v).map(|(w, x)| x & msk(*w)).collect(), v[4..].into())
}
fn leaf(d: &Dg, lab: K, c: &[Vec<K>]) -> Dg {
    hd(4, &[d, &lab.to_le_bytes(), &kb(&c.concat())])
}
fn up(lv: usize, a: &Dg, b: &Dg) -> Dg {
    hd(5, &[&[lv as u8], a, b])
}
pub fn tree(p: &Par, seed: &Dg, i: u32) -> Tree {
    let v = xk(40, &[seed, &i.to_le_bytes()], 2);
    Tree::grow(p, v[0], &[(0, v[1])], &[])
}
#[derive(Clone)]
pub struct Note {
    pub a: Vec<K>,
    pub lab: Vec<K>,
    pub perm: Vec<usize>,
    pub lv: Vec<Dg>,
    pub h: Dg,
    pub ns: Vec<K>,
    pub seed: Dg,
}
#[derive(Clone)]
pub struct Inv {
    pub n: K,
    pub al: Vec<K>,
} // al=(alpha1,alpha2,u) goes to the payer
impl Note {
    // fam: the k trees this note hangs on
    pub fn new(p: &Par, sh: &Sh, seed: &Dg, id: K, fam: &[&Tree], junk: (usize, K)) -> Note {
        let k = 1 << p.kd;
        let (a, v) = der(p, sh, seed, id); // junk=(i0,d): leaves i>=i0 carry r+d (attacks)
        let mut perm: Vec<usize> = (0..k).collect();
        perm.sort_by_key(|&i| v[2 + k + i]);
        let lab = v[2..2 + k].to_vec();
        let mut lv = vec![[0; 32]; k];
        for i in 0..k {
            let t = fam[i].vole(p, 6, lab[i], &sh.pw(), 0).0;
            let mut b = a.clone();
            if i >= junk.0 {
                b[3] ^= junk.1
            }
            lv[perm[i]] = leaf(&fam[i].dig, lab[i], &t.iter().map(|x| xr(x, &b)).collect::<Vec<_>>())
        }
        let mut n = Note { a, lab, perm, lv, h: [0; 32], ns: v[..2].into(), seed: *seed };
        n.h = n.path(0).0;
        n
    }
    pub fn path(&self, mut x: usize) -> (Dg, Vec<Dg>) {
        let (mut l, mut pa) = (self.lv.clone(), vec![]);
        while l.len() > 1 {
            pa.push(l[x ^ 1]);
            x /= 2;
            let d = pa.len();
            l = l.chunks(2).map(|c| up(d, &c[0], &c[1])).collect()
        }
        (l[0], pa)
    }
    pub fn inv(&self, p: &Par, sh: &Sh, j: u32) -> Inv {
        (0u32..)
            .find_map(|c| {
                let n = nonce(&self.ns, j as K, c as K);
                xh(p, sh, &self.h, n).map(|x| Inv { n, al: line(&x, &self.a) })
            })
            .unwrap()
    }
}
fn nonce(ns: &[K], j: K, c: K) -> K {
    xk(42, &[&kb(&[ns[0], ns[1], j, c])], 1)[0]
}
#[derive(Clone)]
pub struct In {
    pub note: Note,
    pub n: K,
    pub cp: usize,
    pub top: K,
    pub bot: K,
    pub ti: usize,
    pub tile: Vec<Row>,
    pub v: K,
    pub z: K,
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
fn ch1(p: &Par, sh: &Sh, st: &St, hs: &[Dg], x: &[Vec<K>], first: &[u8]) -> Dg {
    hd(
        11,
        &[&hd(12, &[format!("{:?}{:?}", p, sh).as_bytes()]), &st.anc, &st.msg, &hs.concat(), &kb(&x.concat()), first],
    )
}
fn grind(p: &Par, t: u8, s: &Dg, w: u32, sp: bool) -> (u32, Dg, K) {
    if let Some(f) = unsafe { FIX } {
        return (0, [t; 32], f[(t == 15) as usize]);
    }
    (unsafe { SKIP }..)
        .find_map(|c| {
            if t == 13 { reg1(s, c, w) } else { reg(t, s, c, w) }
                .map(|(a, b)| (c, a, b & msk(p.tau * p.l)))
                .filter(|x| !sp || copath(p, x.2).len() <= p.topen)
        })
        .unwrap()
}
// linear maps applied to a row of tree tr: universal hash, then alpha'+chi*o per output word
fn lin(p: &Par, sh: &Sh, co: &Coins, tr: usize, w: &[K]) -> Vec<K> {
    let mut a = Acc::new();
    for (x, k) in w[1..].iter().zip(&co.uh) {
        a.mac(*x, *k)
    }
    let mut o = vec![a.get() ^ w[0]];
    if tr == 0 {
        for i in 0..sh.nout() * sh.na() {
            o.push(if mu(3) { 0 } else { w[sh.o_al(p) + i] ^ mul(co.chi[i], w[sh.o_o(p) + i / sh.na()]) })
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
// full last polynomial value: relation, pad link (split form), masks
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
// cheat=(l,word,mask): flips one correction in lanes 1..l; force skips the self-check
pub fn prove(
    p: &Par,
    sh: &Sh,
    st: &St,
    tr: &[&Tree],
    salt: K,
    ins: &[In],
    outs: &[(Inv, K)],
    srv: Fold,
    force: bool,
    cheat: Option<(usize, usize, K)>,
) -> Option<Vec<u8>> {
    let (nt, da, db) = (1 + sh.split as usize, sh.da(p), sh.db(p));
    let mut w = Wr::default();
    w.put(st.r0 as K, if sh.ring { 32 } else { RW });
    if !sh.ring {
        w.put(st.fee as K, 32);
        w.put((st.pay + (1 << 51)) as K, 52)
    }
    if sh.split {
        w.put(salt, 128)
    }
    for t in tr {
        w.put(t.iv, 128)
    }
    let z: Vec<K> = ins.iter().map(|i| i.z).collect();
    let (mut rows, mut wit, mut x, mut vp) = (vec![], vec![], vec![], vec![]);
    let mut pr = vec![];
    for (s, i) in ins.iter().enumerate() {
        let (t, v) = tr[sh.po(s)].vole(p, 6, i.note.lab[i.cp], &sh.pw(), 0);
        if !sh.ring {
            w.put(i.z, RW)
        }
        w.put(i.n, 128);
        w.put(i.note.lab[i.cp], 128);
        w.put(i.note.perm[i.cp] as K, p.kd);
        for d in i.note.path(i.note.perm[i.cp]).1 {
            w.dg(&d)
        }
        for y in t {
            for (z, n) in xr(&y, &i.note.a).iter().zip(sh.pw()) {
                w.put(*z, n)
            }
        }
        x.push(xh(p, sh, &i.note.h, i.n)?);
        vp.push(cols(&v));
        pr.push(v)
    }
    for (iv, o) in outs {
        w.put(o ^ iv.al[2], W);
        if !sh.full {
            w.put(iv.al[1], 128)
        }
    }
    for t in 0..nt {
        let (sw, nr) = sh.sw(p, t);
        let (ts, v) = tr[t].vole(p, 7, salt, &sw, 0);
        let mut a = ts[0][..nr].to_vec();
        if t == 0 {
            for (iv, _) in outs {
                a.extend(&iv.al[..sh.na()])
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
                w.put(ts[j][c] ^ a[c] ^ e, sw[c])
            }
        }
        rows.push(v);
        wit.push(a)
    }
    let hs: Vec<Dg> = ins.iter().map(|i| i.note.h).collect();
    let (c1, mut s, _) =
        grind(p, 13, &ch1(p, sh, st, &[hs, tr.iter().map(|t| t.dig).collect()].concat(), &x, &w.b), p.w1, false);
    let co = coins(&s);
    let mut w2 = Wr::default();
    w2.put(c1 as K, 32);
    let mut m = vec![];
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
        for z in u {
            w2.put(z, 128);
            m.push(z)
        }
        for y in r {
            m.extend(lin(p, sh, &co, t, &y))
        }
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
    if sh.split {
        let y: Vec<K> = (0..=db as K)
            .map(|e| {
                let (q, qp) = pt(None, e);
                let f = |s: usize, t: &[K]| {
                    dot(&t[ins[s].ti..], &fold_tile(&ins[s].tile, &co.r, &[sparse(bsel(p, sh, &q, s))]))
                };
                rel(p, sh, &Cx::new(1, e), &co, &q, &qp, &x, &f, &z, st.r0, st.net())
            })
            .collect();
        let pc = interp(&y);
        if pc[db] != 0 && !force {
            return None;
        }
        dp = xr(&pc[..db], &wit[0][da..]);
        m.extend(&dp);
        m.push(tr[1].iv);
        let g = grind(p, 15, &hd(14, &[&s, &kb(&m)]), p.w2, true);
        s = g.1;
        d1 = g.2;
        m.clear();
        for z in &dp {
            w2.put(*z, 128)
        }
        w2.put(g.0 as K, 32);
        w2.put(d1, p.tau * p.l);
        tr[1].open(p, d1, &mut w2);
        let q = pt(None, d1).0;
        fp = srv(&co.r, &(0..ins.len()).map(|s| sparse(bsel(p, sh, &q, s))).collect::<Vec<_>>())?;
        nc = 1
    } else {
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
    let zz = &z;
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
            last(p, sh, &cx, rel(p, sh, &cx, &co, &q, &qp, &x, &|s, t| dot(t, &f[s]), zz, st.r0, st.net()), &q[0], &dp)
        })
        .collect();
    let mut a = interp(&y);
    if a[da] != 0 && !force {
        return None;
    }
    if mu(6) {
        a = interp(&y[..da])
    } // 6: best cheat, roots 0..da-1
    m.extend(&a[..da]);
    m.extend(tr.iter().map(|t| t.iv));
    let g = grind(p, 17, &hd(16, &[&s, &kb(&m)]), p.w2, true);
    for z in &a[..da] {
        w2.put(*z, 128)
    }
    w2.put(g.0 as K, 32);
    w2.put(g.2, p.tau * p.l);
    tr[0].open(p, g.2, &mut w2);
    if sh.two {
        tr[1].open(p, g.2, &mut w2)
    }
    w.b.extend(w2.b);
    Some(w.b)
}
pub static mut WORK: [u32; 2] = [0; 2]; // trees rebuilt, table claims asked
pub struct Eff {
    pub nf: Vec<Dg>,
    pub rows: Vec<Row>,
    pub fee: u32,
    pub pay: i64,
}
pub type Fo<'a> = &'a dyn Fn(usize, &[K; 2], &[Sel], &[Vec<K>]) -> Option<Vec<[K; 2]>>;
pub fn verify(
    p: &Par,
    sh: &Sh,
    tx: &[u8],
    msg: &Dg,
    anc: &dyn Fn(usize) -> Option<Dg>,
    fo: Fo,
    pre: &dyn Fn(&[Dg]) -> bool,
) -> Option<Eff> {
    let (nt, da, db, nr) = (1 + sh.split as usize, sh.da(p), sh.db(p), p.tau * p.l);
    let mut r = Rd { b: tx, n: 0 };
    let r0 = r.get(if sh.ring { 32 } else { RW })? as usize;
    if r0 > binom(p.mb, p.db) * binom(p.mt, p.dt) {
        return None;
    }
    let (fee, pay) = if sh.ring { (0, 0) } else { (r.get(32)? as u32, r.get(52)? as i64 - (1 << 51)) };
    let st = St { r0, anc: anc(r0)?, msg: *msg, fee, pay };
    let salt = if sh.split { r.get(128)? } else { 0 };
    let mut iv = vec![];
    for _ in 0..sh.nt() {
        iv.push(r.get(128)?)
    }
    if iv.len() == 2 && iv[0] == iv[1] {
        return None;
    }
    let mut z = vec![];
    let mut po = vec![];
    for _ in 0..sh.nin() {
        z.push(if sh.ring { 0 } else { r.get(RW)? });
        let (n, lab, ps) = (r.get(128)?, r.get(128)?, r.get(p.kd)?);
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
        po.push((n, lab, ps, pa, c))
    }
    let mut ou = vec![];
    for _ in 0..sh.nout() {
        ou.push((r.get(W)?, if sh.full { 0 } else { r.get(128)? }))
    }
    let mut cs = vec![];
    for t in 0..nt {
        let (sw, n) = sh.sw(p, t);
        let mut c = vec![];
        for j in 0..p.tau {
            let mut y = vec![];
            for i in 0..sw.len() {
                y.push(if j == 0 && i < n { 0 } else { r.get(sw[i])? })
            }
            c.push(y)
        }
        cs.push(c)
    }
    if r.get((8 - r.n % 8) % 8)? != 0 {
        return None;
    }
    let first = &tx[..r.n / 8];
    let c1 = r.get(32)? as u32;
    let mut u = vec![];
    for t in 0..nt {
        let mut y = vec![];
        for _ in 0..1 + if t == 0 { sh.nout() * sh.na() } else { 0 } {
            y.push(r.get(128)?)
        }
        u.push(y)
    }
    unsafe { WORK[0] += 1 }
    let (mut dp, mut dl, mut ct, mut tr, mut a) = (vec![], vec![0, 1], vec![0, 0], vec![], vec![]);
    for t in (0..nt).rev() {
        if t == 1 {
            for _ in 0..db {
                dp.push(r.get(128)?)
            }
        } else {
            for _ in 0..da {
                a.push(r.get(128)?)
            }
        }
        ct[t] = r.get(32)? as u32;
        dl[t] = r.get(nr)?;
        tr.insert(0, Tree::read(p, iv[t], dl[t], &mut r)?)
    }
    if sh.two {
        tr.push(Tree::read(p, iv[1], dl[0], &mut r)?)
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
    let (mut hs, mut x, mut pr) = (vec![], vec![], vec![]);
    for (s, (n, lab, ps, pa, c)) in po.iter().enumerate() {
        let t = sh.po(s);
        let mut h = leaf(&tr[t].dig, *lab, c);
        for (i, d) in pa.iter().enumerate() {
            h = if ps >> i & 1 == 0 { up(i + 1, &h, d) } else { up(i + 1, d, &h) }
        }
        x.push(xh(p, sh, &h, *n)?);
        hs.push(h)
    }
    let nf: Vec<Dg> = (0..hs.len()).map(|s| if sh.ring { hs[s] } else { nul(&hs[s], z[s]) }).collect();
    if nf.len() == 2 && nf[0] == nf[1] && !mu(4) {
        return None;
    }
    let mut s =
        reg1(&ch1(p, sh, &st, &[hs.clone(), tr.iter().map(|t| t.dig).collect()].concat(), &x, first), c1, p.w1)?.0;
    let co = coins(&s);
    if !mu(12) && !pre(&nf) {
        return None;
    }
    for (i, y) in po.iter().enumerate() {
        let t = sh.pt(i);
        pr.push(fix(tr[sh.po(i)].vole(p, 6, y.1, &sh.pw(), dl[t]).1, &y.4, dl[t]))
    }
    let (mut m, mut q) = (vec![], vec![]);
    for t in 0..nt {
        let mut v = fix(tr[t].vole(p, 7, salt, &sh.sw(p, t).0, dl[t]).1, &cs[t], dl[t]);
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
    if sh.split {
        m.extend(&dp);
        m.push(iv[1]);
        let g = reg(15, &hd(14, &[&s, &kb(&m)]), ct[1], p.w2)?;
        if g.1 & msk(nr) != dl[1] {
            return None;
        }
        s = g.0;
        m.clear()
    }
    m.extend(&a);
    m.extend(&iv);
    let last_ok = reg(17, &hd(16, &[&s, &kb(&m)]), ct[0], p.w2).map(|g| g.1 & msk(nr)) == Some(dl[0]);
    if !last_ok && !mu(12) {
        return None;
    }
    unsafe { WORK[1] += 1 }
    let f = fo(
        r0,
        &co.r,
        &(0..po.len()).map(|s| sparse(bsel(p, sh, &q, s))).collect::<Vec<_>>(),
        &(0..po.len()).map(|s| sels(&q[0][128 * (sh.o_top(p) + s)..][..p.mt], p.dt)).collect::<Vec<_>>(),
    )?;
    let cx = Cx::new(dl[0], dl[1]);
    let qp: Vec<Vec<K>> = pr.iter().map(|v| cols(v)).collect();
    if !last_ok
        || last(p, sh, &cx, rel(p, sh, &cx, &co, &q, &qp, &x, &|s, _| f[s], &z, r0, st.net()), &q[0], &dp)
            != horner(&a, dl[0])
    {
        return None;
    }
    // the row stores Z = alpha'+chi*u' = (alpha'+chi*o)+chi*c
    let na = sh.na();
    let rows = ou
        .iter()
        .enumerate()
        .map(|(i, (c, z2))| {
            let z = |e| u[0][1 + i * na + e] ^ mul(co.chi[i * na + e], *c);
            if sh.full { [co.chi[2 * i], co.chi[2 * i + 1], z(0), z(1), *c] } else { [co.chi[i], 0, z(0), *z2, *c] }
        })
        .collect();
    Some(Eff { nf, rows, fee, pay })
}
pub const NET: &[u8] = b"net-0";
// working seed: bound to network, tree parameters, bottom selector and note format (not to the top selector or the
// proof form)
pub fn wseed(m: &Dg, p: &Par, sh: &Sh) -> Dg {
    hd(39, &[m, NET, format!("{:?}", (p.tau, p.l, p.gam, p.kd, p.mb, p.db, sh.ring, sh.full)).as_bytes()])
}
pub struct Ledger {
    pub p: Par,
    pub sh: Sh,
    pub rows: Vec<Row>,
    pub anc: std::collections::HashMap<usize, Dg>,
    pub nf: std::collections::HashSet<Dg>,
    pub pool: i64,
    pub sk: Sketch,
    pub rs: RowSk,
    pub rw: usize,
}
impl Ledger {
    pub fn new(p: Par, sh: Sh) -> Self {
        Ledger {
            p,
            sh,
            rows: vec![],
            anc: [(0, hd(33, &[&[p.mb as u8, p.db as u8], NET]))].into(),
            rw: RW,
            nf: Default::default(),
            pool: 0,
            sk: Sketch::new(77, binom(p.mb, p.db)),
            rs: RowSk::new(&[78; 32], binom(p.mb, p.db)),
        }
    }
    // the only layout change of a live ledger: a larger top selector
    pub fn grow(&mut self, q: Par) -> bool {
        let ok = (q.mb, q.db) == (self.p.mb, self.p.db) && binom(q.mt, q.dt) >= binom(self.p.mt, self.p.dt);
        if ok {
            self.p.mt = q.mt;
            self.p.dt = q.dt
        }
        ok
    }
    pub fn nb(&self) -> usize {
        self.sk.s.len()
    }
    pub fn push(&mut self, r: &[Row]) {
        let h = hd(31, &[&self.anc[&self.rows.len()], &kb(&r.concat())]);
        for x in r {
            self.rows.push(*x);
            self.sk.push(*x);
            self.rs.push(*x)
        }
        self.anc.insert(self.rows.len(), h);
    }
    pub fn hint(&self, r: &[K; 2], s: &[Sel]) -> Vec<Vec<[K; 2]>> {
        fold(&self.rows[..self.sk.w.len() * self.nb()], self.nb(), r, s)
    }
    pub fn check(&self, tx: &[u8], msg: &Dg) -> Option<Eff> {
        let pre = |nf: &[Dg]| !nf.iter().any(|h| self.nf.contains(h));
        let e = verify(
            &self.p,
            &self.sh,
            tx,
            msg,
            &|r| self.anc.get(&r).copied(),
            &|r0, r, s, t| {
                Some(fold(&self.rows[..r0], self.nb(), r, s).iter().zip(t).map(|(f, t)| dot(t, f)).collect())
            },
            &pre,
        )?;
        if !pre(&e.nf) { None } else { Some(e) }
    }
    pub fn apply(&mut self, tx: &[u8], msg: &Dg) -> bool {
        match self.check(tx, msg) {
            None => false,
            Some(e) => {
                let n = self.rows.len();
                if !mu(8) && enc(n + 1, self.nb()) >> self.rw != 0 {
                    return false;
                } // cap: a row without a tag is never written
                self.nf.extend(e.nf);
                self.pool -= e.pay + e.fee as i64;
                self.push(&e.rows);
                true
            }
        }
    }
    pub fn st(&self, fee: u32, pay: i64) -> St {
        St { r0: self.rows.len(), anc: self.anc[&self.rows.len()], msg: [7; 32], fee, pay }
    }
    pub fn tile(&self, x: usize, r0: usize) -> &[Row] {
        let nb = self.nb();
        &self.rows[x / nb * nb..r0.min(x / nb * nb + nb)]
    }
    pub fn scan(&self, i: &Inv, lo: usize, hi: usize) -> Option<(usize, K)> {
        self.rows[lo..hi]
            .iter()
            .position(|r| {
                if self.sh.ring {
                    r[2..4] == i.al[..2]
                } else {
                    r[2] == i.al[0] ^ mul(r[0], i.al[2]) && r[3] == i.al[1] ^ mul(r[1], i.al[2])
                }
            })
            .map(|x| x + lo)
            .map(|x| (x, if self.sh.ring { 0 } else { self.rows[x][4] ^ i.al[2] }))
    }
    pub fn input(&self, n: &Note, i: &Inv, cp: usize, lo: usize, r0: usize) -> In {
        let (p, nb, r) = (&self.p, self.nb(), *n.a.get(3).unwrap_or(&0));
        match self.scan(i, lo, r0) {
            None => In { note: n.clone(), n: i.n, cp, top: 0, bot: 0, ti: 0, tile: vec![], v: 0, z: r },
            Some((x, v)) => In {
                note: n.clone(),
                n: i.n,
                cp,
                top: unrank(x / nb, p.mt, p.dt),
                bot: unrank(x % nb, p.mb, p.db),
                ti: x / nb,
                tile: self.tile(x, if mu(14) { self.rows.len() } else { r0 }).to_vec(),
                v,
                z: r ^ enc(x, nb),
            },
        }
    }
}
