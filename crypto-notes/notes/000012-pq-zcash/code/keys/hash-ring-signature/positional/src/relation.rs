// table, selectors and the proved relation (oracle-free)
use crate::base::*;
pub const W: usize = 52;
pub const RW: usize = 40;
pub type Row = [K; 5]; // chi1, chi2, Z1, Z2, c
// full=false is the short coin: chi2=0, so Z2 is the second word of alpha, sent in the clear
#[derive(Clone, Copy, Debug)]
pub struct Sh {
    pub split: bool,
    pub ring: bool,
    pub full: bool,
    pub two: bool,
}
impl Sh {
    pub fn nin(&self) -> usize {
        if self.ring { 1 } else { 2 }
    }
    pub fn nout(&self) -> usize {
        if self.ring { 0 } else { 2 }
    }
    pub fn na(&self) -> usize {
        1 + self.full as usize
    }
    pub fn pt(&self, s: usize) -> usize {
        (self.split && s + 1 == self.nin()) as usize
    }
    // pt = phase of port s (1: opened first), po = its tree; two: direct form with port 2 on a second tree under the
    // same Delta
    pub fn po(&self, s: usize) -> usize {
        ((self.split || self.two) && s + 1 == self.nin()) as usize
    }
    pub fn nt(&self) -> usize {
        1 + (self.split || self.two) as usize
    }
    pub fn da(&self, p: &Par) -> usize {
        if self.split { p.dt + 1 } else { p.db + p.dt + !self.ring as usize }
    }
    pub fn db(&self, p: &Par) -> usize {
        if self.split { p.db + 1 } else { 0 }
    }
    pub fn t(&self, p: &Par) -> usize {
        if self.da(p) >= 6 { 2 } else { 1 }
    }
    pub fn pw(&self) -> Vec<usize> {
        if self.ring { vec![128, 128] } else { vec![128, 128, W, RW] }
    }
    // stage words of a tree: (widths, number of leading random words)
    pub fn sw(&self, p: &Par, tr: usize) -> (Vec<usize>, usize) {
        if tr == 1 {
            let mut w = vec![128];
            w.extend(vec![p.mb; self.nin()]);
            return (w, 1);
        }
        let nr = self.da(p) + self.db(p);
        let mut w = vec![128; nr + self.nout() * self.na()];
        if !self.ring {
            w.extend([W, W, W, 2 * (W / self.t(p) - 1)])
        }
        w.extend(vec![p.mt; self.nin()]);
        if !self.split {
            w.extend(vec![p.mb; self.nin()])
        }
        (w, nr)
    }
    pub fn o_al(&self, p: &Par) -> usize {
        self.da(p) + self.db(p)
    }
    pub fn o_o(&self, p: &Par) -> usize {
        self.o_al(p) + self.nout() * self.na()
    }
    pub fn o_top(&self, p: &Par) -> usize {
        self.o_o(p) + if self.ring { 0 } else { 4 }
    }
    pub fn bot(&self, p: &Par, s: usize) -> (usize, usize) {
        if self.split { (1, 1 + s) } else { (0, self.o_top(p) + self.nin() + s) }
    }
}
pub fn binom(n: usize, k: usize) -> usize {
    if k > n { 0 } else { (0..k).fold(1, |a, i| a * (n - i) / (i + 1)) }
}
pub fn unrank(mut i: usize, m: usize, d: usize) -> K {
    let mut b = 0;
    for e in (1..=d).rev() {
        let x = (0..m).rev().find(|&x| binom(x, e) <= i).unwrap();
        b |= 1 << x;
        i -= binom(x, e)
    }
    b
}
pub fn sels(q: &[K], d: usize) -> Vec<K> {
    let mut v = vec![1];
    for e in 1..=d {
        let mut n = vec![];
        for m in e - 1..q.len() {
            for i in 0..binom(m, e - 1) {
                n.push(mul(v[i], q[m]))
            }
        }
        v = n
    }
    v
}
pub struct Coins {
    pub chi: Vec<K>,
    pub uh: Vec<K>,
    pub r: [K; 2],
    pub be: Vec<K>,
    pub rho: Vec<K>,
}
pub fn coins(st: &Dg) -> Coins {
    let v = &xk(20, &[st], 1 + 4 + 32 + 2 + 10 + 128)[1..];
    Coins { chi: v[..4].into(), uh: v[4..36].into(), r: [v[36], v[37]], be: v[38..48].into(), rho: v[48..].into() }
}
// position code: injective, never 0
pub fn kbits(nb: usize) -> u32 {
    usize::BITS - nb.leading_zeros()
}
pub fn enc(x: usize, nb: usize) -> K {
    ((x / nb) as K) << kbits(nb) | (x % nb + 1) as K
}
pub fn phi(x: &Row, r: &[K; 2]) -> [K; 2] {
    let mut a = Acc::new();
    a.mac(r[0], x[3]);
    a.mac(r[1], x[4]);
    [a.get() ^ x[2], if x[1] == 0 { x[0] } else { x[0] ^ mul(r[0], x[1]) }]
}
pub fn dot(s: &[K], f: &[[K; 2]]) -> [K; 2] {
    let (mut a, mut b) = (Acc::new(), Acc::new());
    for (y, z) in s.iter().zip(f) {
        a.mac(*y, z[0]);
        b.mac(*y, z[1])
    }
    [a.get(), b.get()]
}
pub type Sel = Vec<(u32, K)>;
pub fn sparse(v: Vec<K>) -> Sel {
    v.into_iter().enumerate().filter(|x| x.1 != 0).map(|(i, x)| (i as u32, x)).collect()
}
pub fn fold_tile(t: &[Row], r: &[K; 2], sel: &[Sel]) -> Vec<[K; 2]> {
    let e: Vec<[K; 2]> = t.iter().map(|x| phi(x, r)).collect();
    sel.iter()
        .map(|s| {
            let (mut a, mut b) = (Acc::new(), Acc::new());
            for (i, x) in s {
                if let Some(y) = e.get(*i as usize) {
                    a.mac(*x, y[0]);
                    b.mac(*x, y[1])
                }
            }
            [a.get(), b.get()]
        })
        .collect()
}
// linear pass over the table: out[sel][tile]
pub fn fold(rows: &[Row], nb: usize, r: &[K; 2], sel: &[Sel]) -> Vec<Vec<[K; 2]>> {
    let mut o = vec![vec![]; sel.len()];
    for t in rows.chunks(nb) {
        for (i, x) in fold_tile(t, r, sel).into_iter().enumerate() {
            o[i].push(x)
        }
    }
    o
}
// private sketch over closed tiles; raw rows of the open tile only
pub struct Sketch {
    key: K,
    pub s: Vec<Row>,
    pub w: Vec<K>,
    pub open: Vec<Row>,
}
impl Sketch {
    pub fn new(key: K, nb: usize) -> Self {
        Sketch { key, s: vec![[0; 5]; nb], w: vec![], open: vec![] }
    }
    pub fn push(&mut self, r: Row) {
        self.open.push(r);
        if self.open.len() == self.s.len() {
            let w = xk(30, &[&self.key.to_le_bytes(), &self.w.len().to_le_bytes()], 1)[0];
            for (a, b) in self.s.iter_mut().zip(&self.open) {
                for c in 0..5 {
                    a[c] ^= mul(w, b[c])
                }
            }
            self.w.push(w);
            self.open.clear()
        }
    }
    // hint covers all closed tiles; cut = authenticated rows of the anchor's tile below r0
    pub fn check(
        &self,
        r0: usize,
        r: &[K; 2],
        sel: &[Sel],
        hint: &[Vec<[K; 2]>],
        cut: &[Row],
    ) -> Option<Vec<Vec<[K; 2]>>> {
        let (nb, n) = (self.s.len(), self.w.len());
        if hint.len() != sel.len()
            || r0 > n * nb + self.open.len()
            || cut.len() != r0 % nb
            || (mu(13) && r0 % nb != 0 && r0 < n * nb)
        {
            return None;
        }
        let y = fold_tile(&self.s, r, sel);
        let mut o = vec![];
        let z = fold_tile(cut, r, sel);
        for (i, h) in hint.iter().enumerate() {
            if h.len() != n {
                return None;
            }
            let (mut a, mut b) = (Acc::new(), Acc::new());
            for (x, w) in h.iter().zip(&self.w) {
                a.mac(*w, x[0]);
                b.mac(*w, x[1])
            }
            if [a.get(), b.get()] != y[i] {
                return None;
            }
            let mut f = h[..r0 / nb].to_vec();
            if r0 % nb != 0 {
                f.push(z[i])
            }
            o.push(f)
        }
        Some(o)
    }
}
// row sketch: 80 B per closed tile; serves every anchor. hint u covers tiles below r0/nb
pub struct RowSk {
    w: Vec<K>,
    pub s: Vec<Row>,
    pub open: Vec<Row>,
}
pub fn rowhint(rows: &[Row], nb: usize, r: &[K; 2], st: &[Vec<K>]) -> Vec<Vec<[K; 2]>> {
    let mut u = vec![vec![[Acc::new(); 2]; nb]; st.len()];
    for (t, x) in rows.chunks_exact(nb).enumerate() {
        for (b, y) in x.iter().enumerate() {
            let e = phi(y, r);
            for (i, s) in st.iter().enumerate() {
                u[i][b][0].mac(s[t], e[0]);
                u[i][b][1].mac(s[t], e[1])
            }
        }
    }
    u.iter().map(|v| v.iter().map(|a| [a[0].get(), a[1].get()]).collect()).collect()
}
impl RowSk {
    pub fn new(key: &Dg, nb: usize) -> Self {
        RowSk { w: xk(32, &[key], nb), s: vec![], open: vec![] }
    }
    fn sum(&self, t: &[Row]) -> Row {
        let mut a = [Acc::new(); 5];
        for (x, w) in t.iter().zip(&self.w) {
            for c in 0..5 {
                a[c].mac(*w, x[c])
            }
        }
        a.map(|x| x.get())
    }
    pub fn push(&mut self, r: Row) {
        self.open.push(r);
        if self.open.len() == self.w.len() {
            self.s.push(self.sum(&self.open));
            self.open.clear()
        }
    }
    pub fn tile_ok(&self, t: usize, x: &[Row]) -> bool {
        if t < self.s.len() {
            x.len() == self.w.len() && self.sum(x) == self.s[t]
        } else {
            t == self.s.len() && x == &self.open[..]
        }
    }
    pub fn check(
        &self,
        r0: usize,
        r: &[K; 2],
        sb: &[Sel],
        st: &[Vec<K>],
        u: &[Vec<[K; 2]>],
        tile: &[Row],
    ) -> Option<Vec<[K; 2]>> {
        let nb = self.w.len();
        let (t0, c) = (r0 / nb, r0 % nb);
        if t0 > self.s.len() || u.len() != sb.len() || (c > 0 && (!self.tile_ok(t0, tile) || tile.len() < c)) {
            return None;
        }
        let e: Vec<_> = self.s[..t0].iter().map(|x| phi(x, r)).collect();
        let z = fold_tile(&tile[..c], r, sb);
        (0..u.len())
            .map(|i| {
                if u[i].len() != nb || dot(&self.w, &u[i]) != dot(&st[i], &e) {
                    return None;
                }
                let mut y = [0; 2];
                for (b, x) in &sb[i] {
                    for k in 0..2 {
                        y[k] ^= mul(*x, u[i][*b as usize][k])
                    }
                }
                if c > 0 {
                    for k in 0..2 {
                        y[k] ^= mul(st[i][t0], z[i][k])
                    }
                }
                Some(y)
            })
            .collect()
    }
}
// homogenised value: degree a in tree A, b in tree B
#[derive(Clone, Copy)]
pub struct E(pub usize, pub usize, pub K);
pub struct Cx {
    pub pa: Vec<K>,
    pub pb: Vec<K>,
}
impl Cx {
    pub fn new(a: K, b: K) -> Cx {
        let f = |x| {
            let mut v = vec![1];
            for i in 0..8 {
                v.push(mul(v[i], x))
            }
            v
        };
        Cx { pa: f(a), pb: f(b) }
    }
    pub fn lift(&self, x: E, a: usize, b: usize) -> K {
        mul(mul(x.2, self.pa[a - x.0]), self.pb[b - x.1])
    }
    fn add(&self, x: E, y: E) -> E {
        let (a, b) = (x.0.max(y.0), x.1.max(y.1));
        E(a, b, self.lift(x, a, b) ^ self.lift(y, a, b))
    }
}
fn m(x: E, y: E) -> E {
    E(x.0 + y.0, x.1 + y.1, mul(x.2, y.2))
}
fn c(x: K) -> E {
    E(0, 0, x)
}
pub fn netc(net: i64) -> (K, K) {
    let g = net + 1;
    if g >= 0 { (g as K, 1) } else { ((g + (1 << W)) as K, 2) }
}
// For tests. MUT = 0 is the real protocol, and each of these values switches off one safeguard:
//   1  the adder's last carry
//   2  independent coefficients for the membership constraints
//   3  the tie between new rows and the witness
//   4  distinct nullifiers
//   5  the selectors' weight
//   7  binding the position's mask into the invoice
//   8  the cap on the number of rows
//   9  cutting positions at the anchor
//  10  the constraint on the masked position
//  11  the position in the nullifier
//  12  testing the nullifiers and the last challenge before the table
//  13  a validator's sketch that serves old anchors
//  14  checking the wallet's own tiles and hashing them into the salt
//  15  the relay's proof of work
//  16  the tile width in the input of X
// MUT = 6 keeps every check and makes the prover play the best last-round cheat.
pub static mut MUT: u32 = 0;
pub fn mu(i: u32) -> bool {
    unsafe { MUT == i }
}
// q[tree]=stage columns, qp[s]=port columns, x[s]=X(h,n), f(s,top products)=table claim, z[s]=public position tag
pub fn rel(
    p: &Par,
    sh: &Sh,
    cx: &Cx,
    co: &Coins,
    q: &[Vec<K>],
    qp: &[Vec<K>],
    x: &[Vec<K>],
    f: &dyn Fn(usize, &[K]) -> [K; 2],
    z: &[K],
    r0: usize,
    net: i64,
) -> K {
    let e = |t: usize, d: usize, v: K| if t == 0 { E(d, 0, v) } else { E(0, d, v) };
    let mut g = c(0);
    let nb = binom(p.mb, p.db);
    let mut v = vec![];
    if !sh.ring {
        let (o, t, (fp, fin)) = (128 * sh.o_o(p), sh.t(p), netc(net));
        let (mut v2, mut ck) = (c(0), c(0));
        let n = (2 << t) + 1;
        for j in 0..W / t {
            let mut pl: Vec<Option<E>> = vec![None; n];
            pl[0] = Some(c(1));
            let mut fs = vec![];
            for i in 0..t {
                let b = j * t + i;
                fs.extend([
                    (1 << i, E(1, 0, q[0][o + b])),
                    (1 << i, E(1, 0, q[0][o + 128 + b])),
                    (1 << i, E(1, 0, q[0][o + 256 + b] ^ cx.pa[1])),
                ]);
                if fp >> b & 1 == 1 {
                    fs.push((1 << i, c(1)))
                }
            }
            if j > 0 {
                fs.extend([(1, E(1, 0, q[0][o + 384 + 2 * j - 2])), (2, E(1, 0, q[0][o + 384 + 2 * j - 1]))])
            }
            for (w, b) in fs {
                for k in (w..n).rev() {
                    if let Some(y) = pl[k - w] {
                        pl[k] = Some(pl[k].map_or(m(y, b), |z| cx.add(z, m(y, b))))
                    }
                }
            }
            for i in 0..t {
                v2 = cx.add(v2, m(c(1 << (j * t + i)), pl[1 << i].unwrap()))
            }
            for i in 0..2 {
                let last = j + 1 == W / t;
                if last && mu(1) {
                    continue;
                }
                let out = if last { c(fin >> i & 1) } else { E(1, 0, q[0][o + 384 + 2 * j + i]) };
                ck = cx.add(ck, m(c(1 << (2 * j + i)), cx.add(out, pl[1 << (t + i)].unwrap_or(c(0)))))
            }
        }
        g = m(c(co.be[0]), ck);
        v = vec![E(1, 0, pack(&q[0][o + 256..o + 384])), v2]
    }
    for s in 0..sh.nin() {
        let (bt, bo) = sh.bot(p, s);
        let qt = &q[0][128 * (sh.o_top(p) + s)..][..p.mt];
        let qb = &q[bt][128 * bo..][..p.mb];
        for (i, (t, d, qq)) in [(0, p.dt, qt), (bt, p.db, qb)].into_iter().enumerate() {
            let mut el = vec![0; d + 2];
            el[0] = 1;
            for (y, r) in qq.iter().zip(&co.rho) {
                let z = mul(*y, *r);
                for k in (1..d + 2).rev() {
                    el[k] ^= mul(el[k - 1], z)
                }
            }
            if !mu(5) {
                g = cx.add(g, e(t, d + 1, mul(co.be[1 + 4 * s + i], el[d + 1])))
            }
        }
        let (st, sb) = (sels(qt, p.dt), sels(qb, p.db));
        let xo = |v: &[K]| v.iter().fold(0, |a, b| a ^ b);
        let [a, b] = f(s, &st);
        let io = mul(xo(&st[..r0 / nb]), xo(&sb)) ^ if r0 % nb > 0 { mul(st[r0 / nb], xo(&sb[..r0 % nb])) } else { 0 };
        let d = |v| m(E(p.dt, 0, 1), e(bt, p.db, v));
        let pw = |i: usize| cx.add(e(sh.pt(s), 1, pack(&qp[s][128 * i..128 * i + 128])), c(x[s][i]));
        let mut al = cx.add(pw(0), m(c(co.r[0]), pw(1)));
        if !sh.ring {
            let rr = e(sh.pt(s), 1, pack(&qp[s][384..512]));
            al = cx.add(al, m(rr, c(x[s][3] ^ mul(co.r[0], x[s][4]))));
            // z = r + <sel,enc> over rows below r0 (0 for a dummy)
            let (k, r1) = (kbits(nb), if mu(9) { nb * st.len() } else { r0 });
            let (t0, cu) = (r1 / nb, r1 % nb);
            let ix = |v: &[K], o: usize, h: u32| {
                let mut a = Acc::new();
                for (i, y) in v.iter().enumerate() {
                    a.mac(*y, ((i + o) as K) << h)
                }
                a.get()
            };
            let ps = mul(ix(&st[..t0], 0, k), xo(&sb))
                ^ mul(xo(&st[..t0]), ix(&sb, 1, 0))
                ^ if cu > 0 { mul(st[t0], mul((t0 as K) << k, xo(&sb[..cu])) ^ ix(&sb[..cu], 1, 0)) } else { 0 };
            if !mu(10) {
                g = cx.add(g, m(c(co.be[4 + 4 * s]), cx.add(d(ps), cx.add(rr, c(z[s])))))
            }
        }
        let mm = if sh.ring {
            cx.add(cx.add(d(a ^ mul(co.r[1], io)), al), c(co.r[1]))
        } else {
            let u = pw(2);
            cx.add(cx.add(d(a), m(d(b), u)), cx.add(m(d(io), cx.add(al, m(c(co.r[1]), u))), m(c(co.r[1]), v[s])))
        };
        g = cx.add(g, m(c(if mu(2) { 1 } else { co.be[3 + 4 * s] }), mm))
    }
    cx.lift(g, sh.da(p), sh.db(p))
}
