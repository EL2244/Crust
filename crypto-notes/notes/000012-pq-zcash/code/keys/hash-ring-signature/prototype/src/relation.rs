// table, selectors and the proved relation (oracle-free)
use crate::base::*;
pub const W: usize = 52;
pub type Row = [K; 5]; // chi1, chi2, Z1, Z2, c
#[derive(Clone, Copy, Debug)]
pub struct Sh {
    pub split: bool,
    pub ring: bool,
}
impl Sh {
    pub fn nin(&self) -> usize {
        if self.ring { 1 } else { 2 }
    }
    pub fn nout(&self) -> usize {
        if self.ring { 0 } else { 2 }
    }
    pub fn na(&self) -> usize {
        2
    }
    pub fn pt(&self, s: usize) -> usize {
        (self.split && s + 1 == self.nin()) as usize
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
        if self.ring { vec![128, 128] } else { vec![128, 128, W] }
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
pub const NC: usize = 4 + 32 + 2 + 8 + 128;
pub fn coins(v: &[K]) -> Coins {
    Coins { chi: v[..4].into(), uh: v[4..36].into(), r: [v[36], v[37]], be: v[38..46].into(), rho: v[46..].into() }
}
pub type Sel = Vec<(u32, K)>;
pub fn sparse(v: Vec<K>) -> Sel {
    v.into_iter().enumerate().filter(|x| x.1 != 0).map(|(i, x)| (i as u32, x)).collect()
}
pub fn fold_tile(t: &[Row], r: &[K; 2], sel: &[Sel]) -> Vec<[K; 2]> {
    let e: Vec<[K; 2]> = t
        .iter()
        .map(|x| {
            let mut a = Acc::new();
            a.mac(r[0], x[3]);
            a.mac(r[1], x[4]);
            [a.get() ^ x[2], if x[1] == 0 { x[0] } else { x[0] ^ mul(r[0], x[1]) }]
        })
        .collect();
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
    key: Dg,
    pub s: Vec<Row>,
    pub w: Vec<K>,
    pub open: Vec<Row>,
}
impl Sketch {
    pub fn new(key: Dg, nb: usize) -> Self {
        Sketch { key, s: vec![[0; 5]; nb], w: vec![], open: vec![] }
    }
    pub fn push(&mut self, r: Row) {
        self.open.push(r);
        if self.open.len() == self.s.len() {
            let w = xk(30, &[&self.key, &self.w.len().to_le_bytes()], 1)[0];
            for (a, b) in self.s.iter_mut().zip(&self.open) {
                for c in 0..5 {
                    a[c] ^= mul(w, b[c])
                }
            }
            self.w.push(w);
            self.open.clear()
        }
    }
    // hint covers all closed tiles; anchors: a tile boundary, or inside the open tile
    pub fn check(&self, r0: usize, r: &[K; 2], sel: &[Sel], hint: &[Vec<[K; 2]>]) -> Option<Vec<Vec<[K; 2]>>> {
        let (nb, n) = (self.s.len(), self.w.len());
        if hint.len() != sel.len() || r0 > n * nb + self.open.len() || (r0 % nb != 0 && r0 < n * nb) {
            return None;
        }
        let y = fold_tile(&self.s, r, sel);
        let mut o = vec![];
        let z = fold_tile(&self.open[..r0.saturating_sub(n * nb)], r, sel);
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
// verifier's table claim per input: y=sum selT[t] selB[b] (lift*phi1+qu*phi2)
pub struct Claim {
    pub st: Vec<K>,
    pub sb: Vec<K>,
    pub lift: K,
    pub qu: K,
}
fn dot(a: &[K], b: &[K]) -> K {
    let mut x = Acc::new();
    for (u, v) in a.iter().zip(b) {
        x.mac(*u, *v)
    }
    x.get()
}
pub fn by_table(rows: &[Row], nb: usize, r: &[K; 2], c: &[Claim]) -> Vec<K> {
    let f = fold(rows, nb, r, &c.iter().map(|x| sparse(x.sb.clone())).collect::<Vec<_>>());
    c.iter()
        .zip(f)
        .map(|(c, f)| {
            mul(c.lift, dot(&c.st, &f.iter().map(|x| x[0]).collect::<Vec<_>>()))
                ^ mul(c.qu, dot(&c.st, &f.iter().map(|x| x[1]).collect::<Vec<_>>()))
        })
        .collect()
}
pub fn row_hint(rows: &[Row], nb: usize, r: &[K; 2], c: &[Claim]) -> Vec<Vec<K>> {
    let mut u = vec![vec![Acc::new(); nb]; c.len()];
    for (t, tl) in rows.chunks(nb).enumerate() {
        let w: Vec<[K; 2]> = c.iter().map(|c| [mul(c.st[t], c.lift), mul(c.st[t], c.qu)]).collect();
        for (b, x) in tl.iter().enumerate() {
            let mut a = Acc::new();
            a.mac(r[0], x[3]);
            a.mac(r[1], x[4]);
            let (e, f) = (a.get() ^ x[2], x[0] ^ mul(r[0], x[1]));
            for (u, w) in u.iter_mut().zip(&w) {
                u[b].mac(w[0], e);
                u[b].mac(w[1], f)
            }
        }
    }
    u.iter().map(|v| v.iter().map(|a| a.get()).collect()).collect()
}
// validator's row sketch: one row per closed tile, one partial sum per grid anchor
pub struct RowSk {
    s: Vec<K>,
    pub t: Vec<Row>,
    cur: Row,
    n: usize,
    pub part: std::collections::HashMap<usize, Row>,
}
impl RowSk {
    pub fn new(key: Dg, nb: usize) -> Self {
        RowSk { s: xk(32, &[&key], nb), t: vec![], cur: [0; 5], n: 0, part: [(0, [0; 5])].into() }
    }
    pub fn push(&mut self, r: &Row) {
        let nb = self.s.len();
        let w = self.s[self.n % nb];
        for c in 0..5 {
            self.cur[c] ^= mul(w, r[c])
        }
        self.n += 1;
        if self.n % nb == 0 {
            self.t.push(self.cur);
            self.cur = [0; 5]
        }
    }
    pub fn grid(&mut self) {
        self.part.insert(self.n, self.cur);
    }
    pub fn check(&self, r0: usize, r: &[K; 2], c: &[Claim], u: &[Vec<K>]) -> Option<Vec<K>> {
        let nb = self.s.len();
        let mut t = self.t[..r0 / nb].to_vec();
        t.push(*self.part.get(&r0)?);
        let f =
            fold_tile(&t, r, &c.iter().map(|x| sparse(x.st[..t.len().min(x.st.len())].to_vec())).collect::<Vec<_>>());
        if u.len() != c.len() {
            return None;
        }
        let mut y = vec![];
        for i in 0..c.len() {
            if u[i].len() != nb || dot(&self.s, &u[i]) != mul(c[i].lift, f[i][0]) ^ mul(c[i].qu, f[i][1]) {
                return None;
            }
            y.push(dot(&c[i].sb, &u[i]))
        }
        Some(y)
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
// MUT = 6 keeps every check and makes the prover play the best last-round cheat.
pub static mut MUT: u32 = 0;
pub fn mu(i: u32) -> bool {
    unsafe { MUT == i }
}
// q[tree]=stage columns, qp[s]=precommitted columns, x[s]=X(h,n), f[s][tile]=bottom fold
pub fn rel(
    p: &Par,
    sh: &Sh,
    cx: &Cx,
    co: &Coins,
    q: &[Vec<K>],
    qp: &[Vec<K>],
    x: &[Vec<K>],
    f: &[Vec<[K; 2]>],
    y: &[K],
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
                g = cx.add(g, e(t, d + 1, mul(co.be[1 + 3 * s + i], el[d + 1])))
            }
        }
        let (st, sb) = (sels(qt, p.dt), sels(qb, p.db));
        let xo = |v: &[K]| v.iter().fold(0, |a, b| a ^ b);
        let (mut a, mut b) = (Acc::new(), Acc::new());
        if y.is_empty() {
            for (y, z) in st.iter().zip(&f[s]) {
                a.mac(*y, z[0]);
                b.mac(*y, z[1])
            }
        }
        let io = mul(xo(&st[..r0 / nb]), xo(&sb)) ^ if r0 % nb > 0 { mul(st[r0 / nb], xo(&sb[..r0 % nb])) } else { 0 };
        let d = |v| m(E(p.dt, 0, 1), e(bt, p.db, v));
        let pw = |i: usize| cx.add(e(sh.pt(s), 1, pack(&qp[s][128 * i..128 * i + 128])), c(x[s][i]));
        let al = cx.add(pw(0), m(c(co.r[0]), pw(1)));
        let mm = if sh.ring {
            cx.add(cx.add(d((if y.is_empty() { a.get() } else { y[s] }) ^ mul(co.r[1], io)), al), c(co.r[1]))
        } else {
            let u = pw(2);
            let mut tb = cx.add(d(a.get()), m(d(b.get()), u));
            if !y.is_empty() {
                tb.2 = y[s]
            }
            cx.add(tb, cx.add(m(d(io), cx.add(al, m(c(co.r[1]), u))), m(c(co.r[1]), v[s])))
        };
        g = cx.add(g, m(c(if mu(2) { 1 } else { co.be[3 + 3 * s] }), mm))
    }
    cx.lift(g, sh.da(p), sh.db(p))
}
