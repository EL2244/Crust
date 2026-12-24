//! Side A: a masked Ligero-style proof over F_q. A row holds K values as a polynomial of degree below KP, evaluated at
//! N points.
//! The verifier opens T columns, and checks SP proximity combinations, SL linear claims and SL claims that the first
//! rows hold bits.
use prover::hash::*;
pub const Q: u64 = 8380417;
pub const K: usize = 256;
pub const KP: usize = 512;
pub const N: usize = 8192;
pub const T: usize = 155;
pub const SP: usize = 13;
pub const SL: usize = 6;
pub fn pw(mut b: u64, mut e: u64) -> u64 {
    let mut r = 1;
    while e > 0 {
        if e & 1 == 1 {
            r = r * b % Q
        }
        b = b * b % Q;
        e >>= 1
    }
    r
}
pub fn root(n: usize) -> u64 {
    pw(10, (Q - 1) / n as u64)
}
pub fn ntt(a: &mut [u64], w: u64) {
    let n = a.len();
    let lg = n.trailing_zeros();
    for i in 0..n {
        let j = i.reverse_bits() >> (64 - lg);
        if i < j {
            a.swap(i, j)
        }
    }
    let mut tw = vec![1u64; n / 2];
    for i in 1..n / 2 {
        tw[i] = tw[i - 1] * w % Q
    }
    let mut l = 1;
    while l < n {
        let st = n / (2 * l);
        for s in (0..n).step_by(2 * l) {
            for j in 0..l {
                let u = a[s + j];
                let v = a[s + j + l] * tw[j * st] % Q;
                let p = u + v;
                a[s + j] = if p >= Q { p - Q } else { p };
                a[s + j + l] = if u >= v { u - v } else { u + Q - v };
            }
        }
        l *= 2
    }
}
pub fn intt(a: &mut [u64]) {
    let n = a.len();
    ntt(a, pw(root(n), Q - 2));
    let i = pw(n as u64, Q - 2);
    for x in a {
        *x = *x * i % Q
    }
}
pub fn enc(c: &[u64], n: usize) -> Vec<u64> {
    let mut a = vec![0; n];
    let mut g = 1;
    for (i, x) in c.iter().enumerate() {
        a[i] = x * g % Q;
        g = g * 10 % Q
    }
    ntt(&mut a, root(n));
    a
}
pub fn dec(a: &mut Vec<u64>) {
    intt(a);
    let gi = pw(10, Q - 2);
    let mut g = 1;
    for x in a.iter_mut() {
        *x = *x * g % Q;
        g = g * gi % Q
    }
}
pub fn hs(tag: u64, w: &[u64]) -> Dg {
    let mut s = [tag, w.len() as u64, 0, 0];
    for (i, c) in w.chunks(8).enumerate() {
        s = h(tweak(12, 0, 0, i as u64 & 0xffff), &s, &std::array::from_fn(|j| *c.get(j).unwrap_or(&0)))
    }
    s
}
pub fn fq(seed: &Dg, st: u64, n: usize) -> Vec<u64> {
    let mut o = vec![];
    let mut c = 0;
    while o.len() < n {
        for w in prg(&hs(11, &[&seed[..], &[st, c]].concat()), 0, n / 2 + 64) {
            for x in [w & 0x7fffff, w >> 32 & 0x7fffff] {
                if x < Q {
                    o.push(x)
                }
            }
        }
        c += 1
    }
    o.truncate(n);
    o
}
pub fn rank(m: &mut Vec<Vec<u64>>, nc: usize) -> usize {
    let mut r = 0;
    for c in 0..nc {
        if let Some(p) = (r..m.len()).find(|&i| m[i][c] != 0) {
            m.swap(r, p);
            let iv = pw(m[r][c], Q - 2);
            for x in m[r].iter_mut() {
                *x = *x * iv % Q
            }
            let pv = m[r].clone();
            for i in 0..m.len() {
                let f = m[i][c];
                if i != r && f != 0 {
                    for (x, y) in m[i].iter_mut().zip(&pv).skip(c) {
                        *x = (*x + (Q - f) * y) % Q
                    }
                }
            }
            r += 1
        }
    }
    r
}
pub fn leaf(j: usize, salt: &[u64], col: &[u64]) -> Dg {
    let mut w = vec![j as u64];
    w.extend(salt);
    w.extend(col.chunks(2).map(|c| c[0] | c.get(1).unwrap_or(&0) << 32));
    hs(1, &w)
}
pub fn node(i: usize, a: &Dg, b: &Dg) -> Dg {
    h3(tweak(13, 0, 0, 0), &[i as u64, 0, 0, 0], a, b)
}
#[derive(Clone)]
pub struct St {
    pub co: Vec<Vec<u64>>,
    pub cw: Vec<Vec<u64>>,
    pub salt: Vec<u64>,
    pub tree: Vec<Dg>,
    pub nb: usize,
    pub nd: usize,
}
// rows: nb bit rows, nd-nb free rows, 2SL linear masks, 2SL quadratic masks, SP proximity masks
pub fn commit(msg: &[Vec<u64>], nb: usize, seed: &Dg) -> St {
    let mut v = vec![nb as u64, msg.len() as u64];
    v.extend(seed);
    for m in msg {
        v.extend(m.chunks(2).map(|c| c[0] | c[1] << 32))
    }
    commit0(msg, nb, &hs(12, &v))
} // masks bind message and layout
pub fn commit0(msg: &[Vec<u64>], nb: usize, seed: &Dg) -> St {
    assert!(msg.len() < 1000);
    let mut co = vec![];
    for (i, m) in msg.iter().enumerate() {
        let mut c = m.clone();
        intt(&mut c);
        let r = fq(seed, i as u64, K);
        for j in 0..K {
            c[j] = (c[j] + Q - r[j]) % Q
        }
        c.extend(r);
        co.push(c)
    }
    for i in 0..4 * SL + SP {
        co.push(fq(seed, 1000 + i as u64, KP))
    }
    let nd = msg.len();
    for s in 0..SL {
        let t = (co[nd + 2 * s][K] + co[nd + 2 * s + 1][0] + co[nd + 2 * s + 1][K]) % Q;
        co[nd + 2 * s][0] = (Q - t) % Q
    }
    let cw: Vec<_> = co.iter().map(|c| enc(c, N)).collect();
    let salt = prg(seed, 0, 4 * N);
    let mut tree = vec![[0; 4]; 2 * N];
    for j in 0..N {
        tree[N + j] = leaf(j, &salt[4 * j..4 * j + 4], &cw.iter().map(|r| r[j]).collect::<Vec<_>>())
    }
    for i in (1..N).rev() {
        tree[i] = node(i, &tree[2 * i], &tree[2 * i + 1])
    }
    St { co, cw, salt, tree, nb, nd }
}
#[derive(Clone, PartialEq)]
pub struct Pf {
    pub px: Vec<Vec<u64>>,
    pub li: Vec<Vec<u64>>,
    pub qu: Vec<Vec<u64>>,
    pub cols: Vec<Vec<u64>>,
    pub salts: Vec<u64>,
    pub sib: Vec<Dg>,
}
impl Pf {
    pub fn bytes(&self) -> usize {
        let e: usize =
            [&self.px, &self.li, &self.qu, &self.cols].iter().map(|v| v.iter().map(|x| x.len()).sum::<usize>()).sum();
        e * 23 / 8 + self.salts.len() * 8 + self.sib.len() * 32
    }
}
pub type Wt<'a> = &'a dyn Fn(&Dg) -> (Vec<Vec<u64>>, Vec<u64>); // seed -> SL weight vectors over the nd*K message cells, SL targets
pub fn pos(s: &Dg, p: &Pf) -> Vec<usize> {
    let mut w = s.to_vec();
    for v in p.px.iter().chain(&p.li).chain(&p.qu) {
        w.extend(v.chunks(2).map(|c| c[0] | c[1] << 32))
    }
    let d = hs(3, &w);
    let mut o = vec![];
    for x in prg(&d, 0, 1024) {
        let j = x as usize % N;
        if !o.contains(&j) && o.len() < T {
            o.push(j)
        }
    }
    o.sort();
    o
}
/// ctx must determine the equations behind wt.
pub fn qprove(st: &St, ctx: &Dg, wt: Wt) -> Pf {
    qprove_with(st, ctx, wt, &|_, _| ())
}
/// alter may change the polynomials before the columns are opened; it is given the targets. Only tests use it.
pub fn qprove_with(st: &St, ctx: &Dg, wt: Wt, alter: &dyn Fn(&mut Pf, &[u64])) -> Pf {
    let s = hs(2, &[st.tree[1], *ctx].concat());
    let nt = st.nd + 4 * SL;
    let r = fq(&s, 1, SP * nt);
    let rq = fq(&s, 2, SL * st.nb);
    let (a, b) = wt(&s);
    let px = (0..SP)
        .map(|i| {
            (0..KP)
                .map(|j| (st.co[nt + i][j] + (0..nt).map(|l| r[i * nt + l] * st.co[l][j]).sum::<u64>()) % Q)
                .collect()
        })
        .collect();
    let msk = |v: &mut Vec<u64>, b: usize| {
        v.truncate(768);
        for j in 0..KP {
            v[j] = (v[j] + st.co[b][j]) % Q;
            v[j + K] = (v[j + K] + st.co[b + 1][j]) % Q
        }
    };
    let zi: Vec<u64> = (0..4).map(|j| pw((pw(10 * pw(root(1024), j) % Q, K as u64) + Q - 1) % Q, Q - 2)).collect();
    let (mut li, mut qu) = (vec![], vec![]);
    for i in 0..SL {
        let mut v = vec![0u64; 1024];
        for l in 0..st.nd {
            let mut c = a[i][l * K..(l + 1) * K].to_vec();
            intt(&mut c);
            let e = enc(&c, 1024);
            for j in 0..1024 {
                v[j] += e[j] * st.cw[l][8 * j]
            }
        }
        for x in v.iter_mut() {
            *x %= Q
        }
        dec(&mut v);
        msk(&mut v, st.nd + 2 * i);
        li.push(v);
        let mut v: Vec<u64> = (0..1024)
            .map(|j| {
                (0..st.nb)
                    .map(|l| {
                        let f = st.cw[l][8 * j];
                        f * (f + Q - 1) % Q * rq[i * st.nb + l]
                    })
                    .sum::<u64>()
                    % Q
                    * zi[j % 4]
                    % Q
            })
            .collect();
        dec(&mut v);
        msk(&mut v, st.nd + 2 * SL + 2 * i);
        qu.push(v)
    }
    let mut p = Pf { px, li, qu, cols: vec![], salts: vec![], sib: vec![] };
    alter(&mut p, &b);
    let js = pos(&s, &p);
    for &j in &js {
        p.cols.push(st.cw.iter().map(|r| r[j]).collect());
        p.salts.extend(&st.salt[4 * j..4 * j + 4])
    }
    let mut cur: Vec<usize> = js.iter().map(|j| N + j).collect();
    while cur[0] > 1 {
        let mut nx = vec![];
        let mut i = 0;
        while i < cur.len() {
            let c = cur[i];
            if i + 1 < cur.len() && cur[i + 1] == c ^ 1 {
                i += 1
            } else {
                p.sib.push(st.tree[c ^ 1])
            }
            nx.push(c / 2);
            i += 1
        }
        cur = nx
    }
    p
}
pub fn qverify(rt: &Dg, nb: usize, nd: usize, ctx: &Dg, wt: Wt, p: &Pf) -> bool {
    let nt = nd + 4 * SL;
    let shape = |v: &Vec<Vec<u64>>, a: usize, b: usize| {
        v.len() == a && v.iter().all(|x| x.len() == b && x.iter().all(|&y| y < Q))
    };
    if !(shape(&p.px, SP, KP)
        && shape(&p.li, SL, 768)
        && shape(&p.qu, SL, 768)
        && shape(&p.cols, T, nt + SP)
        && p.salts.len() == 4 * T)
    {
        return false;
    }
    let s = hs(2, &[*rt, *ctx].concat());
    let r = fq(&s, 1, SP * nt);
    let rq = fq(&s, 2, SL * nb);
    let (a, b) = wt(&s);
    let js = pos(&s, p);
    let mut cur: Vec<(usize, Dg)> =
        js.iter().enumerate().map(|(i, &j)| (N + j, leaf(j, &p.salts[4 * i..4 * i + 4], &p.cols[i]))).collect();
    let mut it = p.sib.iter();
    while cur[0].0 > 1 {
        let mut nx = vec![];
        let mut i = 0;
        while i < cur.len() {
            let (c, d) = cur[i];
            let o = if i + 1 < cur.len() && cur[i + 1].0 == c ^ 1 {
                i += 1;
                cur[i].1
            } else {
                match it.next() {
                    Some(x) => *x,
                    None => return false,
                }
            };
            nx.push((c / 2, if c & 1 == 0 { node(c / 2, &d, &o) } else { node(c / 2, &o, &d) }));
            i += 1
        }
        cur = nx
    }
    if cur[0].1 != *rt || it.next().is_some() {
        return false;
    }
    for i in 0..SL {
        if (p.li[i][0] + p.li[i][K] + p.li[i][2 * K]) % Q * K as u64 % Q != b[i] {
            return false;
        }
    }
    let ac: Vec<Vec<u64>> = a
        .iter()
        .map(|v| {
            let mut c = v.clone();
            for x in c.chunks_mut(K) {
                intt(x)
            }
            c
        })
        .collect();
    for (c, &j) in p.cols.iter().zip(&js) {
        let x = 10 * pw(root(N), j as u64) % Q;
        let mut xp = vec![1u64; 768];
        for i in 1..768 {
            xp[i] = xp[i - 1] * x % Q
        }
        let ev = |f: &[u64]| f.iter().zip(&xp).map(|(a, b)| a * b).sum::<u64>() % Q;
        let xk = xp[K];
        let z = (xk + Q - 1) % Q;
        for i in 0..SP {
            if ev(&p.px[i]) != (c[nt + i] + (0..nt).map(|l| r[i * nt + l] * c[l]).sum::<u64>()) % Q {
                return false;
            }
        }
        for i in 0..SL {
            let m = |b: usize| (c[b] + xk * c[b + 1]) % Q;
            if ev(&p.li[i]) != (m(nd + 2 * i) + (0..nd).map(|l| ev(&ac[i][l * K..(l + 1) * K]) * c[l]).sum::<u64>()) % Q
            {
                return false;
            }
            if ev(&p.qu[i]) * z % Q
                != (m(nd + 2 * SL + 2 * i) * z
                    + (0..nb).map(|l| c[l] * (c[l] + Q - 1) % Q * rq[i * nb + l]).sum::<u64>())
                    % Q
            {
                return false;
            }
        }
    }
    true
}
