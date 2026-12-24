// One-round threshold batch release on the monomial tree, rank 9, 7 of 10 members, two target slots.
// With no argument it runs the checks on all five sets; "time" prints single-core times for the set with three levels
// and an honest dealer.
// Prototype: f64 norm tests, rounded-normal sampler, cells not packed into bytes, not constant time.
#[path = "../../laconic/src/ring.rs"]
mod ring;
mod tree;
mod bch;
use ring::*;
use tree::*;
use bch::Bch;
use std::time::Instant;
use std::collections::{HashMap, HashSet};
const M: usize = 2 * N;
const M2: usize = 2 * (N + 1);
const MEMBERS: usize = 10;
const K: usize = 7;
const SLOTS: f64 = 1024.0;
const WIN: usize = 2;
#[derive(Debug, Clone, Copy)]
struct Set {
    l: usize,
    kappa2: u32,
    b0: u64,
    bj: [u64; 2],
    st: f64,
    ss: f64,
    sk: f64,
    tau: f64,
    tau2: f64,
    sp: f64,
    sd: f64,
    da: [u64; 2],
    dp: u64,
    dj: [u64; 2],
    dd: u64,
}
const SETS: [Set; 5] = [
    Set {
        l: 2,
        kappa2: 0,
        b0: 237,
        bj: [1160000, 525000],
        st: 6.6,
        ss: 7.9,
        sk: 5.4,
        tau: 2.3e7,
        tau2: 1090.0,
        sp: 132000.0,
        sd: 3.85e10,
        da: [67, 1509999],
        dp: 10999999,
        dj: [89, 559],
        dd: 17199999999,
    },
    Set {
        l: 3,
        kappa2: 0,
        b0: 282,
        bj: [1410000, 754000],
        st: 6.2,
        ss: 7.9,
        sk: 5.4,
        tau: 2.39e7,
        tau2: 1070.0,
        sp: 114000.0,
        sd: 4.37e10,
        da: [57, 1349999],
        dp: 8039999,
        dj: [63, 337],
        dd: 12999999999,
    },
    Set {
        l: 4,
        kappa2: 0,
        b0: 331,
        bj: [1630000, 1140000],
        st: 5.8,
        ss: 8.0,
        sk: 5.4,
        tau: 2.41e7,
        tau2: 1070.0,
        sp: 97800.0,
        sd: 4.91e10,
        da: [47, 1129999],
        dp: 6029999,
        dj: [45, 187],
        dd: 9149999999,
    },
    Set {
        l: 3,
        kappa2: 7,
        b0: 252,
        bj: [1440000, 743000],
        st: 7.0,
        ss: 7.6,
        sk: 6.5,
        tau: 7.93e6,
        tau2: 2590.0,
        sp: 399000.0,
        sd: 4.64e10,
        da: [29, 125999],
        dp: 8099999,
        dj: [55, 309],
        dd: 10999999999,
    },
    Set {
        l: 3,
        kappa2: 49,
        b0: 177,
        bj: [1860000, 2060000],
        st: 8.0,
        ss: 6.0,
        sk: 7.9,
        tau: 5.24e6,
        tau2: 18000.0,
        sp: 1.12e6,
        sd: 6.22e10,
        da: [5, 2197],
        dp: 3649999,
        dj: [13, 35],
        dd: 1059999999,
    },
];
const LN2: f64 = std::f64::consts::LN_2;
// u > 1 with d/2 (u - 1 - ln u) = x
fn tail(d: usize, x: f64) -> f64 {
    let (mut a, mut b) = (1.0f64, 1e4);
    for _ in 0..200 {
        let m = (a + b) / 2.0;
        if d as f64 / 2.0 * (m - 1.0 - m.ln()) < x { a = m } else { b = m }
    }
    b
}
fn lnbin() -> f64 {
    (0..14).map(|i| ((128 - i) as f64 / (i + 1) as f64).ln()).sum()
}
fn fr(a: usize, x: f64) -> f64 {
    (tail(2 * a, x + 128f64.ln()) * (a * D) as f64).sqrt()
}
type Pair = (Vec<u16>, [u8; 32]);
struct Ct {
    seed: [u8; 32],
    cells: Vec<V>,
} // blocks A1, A2, P, levels, one element per target slot
struct Digest {
    g: V,
    path: Vec<(V, V)>,
    y: V,
}
struct Sys<'a> {
    r: &'a Rq,
    p: Set,
    t: Tree<'a>,
    b0: u64,
    a: Vec<V>,
    ac: Vec<V>,
    pk: Vec<V>,
    pc: Vec<V>,
    w: Vec<V>,
    z: Vec<V>,
    zs: Vec<Vec<V>>,
    ps: Vec<Vec<V>>,
    gb: [f64; 4],
    bz: f64,
    code: Bch,
    parts_ok: bool,
}
fn add(r: &Rq, a: &mut [P], b: &[P]) {
    for (x, y) in a.iter_mut().zip(b) {
        r.padd(x, y)
    }
}
fn sub(r: &Rq, a: &mut [P], b: &[P]) {
    for (x, y) in a.iter_mut().zip(b) {
        r.psub(x, y)
    }
}
fn scale(r: &Rq, a: &[P], c: u64) -> V {
    a.iter().map(|p| p.map(|x| r.mul(x, c))).collect()
}
fn share(r: &Rq, x: &mut Xof, s: &[P]) -> Vec<V> {
    let c: Vec<V> = (1..K).map(|_| x.unif(r, s.len())).collect();
    (1..=MEMBERS as u64)
        .map(|i| {
            let mut a = vec![[0; D]; s.len()];
            for f in c.iter().rev() {
                add(r, &mut a, f);
                a = scale(r, &a, i)
            }
            add(r, &mut a, s);
            a
        })
        .collect()
}
// value at the point at of the polynomial through the shares (member number, share)
fn lagrange(r: &Rq, sh: &[(u64, &V)], at: u64) -> V {
    let c: Vec<u64> = sh
        .iter()
        .map(|a| {
            let (mut n, mut d) = (1, 1);
            for b in sh {
                if b.0 != a.0 {
                    n = r.mul(n, r.sub(at, b.0));
                    d = r.mul(d, r.sub(a.0, b.0))
                }
            }
            r.mul(n, r.inv(d))
        })
        .collect();
    (0..sh[0].1.len())
        .map(|i| {
            let mut o = [0; D];
            for k in 0..D {
                o[k] = r.red(sh.iter().zip(&c).map(|(s, c)| s.1[i][k] as u128 * *c as u128).sum())
            }
            o
        })
        .collect()
}
// number of cells, start of the last two cells and their lengths
fn cells(q: u64, dl: u64) -> (u64, u64, u64, u64) {
    let mut n = (q + dl - 1) / dl;
    n += 1 - n % 2;
    let ex = n * dl - q;
    let c = ex.min(dl - 1);
    (n, (n - 2) * dl, dl - (ex - c), dl - c)
}
fn bytes32(x: &mut Xof) -> [u8; 32] {
    let mut o = [0; 32];
    for c in o.chunks_mut(8) {
        c.copy_from_slice(&x.u64().to_le_bytes())
    }
    o
}
fn bits(x: &mut Xof) -> Vec<u8> {
    (0..191).map(|_| (x.u64() & 1) as u8).collect()
}
impl<'a> Sys<'a> {
    // setup and dealing for the first slots of a period; corrupt parts: seven independent parts (kappa^2 = 7) or one
    // part seven times (kappa = 7)
    fn new(r: &'a Rq, p: Set, slots: usize, x: &mut Xof) -> Sys<'a> {
        let seed = bytes32(x);
        let mut e = Xof::new("matrices", &[&seed]);
        let (nd, lb) = ((N * D) as f64, lnbin());
        let a: Vec<V> = (0..N).map(|_| e.unif(r, N + M2)).collect();
        let lv: Vec<Level> = (0..p.l)
            .map(|j| {
                let last = (j + 1 == p.l) as usize;
                let (be, cap) = (p.bj[last], [511, 63][last]);
                let b = (r.q + be - 1) / be;
                let mat: Vec<V> = (0..N).map(|_| e.unif(r, N)).collect();
                Level {
                    cols: tr(&mat),
                    mat,
                    b,
                    cap,
                    pv: nd * cap as f64 * (be * be + 1) as f64 / 4.0,
                    pl: nd * cap as f64 * (b * b) as f64 / 4.0,
                }
            })
            .collect();
        let b0 = (r.q + p.b0 * p.b0 - 1) / (p.b0 * p.b0);
        let (pg, pl) = (2.0 * nd * ((p.b0 + 1) as f64).powi(2) / 4.0, nd * (b0 as f64).powi(2) / 4.0);
        let gb = [
            tail(2 * M, 10.0 * LN2) * pg,
            tail(28 * M, 3.0 * LN2 + lb) * pg,
            tail(2 * N, 10.0 * LN2) * pl,
            tail(28 * N, 3.0 * LN2 + lb) * pl,
        ];
        let (x0, ka) = (130.0 * LN2, (p.kappa2 as f64).sqrt());
        let xq = x0 + SLOTS.ln();
        let eu = |a: usize| tail(a * D, xq) * (a * D) as f64;
        let k1 = p.sk * fr((2 * N + 1) * M, x0);
        let cp = ka * ((p.tau * fr(2 * N * WIN, xq)).powi(2) + (p.tau2 * fr(M2 * WIN, xq)).powi(2)).sqrt();
        let ci = [(N, p.tau), (N, p.tau), (M2, p.tau2)]
            .map(|(a, s)| ka * ka * tail(28 * a, xq + lb) * (a * D) as f64 * s * s);
        let bz = (p.tau * p.tau * eu(2 * N) + p.tau2 * p.tau2 * eu(M2)).sqrt()
            + ci.iter().sum::<f64>().sqrt()
            + k1 * (1.0 + ka) * gb[1].sqrt();
        let (uo, us) = (tail(2 * N, 19.0 * LN2), tail(28 * N, 12.0 * LN2 + lb));
        let pid = blake3::hash(
            format!("batch release {} {:?} {} {} {:?} {:?} {:?}", r.q, p, MEMBERS, K, seed, gb, (uo, us, bz))
                .as_bytes(),
        )
        .as_bytes()
        .to_vec();
        let tb: Vec<C> = (0..512)
            .map(|i| {
                let (s, c) = (std::f64::consts::PI * i as f64 / 256.0).sin_cos();
                (c, s)
            })
            .collect();
        let mut part = || -> (V, Vec<V>) {
            (
                nt(r, x.gauss(r, 2 * N * M, p.sk)),
                (0..slots)
                    .map(|_| {
                        let mut v = x.gauss(r, 2 * N, p.tau);
                        v.extend(x.gauss(r, M2, p.tau2));
                        nt(r, v)
                    })
                    .collect(),
            )
        };
        let (mut key, mut mask) = part();
        let mut parts_ok = true;
        if p.kappa2 > 0 {
            let one = part();
            let mut c = one.clone();
            for _ in 1..7 {
                let o = if p.kappa2 == 7 { part() } else { one.clone() };
                add(r, &mut c.0, &o.0);
                for t in 0..slots {
                    add(r, &mut c.1[t], &o.1[t])
                }
            }
            let m: Vec<Z> = c.1.iter().map(|v| centre(r, v)).collect();
            parts_ok = norm2(&centre(r, &c.0), &tb).0 <= (ka * k1).powi(2)
                && m.windows(WIN).all(|w| norm2(&w.concat(), &tb).0 <= cp * cp)
                && m.iter().all(|v| {
                    norm2(&v[..N], &tb).1 <= ci[0]
                        && norm2(&v[N..2 * N], &tb).1 <= ci[1]
                        && norm2(&v[2 * N..], &tb).1 <= ci[2]
                });
            if parts_ok {
                add(r, &mut key, &c.0);
                for t in 0..slots {
                    add(r, &mut mask[t], &c.1[t])
                }
            }
        }
        let rows = |v: &[P]| -> Vec<V> { v.chunks(M).map(|c| c.to_vec()).collect() };
        let z = rows(&key[N * M..]);
        let zc = tr(&z);
        let pk: Vec<V> = (0..N)
            .map(|i| {
                let mut o = mv(r, &zc, &a[i][..N]);
                add(r, &mut o, &key[i * M..(i + 1) * M]);
                o
            })
            .collect();
        let w = mask
            .iter()
            .map(|v| {
                let mut o = mv(r, &a, &v[N..]);
                add(r, &mut o, &v[..N]);
                o
            })
            .collect();
        let zs = share(r, x, &key[N * M..]).iter().map(|s| rows(s)).collect();
        let ps = mask.iter().map(|v| share(r, x, &v[N..])).collect();
        let dv = (0..512).map(|i| r.inv(r.sub(r.pw[i], 1))).collect();
        Sys {
            r,
            p,
            t: Tree { r, pid, lv, uo, us, tb, dv },
            b0,
            ac: tr(&a),
            a,
            pc: tr(&pk),
            pk,
            w,
            z,
            zs,
            ps,
            gb,
            bz,
            code: Bch::new(),
            parts_ok,
        }
    }
    fn leaf(&self, t: usize, u: &[u16], tag: &[u8; 32]) -> V {
        let b: Vec<u8> = u.iter().flat_map(|a| a.to_le_bytes()).collect();
        Xof::new("leaf", &[&self.t.pid, &(t as u32).to_le_bytes(), &b, tag]).unif(self.r, N)
    }
    // first tag per index, first 63 children per last node
    fn admit(&self, s: &[Pair]) -> Vec<Pair> {
        let (mut seen, mut n) = (HashSet::new(), HashMap::new());
        let mut o: Vec<Pair> = vec![];
        for p in s {
            let c = n.entry(p.0[..self.p.l - 1].to_vec()).or_insert(0);
            if *c < 63 && seen.insert(p.0.clone()) {
                *c += 1;
                o.push(p.clone())
            }
        }
        o.sort();
        o
    }
    fn digest(&self, t: usize, s: &[Pair], want: &[u16], mode: Tests, st: &mut Stats) -> Option<Digest> {
        let r = self.r;
        let zero = vec![[0; D]; N];
        let mut path = vec![(zero.clone(), zero); self.p.l];
        let y = self.t.walk(t as u32, &mut vec![], s, &|u, g| self.leaf(t, u, g), Some(want), &mut path, mode, st)?;
        let (yc, ys) = (it(r, y.clone()), ser(&[(0, y.clone())]));
        for salt in 1u16..=512 {
            let mut x =
                Xof::new("coin", &[&self.t.pid, b"root", &(t as u32).to_le_bytes(), &ys, &salt.to_le_bytes(), b""]);
            let (mut g, mut l) = (vec![[0i64; D]; M], vec![[0i64; D]; N]);
            for c in 0..N {
                for j in 0..D {
                    let (h, o) = split(r, &mut x, yc[c][j], self.b0);
                    l[c][j] = o;
                    (g[N + c][j], g[c][j]) = rd(&mut x, h, self.p.b0)
                }
            }
            let (a, b) = (norm2(&g, &self.t.tb), norm2(&l, &self.t.tb));
            if a.0 <= self.gb[0] && a.1 <= self.gb[1] && b.0 <= self.gb[2] && b.1 <= self.gb[3] {
                return Some(Digest { g: lift(r, &g), path, y });
            }
            st.retries += 1
        }
        None
    }
    fn steps(&self) -> Vec<u64> {
        let p = &self.p;
        let mut d = vec![p.da[0], p.da[1], p.dp];
        d.extend((0..p.l).map(|j| p.dj[(j + 1 == p.l) as usize]));
        d.push(p.dd);
        d
    }
    fn bytes(&self, c: &Ct) -> usize {
        32 + c
            .cells
            .iter()
            .zip(self.steps())
            .map(|(b, d)| b.len() * (32.0 * (cells(self.r.q, d).0 as f64).log2()).ceil() as usize)
            .sum::<usize>()
    }
    // the row s is an argument so that a test can use it twice
    fn encrypt(&self, t0: usize, u: &[u16], tag: &[u8; 32], m: &[u8], s: &V, x: &mut Xof) -> Ct {
        let (r, p) = (self.r, &self.p);
        let t = nt(r, x.gauss(r, N, p.st));
        let mut cp = mv(r, &self.pc, &t);
        add(r, &mut cp[..N], &scale(r, s, self.b0));
        add(r, &mut cp[N..], &scale(r, s, self.b0 * p.b0 % r.q));
        let mut c = vec![(mv(r, &self.ac[..N], &t), p.st), (mv(r, &self.ac[N..], &t), p.st), (cp, p.sp)];
        for (j, l) in self.t.lv.iter().enumerate() {
            c.push((blk(r, &l.cols, l.b, s, u[j] as usize), p.ss))
        }
        c.push((
            (t0..t0 + WIN)
                .map(|i| {
                    let mut o = r.dot(&t, &self.w[i]);
                    r.psub(&mut o, &r.dot(s, &self.leaf(i, u, tag)));
                    o
                })
                .collect(),
            p.sd,
        ));
        let seed = bytes32(x);
        let mut di = Xof::new("dither", &[&self.t.pid, &seed]);
        let (cw, last) = (self.code.encode(m), c.len() - 1);
        let cells = c
            .into_iter()
            .zip(self.steps())
            .enumerate()
            .map(|(i, ((b, w), dl))| {
                let mut b = it(r, b);
                let e = x.gauss(r, b.len(), w);
                add(r, &mut b, &e);
                let (n, b1, l1, _) = cells(r.q, dl);
                for e in b.iter_mut() {
                    if i == last {
                        for j in 0..255 {
                            e[j] = r.add(e[j], cw[j] as u64 * (r.q / 2))
                        }
                    }
                    for v in e.iter_mut() {
                        let y = r.add(*v, below(&mut di, r.q));
                        *v = if y < b1 {
                            y / dl
                        } else if y < b1 + l1 {
                            n - 2
                        } else {
                            n - 1
                        }
                    }
                }
                b
            })
            .collect();
        Ct { seed, cells }
    }
    fn expand(&self, c: &Ct) -> Vec<V> {
        let r = self.r;
        let mut di = Xof::new("dither", &[&self.t.pid, &c.seed]);
        c.cells
            .iter()
            .zip(self.steps())
            .map(|(b, dl)| {
                let (n, b1, l1, l2) = cells(r.q, dl);
                nt(
                    r,
                    b.iter()
                        .map(|e| {
                            e.map(|v| {
                                r.sub(
                                    if v < n - 2 {
                                        v * dl + dl / 2
                                    } else if v == n - 2 {
                                        b1 + l1 / 2
                                    } else {
                                        b1 + l1 + l2 / 2
                                    },
                                    below(&mut di, r.q),
                                )
                            })
                        })
                        .collect(),
                )
            })
            .collect()
    }
    fn release(&self, i: usize, t: usize, g: &V) -> V {
        let mut z = self.ps[t][i].clone();
        add(self.r, &mut z[..N], &mv(self.r, &self.zs[i], g));
        z
    }
    fn combine(&self, t: usize, g: &V, who: &[usize]) -> V {
        let s: Vec<V> = who.iter().map(|i| self.release(*i, t, g)).collect();
        lagrange(self.r, &who.iter().zip(&s).map(|(i, z)| (*i as u64 + 1, z)).collect::<Vec<_>>(), 0)
    }
    // norm of (z0, z) over its bound; the check accepts at most 1
    fn check(&self, t: usize, g: &V, z: &V) -> f64 {
        let r = self.r;
        let mut o = mv(r, &self.pk, g);
        add(r, &mut o, &self.w[t]);
        sub(r, &mut o, &mv(r, &self.a, z));
        o.extend(z);
        centre(r, &o).iter().flatten().map(|v| (*v as f64).powi(2)).sum::<f64>().sqrt() / self.bz
    }
    fn keyed(&self, c: &[V], i: usize, g: &V, z: &V) -> P {
        let r = self.r;
        let mut o = c[c.len() - 1][i];
        r.padd(&mut o, &r.dot(&c[2], g));
        r.psub(&mut o, &r.dot(&c[0], &z[..N]));
        r.psub(&mut o, &r.dot(&c[1], &z[N..]));
        o
    }
    fn phase(&self, c: &Ct, i: usize, d: &Digest, z: &V) -> P {
        let c = self.expand(c);
        let mut o = self.keyed(&c, i, &d.g, z);
        for j in 0..self.p.l {
            self.r.psub(&mut o, &self.r.dot(&c[3 + j], &d.path[j].0))
        }
        self.r.intt(&mut o);
        o
    }
    fn word(&self, o: &P) -> Vec<u8> {
        o.iter().map(|v| (self.r.cen(*v).unsigned_abs() * 4 >= self.r.q) as u8).collect()
    }
    fn wrong(&self, o: &P, m: &[u8]) -> usize {
        self.word(o).iter().zip(self.code.encode(m)).filter(|a| *a.0 != a.1).count()
    }
    fn opens(&self, o: &P, m: &[u8]) -> bool {
        self.code.decode(&self.word(o)).as_deref() == Some(m)
    }
    fn pair(&self, x: &mut Xof) -> Pair {
        ((0..self.p.l).map(|_| (x.u64() % 512) as u16).collect(), bytes32(x))
    }
    fn random(&self, n: usize, x: &mut Xof) -> Vec<Pair> {
        (0..n).map(|_| self.pair(x)).collect()
    }
    fn row(&self, x: &mut Xof) -> V {
        nt(self.r, x.gauss(self.r, N, self.p.ss))
    }
}
// X with X D = Y residue by residue; d and y hold the columns of D and Y
fn solve(r: &Rq, d: &[V], y: &[V]) -> Option<V> {
    let mut o = vec![[0; D]; N * M];
    for k in 0..D {
        let mut a: Vec<Vec<u64>> = (0..M).map(|t| d[t].iter().chain(&y[t]).map(|p| p[k]).collect()).collect();
        for c in 0..M {
            let p = (c..M).find(|i| a[*i][c] != 0)?;
            a.swap(c, p);
            let iv = r.inv(a[c][c]);
            for v in a[c].iter_mut() {
                *v = r.mul(*v, iv)
            }
            let b = a[c].clone();
            for i in 0..M {
                if i != c {
                    let f = a[i][c];
                    for j in c..M + N {
                        a[i][j] = r.sub(a[i][j], r.mul(f, b[j]))
                    }
                }
            }
        }
        for i in 0..N {
            for c in 0..M {
                o[i * M + c][k] = a[c][M + i]
            }
        }
    }
    Some(o)
}
fn test(r: &Rq, p: Set, x: &mut Xof) {
    let s = Sys::new(r, p, M + 4, x);
    let sc = Tests::Shortcut;
    let quorum: Vec<usize> = (0..K).collect();
    let (u, tag) = s.pair(x);
    println!("levels {}, kappa^2 {}: corrupt parts within bounds {}", p.l, p.kappa2, s.parts_ok);
    // slot 0: every node on the path of u is full; slot 1: a random batch with the pair
    let mut full = vec![(u.clone(), tag), (u.clone(), bytes32(x))];
    for j in 0..p.l {
        for a in 1..512 {
            let mut o = s.pair(x);
            o.0[..j].copy_from_slice(&u[..j]);
            o.0[j] = (u[j] + a) % 512;
            full.push(o)
        }
    }
    let mut thin = vec![(u.clone(), tag)];
    thin.extend(s.random(99, x));
    let b = [s.admit(&full), s.admit(&thin)];
    let mut st = Stats::default();
    let d: Vec<Digest> = (0..2).map(|t| s.digest(t, &b[t], &u, sc, &mut st).unwrap()).collect();
    for t in 0..2 {
        let mut y = s.leaf(t, &u, &tag);
        for (j, l) in s.t.lv.iter().enumerate() {
            add(r, &mut y, &blk(r, &l.mat, l.b, &d[t].path[j].0, u[j] as usize));
            sub(r, &mut y, &d[t].path[j].1)
        }
        assert!(y == d[t].y)
    }
    println!(
        " batches of {} (of {} submitted) and {} pairs: path identity holds, {} nodes, {} tested at all 512 points, retries {}, norms/proxy {:.2?} (bounds {:.2} {:.2})",
        b[0].len(),
        full.len(),
        b[1].len(),
        st.nodes,
        st.visited,
        st.retries,
        st.top,
        s.t.uo,
        s.t.us
    );
    println!(
        " digest with and without the shortcut equal: {}",
        s.digest(1, &b[1], &u, Tests::Full, &mut st).unwrap().g == d[1].g
    );
    let z: Vec<V> = (0..2).map(|t| s.combine(t, &d[t].g, &quorum)).collect();
    assert!(z[0] == s.combine(0, &d[0].g, &[9, 8, 7, 6, 5, 1, 0]));
    let mut sh: Vec<V> = quorum.iter().map(|i| s.release(*i, 0, &d[0].g)).collect();
    sh[2][0] = sh[2][0].map(|v| r.add(v, 1));
    let bad = lagrange(r, &sh.iter().enumerate().map(|(i, z)| (i as u64 + 1, z)).collect::<Vec<_>>(), 0);
    println!(
        " check, norm/bound: honest {:.2} {:.2}, six shares {:.0}, one share off by one {:.0}, other slot {:.0}",
        s.check(0, &d[0].g, &z[0]),
        s.check(1, &d[1].g, &z[1]),
        s.check(0, &d[0].g, &s.combine(0, &d[0].g, &quorum[..K - 1])),
        s.check(0, &d[0].g, &bad),
        s.check(1, &d[0].g, &z[0])
    );
    let n = 400;
    let (mut er, mut ok, mut va, mut by) = ([0; 2], [0; 2], [0f64; 2], 0);
    for _ in 0..n {
        let m = bits(x);
        let c = s.encrypt(0, &u, &tag, &m, &s.row(x), x);
        by = s.bytes(&c);
        let cw = s.code.encode(&m);
        for t in 0..2 {
            let o = s.phase(&c, t, &d[t], &z[t]);
            er[t] += s.wrong(&o, &m);
            ok[t] += s.opens(&o, &m) as usize;
            for j in 0..255 {
                va[t] += (r.cen(r.sub(o[j], cw[j] as u64 * (r.q / 2))) as f64 / r.q as f64).powi(2)
            }
        }
    }
    println!(
        " {} ciphertexts ({} bytes by the cell counts): opened {:?}, raw bit errors {:?} of {} each, q/4 = {:.2?} std",
        n,
        by,
        ok,
        er,
        n * 255,
        va.map(|v| 0.25 / (v / (n * 255) as f64).sqrt())
    );
    // pairs outside the batch: another tag at u, and an index that is empty
    let mut e = u.clone();
    e[p.l - 1] = (e[p.l - 1] + 1) % 512;
    let de = s.digest(1, &b[1], &e, sc, &mut st).unwrap();
    let (mut op, mut lo, mut hi) = (0, 255, 0);
    for i in 0..40 {
        let m = bits(x);
        let (v, g, dd) = if i % 2 == 0 { (&u, bytes32(x), &d[1]) } else { (&e, tag, &de) };
        let o = s.phase(&s.encrypt(0, v, &g, &m, &s.row(x), x), 1, dd, &z[1]);
        op += s.opens(&o, &m) as usize;
        let w = s.wrong(&o, &m);
        lo = w.min(lo);
        hi = w.max(hi)
    }
    println!(" pairs outside the batch: opened {} of 40, {} to {} of 255 bits wrong", op, lo, hi);
    // two ciphertexts on one row s and two indices, neither pair in the batch; control: fresh rows
    let mut won = [[0; 2]; 2];
    for i in 0..40 {
        let fresh = i % 2;
        let (a, m, s1) = (s.pair(x), bits(x), s.row(x));
        let j = i / 2 % p.l;
        let mut v = a.0.clone();
        v[j] = (v[j] + 1 + (x.u64() % 511) as u16) % 512;
        let s2 = if fresh == 1 { s.row(x) } else { s1.clone() };
        let (c, c2) =
            (s.expand(&s.encrypt(0, &a.0, &a.1, &m, &s1, x)), s.expand(&s.encrypt(0, &v, &a.1, &bits(x), &s2, x)));
        let mut df = c[3 + j].clone();
        sub(r, &mut df, &c2[3 + j]);
        let bj = s.t.lv[j].b as i64;
        let mut got = lift(r, &centre(r, &df).iter().map(|q| q.map(|w| (w + bj / 2).div_euclid(bj))).collect::<Z>());
        for k in 0..D {
            let iv = r.inv(r.sub(r.pw[v[j] as usize * r.ex[k] % 512], r.pw[a.0[j] as usize * r.ex[k] % 512]));
            for q in got.iter_mut() {
                q[k] = r.mul(q[k], iv)
            }
        }
        let mut gg = scale(r, &d[1].g[..N], s.b0);
        add(r, &mut gg, &scale(r, &d[1].g[N..], s.b0 * p.b0 % r.q));
        sub(r, &mut gg, &s.leaf(1, &a.0, &a.1));
        let mut o = s.keyed(&c, 1, &d[1].g, &z[1]);
        r.psub(&mut o, &r.dot(&got, &gg));
        r.intt(&mut o);
        won[fresh][0] += (got == s1) as usize;
        won[fresh][1] += s.opens(&o, &m) as usize
    }
    println!(
        " one row used twice: row found {} and message opened {} of 20; fresh rows {} and {} of 20",
        won[0][0], won[0][1], won[1][0], won[1][1]
    );
    // in 18 slots members 1-7 release on one batch and members 8-10 on another; members 1-4 are corrupt
    let (mut dg, mut ys, mut first) = (vec![], vec![vec![]; MEMBERS - K], None);
    for t in 2..2 + M {
        let g: Vec<V> = (0..2)
            .map(|_| {
                let b = s.admit(&s.random(3, x));
                s.digest(t, &b, &u, sc, &mut st).unwrap().g
            })
            .collect();
        let sh: Vec<V> = quorum.iter().map(|i| s.release(*i, t, &g[0])).collect();
        let pts: Vec<(u64, &V)> = sh.iter().enumerate().map(|(i, z)| (i as u64 + 1, z)).collect();
        for i in K..MEMBERS {
            let mut y = s.release(i, t, &g[1]);
            sub(r, &mut y, &lagrange(r, &pts, i as u64 + 1));
            y.truncate(N);
            ys[i - K].push(y)
        }
        if t == 2 {
            first = Some((g[0].clone(), lagrange(r, &pts, 0)))
        }
        let mut df = g[1].clone();
        sub(r, &mut df, &g[0]);
        dg.push(df)
    }
    let mut ks: Vec<(u64, V)> = (0..4).map(|i| (i as u64 + 1, s.zs[i].concat())).collect();
    let mut found = 0;
    for i in K..MEMBERS {
        let k = solve(r, &dg, &ys[i - K]).unwrap();
        found += (k == s.zs[i].concat()) as usize;
        ks.push((i as u64 + 1, k))
    }
    let key: Vec<V> =
        lagrange(r, &ks.iter().map(|a| (a.0, &a.1)).collect::<Vec<_>>(), 0).chunks(M).map(|c| c.to_vec()).collect();
    let (g0, z0) = first.unwrap();
    let mut op = 0;
    for _ in 0..20 {
        let (a, m) = (s.pair(x), bits(x));
        let c = s.encrypt(2, &a.0, &a.1, &m, &s.row(x), x);
        let dn = s.digest(2, &[a.clone()], &a.0, sc, &mut st).unwrap();
        let mut df = dn.g.clone();
        sub(r, &mut df, &g0);
        let mut z = z0.clone();
        add(r, &mut z[..N], &mv(r, &key, &df));
        op += s.opens(&s.phase(&c, 0, &dn, &z), &m) as usize
    }
    println!(
        " shares on a second batch in {} slots: key shares found {} of 3, key found {}, unreleased pairs opened {} of 20",
        M,
        found,
        key == s.z,
        op
    );
    println!(" retries in all digests {}", st.retries)
}
// how many of 20 random nodes the shortcut accepts, by number of children
fn reach(r: &Rq, x: &mut Xof) {
    let s = Sys::new(r, SETS[1], 2, x);
    for (j, ds) in [(2usize, [9, 10, 11, 12, 13]), (1, [28, 30, 32, 33, 34])] {
        for d in ds {
            let mut st = Stats::default();
            for _ in 0..20 {
                let k: Vec<(usize, V)> = (0..d).map(|i| (i * 7, x.unif(r, N))).collect();
                s.t.node(0, &vec![0; j], &k, None, Tests::Shortcut, &mut st).unwrap();
            }
            println!("cap {}, {} children: shortcut decides {} of 20", s.t.lv[j].cap, d, 20 - st.visited)
        }
    }
}
fn time(r: &Rq, x: &mut Xof, sizes: &[String]) {
    let s = Sys::new(r, SETS[1], 2, x);
    let b = s.admit(&s.random(50, x));
    let (u, tag) = b[0].clone();
    let d = s.digest(0, &b, &u, Tests::Shortcut, &mut Stats::default()).unwrap();
    let sh: Vec<V> = (0..K).map(|i| s.release(i, 0, &d.g)).collect();
    let pts: Vec<(u64, &V)> = sh.iter().enumerate().map(|(i, z)| (i as u64 + 1, z)).collect();
    let mut t = vec![vec![]; 4];
    for _ in 0..301 {
        let m = bits(x);
        let a = Instant::now();
        let c = s.encrypt(0, &u, &tag, &m, &s.row(x), x);
        t[0].push(a.elapsed());
        let a = Instant::now();
        std::hint::black_box(s.release(3, 0, std::hint::black_box(&d.g)));
        t[1].push(a.elapsed());
        let a = Instant::now();
        let z = lagrange(r, &pts, 0);
        assert!(s.check(0, &d.g, &z) <= 1.0);
        t[2].push(a.elapsed());
        let a = Instant::now();
        assert!(s.opens(&s.phase(&c, 0, &d, &z), &m));
        t[3].push(a.elapsed())
    }
    for (n, v) in ["encrypt", "release given g", "combine and check", "decrypt"].iter().zip(t.iter_mut()) {
        v.sort();
        println!("{}: {:.2} ms", n, v[150].as_secs_f64() * 1e3)
    }
    for a in sizes {
        let (n, mode) = a.split_once(':').unwrap();
        let b = s.admit(&s.random(n.parse().unwrap(), x));
        let mode = match mode {
            "off" => Tests::Off,
            "full" => Tests::Full,
            _ => Tests::Shortcut,
        };
        let (mut st, t0) = (Stats::default(), Instant::now());
        s.digest(0, &b, &b[0].0, mode, &mut st).unwrap();
        println!(
            "digest {}: {} nodes, {} tested at all points, retries {}, {:.2} ms per pair",
            a,
            st.nodes,
            st.visited,
            st.retries,
            t0.elapsed().as_secs_f64() * 1e3 / b.len() as f64
        )
    }
}
fn main() {
    let r = &Rq::new(40.7);
    let mut x = Xof::new("t", &[]);
    let a: Vec<String> = std::env::args().collect();
    if a.len() > 1 && a[1] == "time" {
        return time(r, &mut x, &a[2..]);
    }
    let c = Bch::new();
    let mut ok = 0;
    for _ in 0..1000 {
        let m = bits(&mut x);
        let mut w = c.encode(&m);
        let mut hit = HashSet::new();
        while hit.len() < 8 {
            hit.insert(below(&mut x, 255));
        }
        for i in hit {
            w[i as usize] ^= 1
        }
        ok += (c.decode(&w) == Some(m)) as usize
    }
    println!("q = {}; code: {} of 1000 words with 8 errors corrected", r.q, ok);
    for p in SETS {
        test(r, p, &mut x)
    }
    reach(r, &mut x)
}
