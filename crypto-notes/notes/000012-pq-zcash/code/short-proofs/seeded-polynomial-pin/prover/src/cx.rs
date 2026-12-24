//! circuit builder: one code path for the native verifier (counting), setup and witness generation
use crate::b3::*;
use crate::field::*;
use std::collections::HashMap;
#[derive(Clone, Debug)]
pub struct Shape {
    pub w: usize,
    pub mu: usize,
    pub h: usize,
    pub t: usize,
    pub rho: usize,
    pub ni: usize,
    pub up: Vec<u8>,
    pub z: u32,
}
pub const NS: usize = 2187;
pub const R0: usize = 2700;
pub const NY: usize = 192;
pub const HB: usize = 81 + NY;
pub const G0: usize = 81;
pub fn radices(n: usize) -> Vec<usize> {
    let mut r = vec![];
    let mut p = 1;
    while p < n {
        p *= 3;
        r.push(3);
    }
    let mut i = r.len();
    while i > 0 && p / 3 * 2 >= n {
        p = p / 3 * 2;
        i -= 1;
        r[i] = 2;
    }
    r
}
impl Shape {
    pub fn parse(s: &str) -> Shape {
        let v: Vec<&str> = s.split(',').collect();
        let n = |i: usize| v[i].parse::<usize>().unwrap();
        let s = Shape {
            w: n(0),
            mu: n(1),
            h: n(2),
            t: n(3),
            rho: n(4),
            ni: n(5),
            up: v[6].bytes().collect(),
            z: n(7) as u32,
        };
        assert!(
            s.w % 2 == 0
                && s.w >= 81
                && s.mu >= 19
                && s.mu <= 27
                && s.t + 1 + (4 * s.npad() + s.w - 1) / s.w <= s.mu
                && s.qbits() * s.t + s.z as usize <= 256
                && s.ni > 27,
            "shape"
        );
        s
    }
    pub fn k(&self) -> usize {
        self.mu * (self.h + 1)
    }
    pub fn kk(&self) -> usize {
        self.k() + self.rho - 1
    }
    pub fn k2(&self) -> usize {
        self.k() + 4 * self.mu - 1
    }
    pub fn nk(&self) -> usize {
        self.w / 2 + 5
    }
    pub fn nir(&self) -> usize {
        radices(self.ni).len()
    }
    pub fn rw(&self) -> Vec<usize> {
        radices(self.w)
    }
    pub fn rh(&self) -> Vec<usize> {
        radices(self.h)
    }
    pub fn ry(&self) -> Vec<usize> {
        [vec![3, 3, 2, 2], self.rw(), vec![3, 3, 3], self.rh()].concat()
    }
    pub fn npad(&self) -> usize {
        16 * (self.nir() + 7) + self.ry().iter().map(|r| 2 * r - 2).sum::<usize>()
    }
    pub fn qbits(&self) -> usize {
        8 + self.up.iter().map(|u| grp(*u).0).sum::<usize>()
    }
    pub fn depth(&self) -> usize {
        5 + self.up.iter().map(|u| grp(*u).1).sum::<usize>()
    }
    pub fn per(&self) -> usize {
        243 * self.up.iter().map(|u| grp(*u).2).product::<usize>()
    }
    /// degree bound of the deferred polynomial and number of coordinates
    pub fn dm(&self) -> usize {
        let n = self.nir();
        let ly: usize = self.ry().iter().map(|r| r - 1).sum();
        1 + 16 + 4 * (2 * n + 14) + 2 * n + ly
    }
    pub fn nc(&self) -> usize {
        6 + self.nir() + 8 + 4 * (self.nir() + 8) + self.ry().len() + 1 + self.rw().len() + 1 + 3 + 1
    }
    pub fn cap(&self) -> usize {
        self.w * self.mu * self.h
    }
    /// (eps1 bits, query bits, prover grinding bits, A*)
    pub fn bits(&self) -> (f64, f64, f64, usize) {
        let lc = |n: usize, a: usize| (0..a).map(|i| ((n - i) as f64 / (a - i) as f64).log2()).sum::<f64>();
        let (n, k, r) = (self.per() * self.t, self.k(), self.rho - 1);
        let t = self.t as f64;
        let q = |a: usize| (self.qbits() * self.t) as f64 + self.z as f64 - t * ((a - 1) as f64 / t).log2();
        let mut a = (k + 3 * r).max(self.k2() + r);
        while q(a + 1) >= 128.0 {
            a += 1;
        }
        (
            self.rho as f64 * (64.0 - ((self.w + 8) as f64).log2())
                - lc(n, k + 2 * r + 1)
                - lc(k + 2 * r + 1, self.rho)
                + lc(a, k + r),
            q(a),
            self.z as f64 + t * (self.qbits() as f64 - (self.per() as f64).log2()),
            a,
        )
    }
}
/// (bits, levels, values)
pub fn grp(u: u8) -> (usize, usize, usize) {
    match u {
        b'O' => (3, 2, 8),
        b'T' => (2, 1, 3),
        _ => (1, 1, 2),
    }
}
#[derive(Clone)]
pub struct Lf {
    pub v: F,
    pub t: Vec<(u32, F)>,
}
impl Lf {
    pub fn a(&self, o: &Lf) -> Lf {
        let mut t = self.t.clone();
        t.extend_from_slice(&o.t);
        Lf { v: self.v + o.v, t }
    }
    pub fn s(&self, c: F) -> Lf {
        Lf { v: self.v * c, t: self.t.iter().map(|x| (x.0, x.1 * c)).collect() }
    }
    pub fn z() -> Lf {
        Lf { v: F::O, t: vec![] }
    }
}
#[derive(Default, Clone)]
pub struct Lane {
    pub y: Vec<u32>,
    pub a0: Vec<u32>,
    pub a1: Vec<u32>,
    pub x0: Vec<u32>,
    pub x1: Vec<u32>,
    pub g: Vec<u32>,
    pub g2: Vec<u32>,
    pub r0: Vec<u32>,
    pub r1: Vec<u32>,
    pub rb: Vec<u32>,
    pub y1: [Vec<u32>; 2],
    pub sl: [Vec<u32>; 2],
    pub tb: [Vec<u32>; 2],
    pub gp: Vec<u32>,
    pub gr: Vec<u32>,
    pub gg: Vec<u32>,
    pub u: Vec<u64>,
    pub sh: Option<Shape>,
}
#[derive(Default, Clone)]
pub struct Circ {
    pub types: Vec<[F; 32]>,
    pub atoms: Vec<Vec<(u32, u16, F)>>,
    pub forms: Vec<Vec<(u32, F)>>,
    pub ent: Vec<(u32, u32, u32)>,
    pub lin: Vec<(u32, u32, u16)>,
    pub ng: u32,
    pub dest: Vec<[u32; 2]>,
    pub da: Vec<[u32; 16]>,
    pub lanes: Vec<Lane>,
    pub nn: usize,
    pub shp: Vec<Vec<(u16, u16, F)>>,
    pub bycol: Vec<Vec<(u32, u32)>>,
    pub ft: Vec<(u32, u32, F)>,
    pub words: usize,
    pub used: usize,
}
#[derive(Default, Clone, Debug)]
pub struct Cnt {
    pub hash: usize,
    pub mul: usize,
    pub cellw: usize,
    pub lane: usize,
    pub parts: Vec<(&'static str, usize, usize, usize)>,
}
#[derive(PartialEq, Clone, Copy)]
pub enum Mode {
    Native,
    Setup,
    Wit,
}
pub struct Cx {
    pub m: Mode,
    pub w: Vec<u32>,
    pub ni: usize,
    pub nb: usize,
    pub ap: usize,
    pub c: Circ,
    pub vals: Vec<F>,
    pub ok: bool,
    pub why: &'static str,
    pub tag: &'static str,
    pub n: Cnt,
    pub dst: Vec<[u32; 2]>,
    pub lanes: Vec<Lane>,
    tm: HashMap<Vec<u128>, u16>,
    fm: HashMap<(u32, usize), u32>,
    am: HashMap<(u32, u8), u32>,
    tf: HashMap<(u16, usize), u16>,
}
pub const NO: u32 = u32::MAX;
impl Cx {
    /// pi: the 16 triple pads then NY words; npub public gates are reserved
    pub fn new(m: Mode, ni: usize, npub: usize, pi: &[F], y: &[u32]) -> Cx {
        let mut c = Cx {
            m,
            w: vec![0; HB + IW * ni],
            ni,
            nb: 0,
            ap: HB + IW * ni,
            c: Circ::default(),
            vals: vec![],
            ok: true,
            why: "",
            tag: "",
            n: Cnt::default(),
            dst: vec![[NO; 2]; ni],
            lanes: vec![],
            tm: HashMap::new(),
            fm: HashMap::new(),
            am: HashMap::new(),
            tf: HashMap::new(),
        };
        c.c.ng = npub as u32;
        c.ty(std::array::from_fn(|v| F::k(1 << v)));
        c.ty(std::array::from_fn(|v| F::k(tb().c[v])));
        for b in 0..32 {
            c.ty(std::array::from_fn(|v| F::k((v == b) as u64)));
        }
        c.w[80] = 1;
        let o = c.bit(80, 0);
        if m == Mode::Native {
            return c;
        }
        c.publ(0, &o, 0);
        c.w[81..HB].copy_from_slice(y);
        for l in 0..4 {
            let p = &pi[4 * l..];
            for (i, x) in [p[0], p[1], p[2], p[3], p[0] * p[1] + p[2] * p[3]].iter().enumerate() {
                c.w[20 * l + 4 * i..][..4].copy_from_slice(&x.ws());
            }
            let f: Vec<Lf> = (0..5).map(|i| c.f(20 * l + 4 * i)).collect();
            c.gate(&[(&f[0], &f[1]), (&f[2], &f[3])], &f[4], true);
        }
        c
    }
    pub fn part(&mut self, s: &'static str) {
        self.tag = s;
        self.n.parts.push((s, self.n.hash, self.n.mul, self.n.cellw));
    }
    pub fn ty(&mut self, im: [F; 32]) -> u16 {
        if self.m != Mode::Setup {
            return 0;
        }
        let k: Vec<u128> = im.iter().map(|x| x.u()).collect();
        let n = self.c.types.len() as u16;
        let e = *self.tm.entry(k).or_insert(n);
        if e == n {
            self.c.types.push(im);
        }
        e
    }
    fn at(&mut self, v: F, key: (usize, u8), t: impl FnOnce() -> Vec<(u32, u16, F)>) -> Lf {
        if self.m != Mode::Setup {
            return Lf { v, t: vec![] };
        }
        let n = self.c.atoms.len() as u32;
        let e = *self.am.entry((key.0 as u32, key.1)).or_insert(n);
        if e == n {
            self.c.atoms.push(t());
        }
        Lf { v, t: vec![(e, F::I)] }
    }
    /// n<=4 consecutive words in the raw basis
    pub fn raw(&mut self, o: usize, n: usize) -> Lf {
        let v = (0..n).fold(0u128, |m, a| m | (self.w[o + a] as u128) << (32 * a));
        self.at(F::n(v), (o, n as u8), || (0..n).map(|a| ((o + a) as u32, 0, F::n(1 << (32 * a)))).collect())
    }
    pub fn f(&mut self, o: usize) -> Lf {
        self.raw(o, 4)
    }
    pub fn k(&mut self, o: usize) -> Lf {
        self.raw(o, 2)
    }
    pub fn b(&mut self, o: usize) -> Lf {
        let v = F::k(enc(self.w[o] as u64));
        self.at(v, (o, 5), || vec![(o as u32, 1, F::I)])
    }
    pub fn bit(&mut self, o: usize, b: usize) -> Lf {
        let v = F::k((self.w[o] >> b & 1) as u64);
        self.at(v, (o, 8 + b as u8), || vec![(o as u32, 2 + b as u16, F::I)])
    }
    /// sum_i bit(o*32+lo+i) im(i), i<n
    pub fn bits(&mut self, o: usize, lo: usize, n: usize, im: impl Fn(usize) -> F) -> Lf {
        let v =
            (0..n).fold(F::O, |m, i| if self.w[o + (lo + i) / 32] >> ((lo + i) % 32) & 1 == 1 { m + im(i) } else { m });
        if self.m != Mode::Setup || n == 0 {
            return Lf { v, t: vec![] };
        }
        let t: Vec<_> = (lo / 32..=(lo + n - 1) / 32)
            .map(|q| {
                (
                    (o + q) as u32,
                    self.ty(std::array::from_fn(|b| {
                        let p = 32 * q + b;
                        if p >= lo && p < lo + n { im(p - lo) } else { F::O }
                    })),
                    F::I,
                )
            })
            .collect();
        self.c.atoms.push(t);
        Lf { v, t: vec![(self.c.atoms.len() as u32 - 1, F::I)] }
    }
    pub fn cst(&mut self, c: F) -> Lf {
        if self.m != Mode::Setup || c == F::O { Lf { v: c, t: vec![] } } else { Lf { v: c, t: vec![(0, c)] } }
    }
    pub fn frob(&mut self, a: &Lf, n: usize) -> Lf {
        let n = n % 128;
        if n == 0 {
            return a.clone();
        }
        let mut t = vec![];
        for &(x, c) in &a.t {
            let e = if x == 0 {
                0
            } else if let Some(e) = self.fm.get(&(x, n)) {
                *e
            } else {
                let mut q = self.c.atoms[x as usize].clone();
                for u in q.iter_mut() {
                    u.1 = if let Some(y) = self.tf.get(&(u.1, n)) {
                        *y
                    } else {
                        let im = self.c.types[u.1 as usize].map(|z| z.frob(n));
                        let y = self.ty(im);
                        self.tf.insert((u.1, n), y);
                        y
                    };
                    u.2 = u.2.frob(n);
                }
                self.c.atoms.push(q);
                let e = self.c.atoms.len() as u32 - 1;
                self.fm.insert((x, n), e);
                e
            };
            t.push((e, c.frob(n)));
        }
        Lf { v: frobf(a.v, n), t }
    }
    pub fn alloc(&mut self, n: usize) -> usize {
        self.ap += n;
        self.w.resize(self.ap, 0);
        self.n.cellw += n;
        self.ap - n
    }
    /// kind 4: F, 2: K, 1: B
    pub fn cell(&mut self, v: F, kind: usize) -> Lf {
        let o = self.alloc(kind);
        if kind == 1 {
            self.w[o] = dec(v.lo()) as u32;
            return self.b(o);
        }
        self.w[o..o + kind].copy_from_slice(&v.ws()[..kind]);
        self.raw(o, kind)
    }
    pub fn form(&mut self, a: &Lf) -> u32 {
        if self.m == Mode::Native {
            return 0;
        }
        self.vals.push(a.v);
        if self.m == Mode::Setup {
            self.c.forms.push(a.t.clone());
        }
        self.vals.len() as u32 - 1
    }
    pub fn forms(&mut self, a: &[Lf]) -> Vec<u32> {
        a.iter().map(|x| self.form(x)).collect()
    }
    pub fn req(&mut self, b: bool) {
        if !b && self.ok {
            self.ok = false;
            self.why = self.tag;
        }
    }
    pub fn gate(&mut self, p: &[(&Lf, &Lf)], l: &Lf, chk: bool) -> u32 {
        self.n.mul += p.len();
        if chk {
            let s = p.iter().fold(l.v, |m, x| m + x.0.v * x.1.v);
            self.req(s == F::O);
        }
        let g = self.c.ng;
        self.c.ng += 1;
        for x in p {
            let (a, b) = (self.form(x.0), self.form(x.1));
            if self.m == Mode::Setup {
                self.c.ent.push((g, a, b));
            }
        }
        self.publ(g, l, 0);
        g
    }
    pub fn publ(&mut self, g: u32, l: &Lf, e: u16) {
        let f = self.form(l);
        if self.m == Mode::Setup {
            self.c.lin.push((g, f, e));
        }
    }
    pub fn eq(&mut self, a: &Lf, b: &Lf) {
        self.gate(&[], &a.a(b), true);
    }
    pub fn zero(&mut self, a: &Lf) {
        self.gate(&[], a, true);
    }
    pub fn dotc(&mut self, p: &[(&Lf, &Lf)], l: &Lf, kind: usize) -> Lf {
        let s = p.iter().fold(l.v, |m, x| m + x.0.v * x.1.v);
        let c = self.cell(s, kind);
        self.gate(p, &l.a(&c), true);
        c
    }
    pub fn mul(&mut self, a: &Lf, b: &Lf) -> Lf {
        self.dotc(&[(a, b)], &Lf::z(), 4)
    }
    /// a^0..a^(n-1): odd powers committed, even ones by Frobenius
    pub fn pows(&mut self, a: &Lf, n: usize, kind: usize) -> Vec<Lf> {
        let mut p = vec![self.cst(F::I), a.clone()];
        for i in 2..n {
            let x = if i % 2 == 0 {
                let q = p[i / 2].clone();
                self.frob(&q, 1)
            } else {
                let q = p[i - 1].clone();
                self.dotc(&[(&q, a)], &Lf::z(), kind)
            };
            p.push(x);
        }
        p.truncate(n);
        p
    }
    /// forward monomials; squares by Frobenius
    pub fn mono(&mut self, r: &[Lf], rad: &[usize], n: usize) -> Vec<Lf> {
        let mut t = vec![self.cst(F::I)];
        let mut ev = vec![Some(0usize)];
        for (x, &q) in r.iter().zip(rad) {
            let h = t.len();
            for i in 1..q {
                let e = self.frob(x, i - 1);
                for j in 0..h {
                    if t.len() >= n {
                        break;
                    }
                    let (v, f) = if j == 0 {
                        (e.clone(), if i == 2 { Some(h) } else { None })
                    } else if let (2, Some(s)) = (i, ev[j]) {
                        let u = t[h + s].clone();
                        (self.frob(&u, 1), Some(h + s))
                    } else {
                        let u = t[j].clone();
                        (self.mul(&u, &e), None)
                    };
                    t.push(v);
                    ev.push(f);
                }
            }
        }
        t
    }
    pub fn fold(&mut self, mut v: Vec<Lf>, r: &[Lf], rad: &[usize], kind: u8) -> Lf {
        for (x, &q) in r.iter().zip(rad) {
            let x2 = self.frob(x, 1);
            let mut o = vec![];
            for c in v.chunks(q) {
                let z = Lf::z();
                let g = |i: usize| c.get(i).unwrap_or(&z);
                o.push(if kind == 2 {
                    let s = g(0).a(g(1)).a(g(2));
                    if c.len() > 2 {
                        self.dotc(&[(&s, x), (g(2), &x2)], g(0), 4)
                    } else {
                        self.dotc(&[(&s, x)], g(0), 4)
                    }
                } else if q == 2 {
                    self.dotc(&[(g(0), x)], g(1), 4)
                } else if c.len() == 1 {
                    self.mul(g(0), &x2)
                } else {
                    self.dotc(&[(g(0), &x2), (g(1), x)], g(2), 4)
                });
            }
            v = o;
        }
        assert!(v.len() == 1);
        v.pop().unwrap()
    }
    pub fn inst(&mut self) -> usize {
        self.nb += 1;
        assert!(self.nb <= self.ni, "too many calls");
        HB + IW * (self.nb - 1)
    }
    /// evaluate instance at o; lo/hi = destination words; set: write them, else compare
    pub fn run(&mut self, o: usize, lo: u32, hi: u32, set: bool) {
        self.n.hash += 1;
        let r = comp(&self.w[o..o + 26]);
        self.dst[(o - HB) / IW] = [lo, hi];
        for (d, s) in [(lo, &r[..8]), (hi, &r[8..])] {
            if d != NO {
                let d = d as usize;
                if set {
                    self.w[d..d + 8].copy_from_slice(s);
                } else {
                    let e = self.w[d..d + 8] == *s;
                    self.req(e);
                }
            }
        }
    }
    pub fn tweak(&mut self, o: usize, hi: u32, lo: Option<&Lf>) {
        self.w[o + 25] = hi;
        if let Some(l) = lo {
            self.w[o + 24] = l.v.lo() as u32;
            let a = self.k(o + 24);
            let c = self.cst(F::k((hi as u64) << 32)).a(l);
            self.eq(&a, &c);
        } else {
            let a = self.raw(o + 25, 1);
            let c = self.cst(F::k(hi as u64));
            self.eq(&a, &c);
        }
    }
    pub fn zeros(&mut self, mut o: usize, e: usize) {
        while o < e {
            let n = (e - o).min(4);
            let a = self.raw(o, n);
            self.zero(&a);
            o += n;
        }
    }
    pub fn finish(mut self, s: &Shape) -> Cx {
        assert!(self.ap <= s.cap(), "needs {} words, cap {}", self.ap, s.cap());
        self.c.words = self.ap;
        self.c.used = self.nb;
        self.w.resize(s.cap(), 0);
        if self.m != Mode::Setup {
            return self;
        }
        self.c.dest = self.dst.clone();
        self.c.lanes = self.lanes.clone();
        for b in 0..self.ni {
            let d = self.dst[b];
            let x = std::array::from_fn(|j| {
                if d[j / 8] == NO {
                    NO
                } else {
                    self.c.atoms.push(vec![(d[j / 8] + (j % 8) as u32, 0x8000 + j as u16, F::I)]);
                    self.c.atoms.len() as u32 - 1
                }
            });
            self.c.da.push(x);
        }
        let nt = self.c.types.len() as u16;
        for a in self.c.atoms.iter_mut() {
            for u in a.iter_mut() {
                if u.1 >= 0x8000 {
                    u.1 = u.1 - 0x8000 + nt;
                }
            }
        }
        let mut hm: HashMap<Vec<(u16, u16, u128)>, u32> = HashMap::new();
        self.c.bycol = vec![vec![]; s.mu * s.h];
        for (i, a) in self.c.atoms.iter().enumerate() {
            for p in a.chunk_by(|x, y| x.0 as usize / s.w == y.0 as usize / s.w) {
                let k: Vec<_> = p.iter().map(|u| ((u.0 as usize % s.w) as u16, u.1, u.2.u())).collect();
                let n = hm.len() as u32;
                let e = *hm.entry(k.clone()).or_insert(n);
                if e == n {
                    self.c.shp.push(k.iter().map(|u| (u.0, u.1, F::n(u.2))).collect());
                }
                self.c.bycol[p[0].0 as usize / s.w].push((i as u32, e));
            }
        }
        for (i, f) in self.c.forms.iter().enumerate() {
            for x in f {
                self.c.ft.push((i as u32, x.0, x.1));
            }
        }
        assert!(self.c.ng as usize <= G0 * 3usize.pow(s.nir() as u32));
        self
    }
}
/// Frobenius power by byte tables
pub fn frobf(a: F, n: usize) -> F {
    static C: std::sync::OnceLock<Vec<Lin>> = std::sync::OnceLock::new();
    if n < 4 {
        return a.frob(n);
    }
    let t = C.get_or_init(|| {
        (0..16).map(|q| Lin::new(&(0..128).map(|i| F::n(1 << i).frob(8 * q)).collect::<Vec<_>>())).collect()
    });
    t[n % 128 / 8].ap(&a.u().to_le_bytes()).frob(n % 8)
}
