//! Circuit builder. The same gadget code runs natively (checking), as witness generation, or as setup (recording
//! matrices).
use crate::block::*;
use crate::field::*;
use crate::hash::*;
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Level {
    pub k: usize,
    pub d: usize,
    pub t: usize,
    pub g: u32,
}
#[derive(Clone, Debug, PartialEq)]
pub struct Shape {
    pub nb: usize,
    pub rows: usize,
    pub lanes: usize,
    pub zk: bool,
    pub lv: Vec<Level>,
}
impl Shape {
    pub fn k0(&self) -> usize {
        self.lv[0].k
    }
    pub fn lo(&self) -> usize {
        8 - self.k0()
    }
    pub fn words(&self) -> usize {
        self.rows << self.lo()
    }
    pub fn stride(&self) -> usize {
        (self.words() + 7) & !7
    }
    pub fn zb(&self) -> usize {
        if self.zk { 32 } else { 0 }
    }
    /// log length of the message of the level-l code
    pub fn m(&self, l: usize) -> usize {
        self.nb + 8 - self.lv[..=l].iter().map(|x| x.k).sum::<usize>()
    }
    pub fn ng(&self) -> usize {
        self.nb + 2
    }
    pub fn one(&self) -> u32 {
        (self.zb() * 256 + J_M) as u32
    }
    pub fn encode(&self) -> Vec<u64> {
        let mut v = vec![self.nb as u64, self.rows as u64, self.lanes as u64, self.zk as u64, self.lv.len() as u64];
        for l in &self.lv {
            v.extend([l.k as u64, l.d as u64, l.t as u64, l.g as u64]);
        }
        v
    }
}
#[derive(Clone, Copy, PartialEq)]
pub enum Mode {
    Native,
    Witness,
    Setup,
}
type Lc = Vec<(u32, F)>;
/// F-valued linear combination of committed words.
#[derive(Clone, Default)]
pub struct Fv {
    pub v: F,
    lc: Lc,
}
/// K-valued linear combination (all coefficients in K).
#[derive(Clone, Default)]
pub struct Kv(Fv);
pub type Dv = [Kv; 4];
impl Fv {
    pub fn add(&self, o: &Fv) -> Fv {
        let mut r = self.clone();
        r.acc(o);
        r
    }
    pub fn acc(&mut self, o: &Fv) {
        self.v += o.v;
        self.lc.extend_from_slice(&o.lc);
    }
    pub fn scalek(&self, c: u64) -> Fv {
        Fv { v: self.v.mulk(c), lc: self.lc.iter().map(|&(i, a)| (i, a.mulk(c))).collect() }
    }
    pub fn pack(w: &[Kv]) -> Fv {
        let mut r = w[0].0.clone();
        r.v = F([w[0].v(), w[1].v(), w[2].v()]);
        r.lc.extend(w[1].0.lc.iter().map(|&(i, a)| (i, F([0, a.0[0], 0]))));
        r.lc.extend(w[2].0.lc.iter().map(|&(i, a)| (i, F([0, 0, a.0[0]]))));
        r
    }
}
impl Kv {
    pub fn v(&self) -> u64 {
        self.0.v.0[0]
    }
    pub fn f(&self) -> &Fv {
        &self.0
    }
    pub fn pos(&self) -> u32 {
        assert!(self.0.lc.len() == 1 && self.0.lc[0].1 == F::ONE);
        self.0.lc[0].0
    }
    pub fn xor(&self, o: &Kv) -> Kv {
        Kv(self.0.add(&o.0))
    }
    /// self += c * bit, for a value known to be 0 or 1
    pub fn acc_bit(&mut self, b: &Kv, c: u64) {
        self.0.v.0[0] ^= c & 0u64.wrapping_sub(b.v() & 1);
        self.0.lc.extend(b.0.lc.iter().map(|&(i, a)| (i, a.mulk(c))));
    }
}
pub enum In<'a> {
    New(u64),
    Wire(&'a Kv),
    Zero,
}
#[derive(Default, Clone)]
pub struct Csr {
    pub ptr: Vec<u32>,
    pub ent: Vec<(u32, F)>,
}
impl Csr {
    fn push(&mut self, lc: &Lc) {
        let mut v = lc.clone();
        v.sort_by_key(|e| e.0);
        let s = self.ent.len();
        for e in v {
            if self.ent.len() > s && self.ent.last().unwrap().0 == e.0 {
                self.ent.last_mut().unwrap().1 += e.1;
            } else {
                self.ent.push(e);
            }
        }
        let mut k = s;
        for i in s..self.ent.len() {
            if !self.ent[i].1.is_zero() {
                self.ent[k] = self.ent[i];
                k += 1;
            }
        }
        self.ent.truncate(k);
        self.ptr.push(k as u32);
    }
    pub fn row(&self, n: usize) -> &[(u32, F)] {
        &self.ent[if n == 0 { 0 } else { self.ptr[n - 1] as usize }..self.ptr[n] as usize]
    }
}
/// Glue matrices a, b, c, L (constraint n sits in lane n % lanes, row n / lanes).
#[derive(Clone)]
pub struct Circuit {
    pub sh: Shape,
    pub m: [Csr; 4],
    pub vk: Dg,
}
pub struct Witness {
    pub w: Vec<u64>,
    pub ab: Vec<(F, F)>,
    pub used: usize,
    pub x: [u64; 8],
}
#[derive(Default, Clone, Debug)]
pub struct Count {
    pub hash: usize,
    pub mul: usize,
    pub lin: usize,
    pub aux: usize,
    pub alu: usize,
}
pub struct Cx {
    pub mode: Mode,
    sh: Shape,
    w: Vec<u64>,
    st: usize,
    next: usize,
    aux: (usize, usize),
    aux2: (usize, usize),
    alu: usize,
    free: Vec<u32>,
    top: usize,
    pend: Vec<Kv>,
    ab: Vec<(F, F)>,
    m: [Csr; 4],
    pub ok: bool,
    pub n: Count,
}
impl Cx {
    pub fn native() -> Cx {
        Cx::new(
            Mode::Native,
            &Shape { nb: 0, rows: 0, lanes: 1, zk: false, lv: vec![Level { k: 5, d: 0, t: 0, g: 0 }] },
        )
    }
    pub fn new(mode: Mode, sh: &Shape) -> Cx {
        let st = sh.stride();
        let zb = sh.zb();
        let mut c = Cx {
            mode,
            sh: sh.clone(),
            w: vec![],
            st,
            next: zb + 1,
            aux: (zb, J_AUX),
            aux2: ((1 << sh.nb) - 1, 0),
            alu: zb,
            free: vec![],
            top: zb + 1,
            pend: vec![],
            ab: vec![],
            m: Default::default(),
            ok: true,
            n: Count::default(),
        };
        if mode != Mode::Native {
            assert!(sh.words() >= J_AUX && sh.nb >= 6);
            c.w = vec![0; st << sh.nb];
            c.w[zb * st + J_M] = 1;
        }
        c
    }
    fn var(&mut self, blk: usize, j: usize, v: u64) -> Kv {
        if self.mode != Mode::Native {
            self.w[blk * self.st + j] = v;
            self.top = self.top.max(blk + 1);
        }
        Kv(Fv {
            v: F::k(v),
            lc: if self.mode == Mode::Setup { vec![((blk * 256 + j) as u32, F::ONE)] } else { vec![] },
        })
    }
    pub fn cf(&self, c: F) -> Fv {
        Fv { v: c, lc: if self.mode == Mode::Setup && !c.is_zero() { vec![(self.sh.one(), c)] } else { vec![] } }
    }
    pub fn ck(&self, c: u64) -> Kv {
        Kv(self.cf(F::k(c)))
    }
    pub fn cd(&self, d: &Dg) -> Dv {
        std::array::from_fn(|i| self.ck(d[i]))
    }
    pub fn not(&self, a: &Fv) -> Fv {
        a.add(&self.cf(F::ONE))
    }
    /// Public word i in 1..8.
    pub fn public(&mut self, i: usize, v: &Kv) {
        assert!(i >= 1 && i < 8);
        let p = self.var(self.sh.zb(), J_M + i, v.v());
        self.eqk(&p, v);
    }
    /// A fresh unconstrained word.
    pub fn word(&mut self, v: u64) -> Kv {
        self.n.aux += 1;
        if self.mode == Mode::Native {
            return self.ck(v);
        }
        if let Some(i) = self.free.pop() {
            return self.var(i as usize >> 8, i as usize & 255, v);
        }
        if self.aux.1 >= self.sh.words() {
            self.aux = (self.aux.0 + 1, J_AUX);
        }
        if self.aux.0 < 1 << self.sh.nb && self.aux.1 < self.sh.words() {
            self.aux.1 += 1;
            return self.var(self.aux.0, self.aux.1 - 1, v);
        }
        if self.aux2.1 == 3 {
            self.aux2 = (self.aux2.0 - 1, 0);
        }
        assert!(self.aux2.0 >= self.alu, "out of auxiliary words");
        self.aux2.1 += 1;
        self.var(self.aux2.0, J_CIN + self.aux2.1 - 1, v)
    }
    pub fn elem(&mut self, v: F) -> Fv {
        let w = [self.word(v.0[0]), self.word(v.0[1]), self.word(v.0[2])];
        Fv::pack(&w)
    }
    pub fn digest(&mut self, d: &Dg) -> Dv {
        std::array::from_fn(|i| self.word(d[i]))
    }
    /// a * b = c
    pub fn enforce(&mut self, a: &Fv, b: &Fv, c: &Fv) {
        self.ok &= a.v * b.v == c.v;
        self.rec(a, b, c);
    }
    fn rec(&mut self, a: &Fv, b: &Fv, c: &Fv) {
        self.n.mul += 1;
        if self.mode != Mode::Native {
            self.ab.push((a.v, b.v));
        }
        if self.mode == Mode::Setup {
            self.m[0].push(&a.lc);
            self.m[1].push(&b.lc);
            self.m[2].push(&c.lc);
        }
    }
    pub fn mul(&mut self, a: &Fv, b: &Fv) -> Fv {
        let c = self.elem(a.v * b.v);
        self.rec(a, b, &c);
        c
    }
    /// a * b + c as a fresh element
    pub fn mul_add(&mut self, a: &Fv, b: &Fv, c: &Fv) -> Fv {
        let o = self.elem(a.v * b.v + c.v);
        let t = o.add(c);
        self.rec(a, b, &t);
        o
    }
    pub fn mulk(&mut self, a: &Kv, b: &Kv) -> Kv {
        let c = self.word(kmul(a.v(), b.v()));
        self.rec(&a.0, &b.0, &c.0);
        c
    }
    /// a / b; unsatisfiable when b = 0 and a != 0
    pub fn div(&mut self, a: &Fv, b: &Fv) -> Fv {
        let q = self.elem(a.v * b.v.inv());
        self.enforce(&q, b, a);
        q
    }
    pub fn zero(&mut self, a: &Fv) {
        self.ok &= a.v.is_zero();
        self.n.lin += 1;
        if self.mode == Mode::Setup {
            self.m[3].push(&a.lc);
        }
    }
    pub fn eqk(&mut self, a: &Kv, b: &Kv) {
        if self.mode == Mode::Native {
            self.ok &= a.v() == b.v();
            return;
        }
        self.pend.push(a.xor(b));
        if self.pend.len() == 3 {
            let p = Fv::pack(&self.pend);
            self.pend.clear();
            self.zero(&p);
        }
    }
    pub fn bit(&mut self, v: bool) -> Kv {
        let b = self.word(v as u64);
        self.rec(&b.0, &b.0, &b.0);
        b
    }
    /// Bits lo..hi of a word whose other bits are forced to zero.
    pub fn bits(&mut self, w: &Kv, lo: u32, hi: u32) -> Vec<Kv> {
        let mut s = Kv::default();
        let b: Vec<Kv> = (lo..hi)
            .map(|i| {
                let b = self.bit(w.v() >> i & 1 == 1);
                s.acc_bit(&b, 1 << i);
                b
            })
            .collect();
        self.eqk(&s, w);
        b
    }
    fn inp(&mut self, blk: usize, j: usize, i: &In) -> Kv {
        match i {
            In::New(v) => self.var(blk, j, *v),
            In::Wire(k) => {
                let p = self.var(blk, j, k.v());
                self.eqk(&p, k);
                p
            }
            In::Zero => {
                let p = self.var(blk, j, 0);
                self.eqk(&p, &Kv::default());
                p
            }
        }
    }
    /// One compression with inputs (key 4 words, message 8 words). With sel = (cur, e1, e2), child 0/1/2 (one-hot
    /// 1+e1+e2, e1, e2) equals cur.
    pub fn compress(&mut self, t: &Kv, lf: &Kv, inp: &[In; 12], sel: Option<(&Dv, &Kv, &Kv)>) -> ([Kv; 12], Dv) {
        self.n.hash += 1;
        let blk = self.next;
        if self.mode != Mode::Native {
            self.next += 1;
            assert!(blk < 1 << self.sh.nb, "out of blocks");
        }
        let iv: [Kv; 12] = std::array::from_fn(|i| self.inp(blk, if i < 4 { J_K + i } else { J_M + i - 4 }, &inp[i]));
        self.inp(blk, J_T, &In::Wire(t));
        self.inp(blk, J_LF, &In::Wire(lf));
        let mut ctl = self.ck(1);
        if let Some((cur, e1, e2)) = sel {
            ctl = self.ck(3);
            ctl.acc_bit(e1, 6);
            ctl.acc_bit(e2, 10);
            let p = (e1.v() + 2 * e2.v()) as usize;
            for w in 0..4 {
                self.inp(blk, J_CUR + w, &In::Wire(&cur[w]));
                self.ok &= p < 3 && iv[4 * p + w].v() == cur[w].v();
            }
        } else if self.mode != Mode::Native {
            for w in 0..4 {
                self.free.push((blk * 256 + J_CUR + w) as u32);
            }
        }
        self.inp(blk, J_CTL, &In::Wire(&ctl));
        let o = compress(&std::array::from_fn(|i| iv[i].v()), &std::array::from_fn(|i| iv[4 + i].v()), t.v(), lf.v());
        let out = std::array::from_fn(|w| self.var(blk, J_OUT + w, o[w]));
        (iv, out)
    }
    pub fn h(&mut self, t: &Kv, inp: &[In; 12]) -> ([Kv; 12], Dv) {
        let lf = self.ck(LF);
        self.compress(t, &lf, inp, None)
    }
    /// h_t of up to 12 wired words, zero padded
    pub fn hw(&mut self, t: u64, w: &[Kv]) -> Dv {
        let t = self.ck(t);
        self.h(&t, &std::array::from_fn(|i| if i < w.len() { In::Wire(&w[i]) } else { In::Zero })).1
    }
    /// Ternary node: cur sits at position e1 + 2 e2 (e1, e2 bits, not both 1), the siblings fill the other two in
    /// order.
    pub fn node(&mut self, t: &Kv, cur: &Dv, e1: &Kv, e2: &Kv, s: [&Dg; 2]) -> Dv {
        let p = (e1.v() + 2 * e2.v()) as usize;
        let lf = self.ck(LF);
        let inp = std::array::from_fn(|i| {
            In::New(if i / 4 == p { cur[i % 4].v() } else { s[i / 4 - (i / 4 > p) as usize][i % 4] })
        });
        self.compress(t, &lf, &inp, Some((cur, e1, e2))).1
    }
    /// (x + y + cin mod 2^64, carry out, x & y); only bit 0 of cin counts.
    pub fn alu(&mut self, x: &Kv, y: &Kv, cin: &Kv) -> (Kv, Kv, Kv) {
        self.n.alu += 1;
        let blk = self.alu;
        if self.mode != Mode::Native {
            self.alu += 1;
            assert!(blk < self.aux2.0, "out of adders");
        }
        let xx = self.inp(blk, J_X, &In::Wire(x));
        let yy = self.inp(blk, J_Y, &In::Wire(y));
        self.inp(blk, J_CIN, &In::Wire(cin));
        let s = x.v() as u128 + y.v() as u128 + (cin.v() & 1) as u128;
        let c = self.var(blk, J_C, s as u64 ^ x.v() ^ y.v());
        let co = self.var(blk, J_CO, (s >> 64) as u64);
        let an = self.var(blk, J_AND, x.v() & y.v());
        (xx.xor(&yy).xor(&c), co, an)
    }
    /// bit [x < y] for little-endian multi-word integers
    pub fn less(&mut self, x: &[Kv], y: &[Kv]) -> Kv {
        let mut c = self.ck(1);
        let f = self.ck(!0);
        for i in 0..x.len() {
            c = self.alu(&x[i], &y[i].xor(&f), &c).1;
        }
        c.xor(&self.ck(1))
    }
    pub fn finish(mut self) -> (Witness, Option<Circuit>) {
        while !self.pend.is_empty() {
            self.eqk(&Kv::default(), &Kv::default());
        }
        let cap = self.sh.lanes << self.sh.ng();
        assert!(self.n.mul <= cap && self.n.lin <= cap, "out of glue rows {:?}", self.n);
        let o = self.sh.zb() * self.st + J_M;
        let x = std::array::from_fn(|i| self.w[o + i]);
        let c = (self.mode == Mode::Setup).then(|| {
            let mut v = self.sh.encode();
            for m in &self.m {
                v.push(m.ptr.len() as u64);
                v.extend(m.ptr.iter().map(|&p| p as u64));
                for e in &m.ent {
                    v.push(e.0 as u64);
                    v.extend(e.1.0);
                }
            }
            let bm = mats();
            for k in 0..3 {
                v.extend(bm.ptr[k].iter().map(|&p| p as u64));
                v.extend(bm.col[k].iter().map(|&p| p as u64));
            }
            let mut vk = [v.len() as u64, 0, 0, 0];
            for (i, ch) in v.chunks(8).enumerate() {
                vk = h(tweak(T_TR, 15, 0, i as u64), &vk, &std::array::from_fn(|j| *ch.get(j).unwrap_or(&0)));
            }
            Circuit { sh: self.sh.clone(), m: std::mem::take(&mut self.m), vk }
        });
        (Witness { w: self.w, ab: self.ab, used: self.top, x }, c)
    }
}
