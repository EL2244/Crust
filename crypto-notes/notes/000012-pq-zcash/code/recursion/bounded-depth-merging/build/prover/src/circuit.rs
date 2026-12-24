//! Circuit builder. The same gadget code runs natively (checking), as witness generation, or as setup (recording matrices).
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
    pub ns: usize,
    pub bin: usize,
    pub nfin: usize,
    pub dom: u64,
    pub lv: Vec<Level>,
    pub pin: Option<Pin>,
}
/// Last level pinned: rho seed pairs, agreement threshold a, 2^mm positions per entry of the final vector.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Pin {
    pub rho: usize,
    pub a: usize,
    pub mm: usize,
}
fn lc(n: usize, k: usize) -> f64 {
    (0..k).map(|i| ((n - i) as f64 / (k - i) as f64).log2()).sum()
}
pub fn lg(n: usize) -> usize {
    n.next_power_of_two().trailing_zeros() as usize
}
impl Shape {
    /// nb,rows,lanes,zk,ns,bin,nfin,(k,d,t,grind)*, an optional /rho,a,mm and an optional @dom; bin = 1 (binary Merkle trees); hiding shapes have ns = 8 coset words, others ns = 0
    pub fn parse(s: &str) -> Shape {
        let (s, dom) = s.split_once('@').map_or((s, 0), |x| (x.0, x.1.parse().unwrap()));
        let (s, pin) = s.split_once('/').map_or((s, None), |x| (x.0, Some(x.1)));
        let num = |s: &str| -> Vec<usize> { s.split(',').map(|x| x.parse().unwrap()).collect() };
        let (a, pin) = (num(s), pin.map(num).map(|p| Pin { rho: p[0], a: p[1], mm: p[2] }));
        Shape {
            nb: a[0],
            rows: a[1],
            lanes: a[2],
            zk: a[3] == 1,
            ns: a[4],
            bin: a[5],
            nfin: a[6],
            dom,
            pin,
            lv: a[7..].chunks(4).map(|c| Level { k: c[0], d: c[1], t: c[2], g: c[3] as u32 }).collect(),
        }
    }
    pub fn pinned(&self, l: usize) -> Option<Pin> {
        self.pin.filter(|_| l + 1 == self.lv.len())
    }
    /// pinned level: rows under the pin, lengths of g and g2, log size of their index space
    pub fn pw(&self) -> usize {
        3 << self.lv.last().unwrap().k
    }
    pub fn k1(&self) -> usize {
        self.nfin + self.pin.unwrap().rho - 1
    }
    pub fn k2(&self) -> usize {
        self.nfin + (3 << self.pin.unwrap().mm) - 1
    }
    pub fn mp(&self) -> usize {
        lg(self.k1().max(self.k2())).max(self.m(self.lv.len() - 1))
    }
    /// words of the leaf-coding key
    pub fn nkey(&self) -> usize {
        match self.ns {
            0 => 0,
            n => self.rows + 2 + n,
        }
    }
    /// 128-row shapes use the carry block and the embedded-skip front end (wide.rs)
    pub fn wide(&self) -> bool {
        self.lv[0].k == 7
    }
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
        if self.zk {
            256 >> self.lo()
        } else {
            0
        }
    }
    /// log length of the message of the level-l code
    pub fn m(&self, l: usize) -> usize {
        self.nb + 8 - self.lv[..=l].iter().map(|x| x.k).sum::<usize>()
    }
    /// dimension of the level-l code, and the number of usable blocks
    pub fn dim(&self, l: usize) -> usize {
        self.nfin << (self.m(l) - self.m(self.lv.len() - 1))
    }
    pub fn cap(&self) -> usize {
        self.dim(0) >> self.lo()
    }
    /// Least round-by-round security level over the folding, ring-switch, out-of-domain and query rounds in the ideal model (Johnson radius; a pinned level uses the bound of the polynomial-multiplier test).
    pub fn bits(&self) -> f64 {
        self.lv
            .iter()
            .enumerate()
            .map(|(l, v)| {
                let (n, d) = ((v.t << v.d) as f64, self.dim(l) as f64 - 1.);
                let rho = d / n;
                if let Some(p) = self.pinned(l) {
                    let (k, r, w) = (self.nfin, p.rho - 1, self.pw());
                    return (v.g as f64 - v.t as f64 * ((p.a.max(self.k2() + r) - 1) as f64 / n).log2())
                        .min(p.rho as f64 * (64. - (w as f64).log2()) + lc(p.a - p.rho, k + r) - lc(v.t << v.d, k + 2 * r + 1));
                }
                (2..=10)
                    .map(|e| {
                        let m = (1 << e) as f64;
                        let a = (rho.sqrt() * (1. + 0.5 / m) * n).ceil();
                        (v.g as f64 - v.t as f64 * ((a - 1.) / n).log2()).min(
                            192. - (8. / 3. * n * (m + 0.5).powi(3) / rho
                                + n * (a - d) / (a * a - n * d)
                                    * if l == 0 {
                                        2f64.powi(if self.wide() { 31.max(3 * (self.nb as i32 - 5)) } else { 31 })
                                    } else {
                                        n * (a - d) / (a * a - n * d) * (1u64 << self.m(l - 1)) as f64
                                    })
                            .log2(),
                        )
                    })
                    .fold(0., f64::max)
            })
            .fold(1e9, f64::min)
    }
    /// shape id from which the tree and transcript keys are derived (dom if set, else a hash); distinct shapes must have distinct ids
    pub fn sid(&self) -> u64 {
        if self.dom > 0 {
            return self.dom << 32;
        }
        let mut s = [0; 4];
        for c in self.encode().chunks(8) {
            s = h(tweak(T_TR, 13, 0, 0), &s, &std::array::from_fn(|i| *c.get(i).unwrap_or(&0)));
        }
        (s[0] & 255) << 32
    }
    /// Side conditions of the theorems (security level aside: see bits).
    pub fn check(&self) {
        let k0 = self.k0();
        let last = self.lv.len() - 1;
        assert!(
            self.lv[1..].iter().all(|v| v.k <= 5)
                && self.bin == 1
                && self.rows + 11 * (self.zk as usize) < 128
                && self.ns == 8 * self.zk as usize,
            "one chunk a leaf, coset masks"
        );
        assert!(
            !self.wide()
                || !self.zk
                    && self.nb >= 12
                    && self.cap() % 2048 == 0
                    && self.lv[0].t << self.lv[0].d <= 1 << 19
                    && (6..=12).contains(&self.lv[0].d)
                    && self.dim(0) >> self.lv[0].d <= 1024
        );
        assert!(
            (3..=7).contains(&k0)
                && self.nb >= 6.max(k0 + 1)
                && self.nb <= 19
                && (1..=2).contains(&self.lanes)
                && last < 13
                && self.dom < 256
        );
        assert!(
            self.lv.iter().map(|v| v.k).sum::<usize>() <= self.nb + 8
                && (!self.zk || 114 + 2 * (self.nb + self.lanes + k0) <= 159)
        );
        assert!(
            self.rows <= 1 << k0
                && self.words() >= self.aux()
                && self.nfin >= 1
                && self.nfin <= 1 << self.m(last)
                && self.cap() > self.zb()
                && self.dim(0) % (1 << self.lo()) == 0
        );
        for (l, v) in self.lv.iter().enumerate() {
            assert!(
                (4..=24).contains(&v.d)
                    && (2..=1024).contains(&v.t)
                    && (1..=6 + (l == 0) as usize).contains(&v.k)
                    && v.g <= 28
                    && v.t << v.d <= 1 << 30
                    && v.t << v.d >= self.dim(l) + 2
            );
        }
        if let Some(p) = self.pin {
            let (v, m) = (self.lv[last], self.m(last));
            assert!(
                p.rho >= 1
                    && p.a >= self.nfin + 3 * p.rho - 2
                    && p.a.max(1 << self.mp()) <= v.t << v.d
                    && p.mm < m
                    && self.nfin % (1 << p.mm) == 0
                    && self.mp() <= m + 1
                    && last > 0
            );
        }
        if self.zk {
            assert!(self.lv.iter().all(|v| v.g <= 24) && self.rows >= 16 && self.lv[0].t <= 64);
        }
    }
    pub fn aux(&self) -> usize {
        if self.wide() {
            crate::wide::W_AUX
        } else {
            J_AUX
        }
    }
    pub fn ng(&self) -> usize {
        self.nb + 2
    }
    pub fn one(&self) -> u32 {
        (self.zb() * 256 + J_M) as u32
    }
    pub fn encode(&self) -> Vec<u64> {
        let mut v = vec![
            self.nb as u64,
            self.rows as u64,
            self.lanes as u64,
            self.zk as u64 | (self.pin.is_some() as u64) << 1,
            self.ns as u64,
            self.bin as u64,
            self.nfin as u64 | self.dom << 32,
            self.lv.len() as u64,
        ];
        for l in &self.lv {
            v.extend([l.k as u64, l.d as u64, l.t as u64, l.g as u64]);
        }
        if let Some(p) = self.pin {
            v.extend([p.rho as u64, p.a as u64, p.mm as u64]);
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
#[derive(Default)]
pub struct Lc(Option<Box<Vec<(u32, F)>>>);
impl Clone for Lc {
    #[inline(always)]
    fn clone(&self) -> Lc {
        match &self.0 {
            None => Lc(None),
            Some(_) => self.slow(|a| a),
        }
    }
}
impl Lc {
    #[cold]
    #[inline(never)]
    fn slow(&self, f: impl Fn(F) -> F) -> Lc {
        Lc(Some(Box::new(self.s().iter().map(|&(i, a)| (i, f(a))).collect())))
    }
    fn s(&self) -> &[(u32, F)] {
        self.0.as_ref().map_or(&[], |v| &v[..])
    }
    fn one(i: u32, c: F) -> Lc {
        Lc(Some(Box::new(vec![(i, c)])))
    }
    #[inline(always)]
    fn map(&self, f: impl Fn(F) -> F) -> Lc {
        if self.0.is_none() {
            Lc(None)
        } else {
            self.slow(f)
        }
    }
    #[cold]
    #[inline(never)]
    fn ext2(&mut self, o: &Lc, f: impl Fn(F) -> F) {
        self.0.get_or_insert_with(Default::default).extend(o.s().iter().map(|&(i, a)| (i, f(a))));
    }
    #[inline(always)]
    fn ext(&mut self, o: &Lc, f: impl Fn(F) -> F) {
        if o.0.is_some() {
            self.ext2(o, f)
        }
    }
}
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
    /// the three words (columns hold words)
    pub fn unpack(&self) -> [Kv; 3] {
        std::array::from_fn(|j| {
            Kv(Fv {
                v: F::k(self.v.0[j]),
                lc: Lc(self
                    .lc
                    .0
                    .as_ref()
                    .map(|v| Box::new(v.iter().filter(|x| x.1 .0[j] != 0).map(|x| (x.0, F::k(x.1 .0[j]))).collect()))),
            })
        })
    }
    #[inline(always)]
    pub fn add(&self, o: &Fv) -> Fv {
        let mut r = self.clone();
        r.acc(o);
        r
    }
    #[inline(always)]
    pub fn acc(&mut self, o: &Fv) {
        self.v += o.v;
        self.lc.ext(&o.lc, |a| a);
    }
    pub fn scale(&self, c: F) -> Fv {
        Fv { v: self.v * c, lc: self.lc.map(|a| a * c) }
    }
    #[inline(always)]
    pub fn scalek(&self, c: u64) -> Fv {
        Fv { v: self.v.mulk(c), lc: self.lc.map(|a| a.mulk(c)) }
    }
    #[inline(always)]
    pub fn pack(w: &[Kv]) -> Fv {
        let mut r = w[0].0.clone();
        r.v = F([w[0].v(), w[1].v(), w[2].v()]);
        r.lc.ext(&w[1].0.lc, |a| F([0, a.0[0], 0]));
        r.lc.ext(&w[2].0.lc, |a| F([0, 0, a.0[0]]));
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
    /// set-up mode: the column of a single word
    pub fn column(&self) -> u32 {
        let [(c, _)] = self.0.lc.s() else { panic!("not a column") };
        *c
    }
    #[inline(always)]
    pub fn xor(&self, o: &Kv) -> Kv {
        Kv(self.0.add(&o.0))
    }
    pub fn scale(&self, c: u64) -> Kv {
        Kv(self.0.scalek(c))
    }
    /// self += c * bit, for a value known to be 0 or 1
    #[inline(always)]
    pub fn acc_bit(&mut self, b: &Kv, c: u64) {
        self.0.v.0[0] ^= c & 0u64.wrapping_sub(b.v() & 1);
        self.0.lc.ext(&b.0.lc, |a| a.mulk(c));
    }
}
pub enum In<'a> {
    New(u64),
    Wire(&'a Kv),
    Zero,
}
#[derive(Default, Clone, PartialEq)]
pub struct Csr {
    pub ptr: Vec<u32>,
    pub ent: Vec<(u32, F)>,
}
impl Csr {
    fn push(&mut self, lc: &Lc) {
        let mut v = lc.s().to_vec();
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
/// Glue matrices by slot: 4l + (a, b, c, L) for plain lane l; S_DC, S_DA + i, S_DB + i for the dot lane (sum_i a_i b_i = c).
/// Row r of rep stands for the 2^kb rows r*2^kb + copy; its columns in blocks >= tb are shifted by copy. Rows of top follow from base.
pub const NS: usize = 32;
pub const S_DC: usize = 8;
pub const S_DA: usize = 16;
pub const S_DB: usize = 24;
#[derive(Clone)]
pub struct Circuit {
    pub sh: Shape,
    pub kb: usize,
    pub tb: usize,
    pub rep: Vec<Csr>,
    pub top: Vec<Csr>,
    pub vk: Dg,
    pub id: u64,
    /// blocks in use
    pub used: usize,
    pub cache: crate::fast::Cache,
}
impl Circuit {
    pub fn empty(sh: &Shape) -> Circuit {
        Circuit {
            sh: sh.clone(),
            kb: 0,
            tb: 0,
            rep: vec![Csr::default(); NS],
            top: vec![Csr::default(); NS],
            vk: [0; 4],
            id: 0,
            used: 0,
            cache: Default::default(),
        }
    }
    fn tail(&self) -> Vec<u64> {
        let mut v = vec![];
        if self.sh.wide() {
            v.extend(crate::wide::digest());
        }
        let bm = mats();
        for k in 0..3 {
            v.extend(bm.ptr[k].iter().map(|&p| p as u64));
            v.extend(bm.col[k].iter().map(|&p| p as u64));
        }
        v
    }
    /// what vk hashes
    pub fn image(&self) -> Vec<u64> {
        let mut v = self.sh.encode();
        v.reserve(4 * self.nnz() + (1 << 20));
        v.extend([self.kb as u64, self.tb as u64]);
        for m in self.rep.iter().chain(&self.top) {
            v.push(m.ptr.len() as u64);
            v.extend(m.ptr.iter().map(|&p| p as u64));
            for e in &m.ent {
                v.push(e.0 as u64);
                v.extend(e.1 .0);
            }
        }
        v.extend(self.tail());
        v
    }
    /// the circuit as Lean reads it (LoadedCircuitFile.lean)
    pub fn file(&self, id: usize) -> Vec<u64> {
        let s = &self.sh;
        let mut v: Vec<u64> =
            [id, s.zb(), s.cap(), s.words() - J_IO, self.kb, self.tb, s.lanes, s.cap()].map(|x| x as u64).into();
        for m in self.rep.iter().chain(&self.top) {
            v.extend([m.ptr.len() as u64, m.ent.len() as u64]);
            v.extend(m.ptr.iter().map(|&p| p as u64));
            for e in &m.ent {
                v.push(e.0 as u64);
                v.extend(e.1 .0);
            }
        }
        v
    }
    pub fn base(&self, s: usize) -> usize {
        self.rep[s].ptr.len() << self.kb
    }
    pub fn nnz(&self) -> usize {
        self.rep.iter().chain(&self.top).map(|m| m.ent.len()).sum()
    }
}
/// ab[l] = rows of plain lane l; the last entry holds 8 pairs per dot row
pub struct Witness {
    pub w: Vec<u64>,
    pub ab: Vec<Vec<(F, F)>>,
    pub used: usize,
    pub x: [u64; 8],
    pub ok: bool,
}
#[derive(Default, Clone, Debug)]
pub struct Count {
    pub hash: usize,
    pub mul: usize,
    pub dot: usize,
    pub lin: usize,
    pub aux: usize,
    pub alu: usize,
    /// least proof length in words
    pub read: usize,
}
/// Allocation state of a range of blocks: slots lo..hi, block = slot * step + off.
#[derive(Default)]
struct St {
    step: usize,
    off: usize,
    a0: usize,
    a1: usize,
    hi: usize,
    next: usize,
    aux: (usize, usize),
    aux2: (usize, usize),
    alu: usize,
    free: Vec<u32>,
    pend: Vec<Kv>,
    ab: Vec<Vec<(F, F)>>,
    m: Vec<Csr>,
    mul: usize,
    lin: usize,
}
impl St {
    fn new(lo: usize, hi: usize, step: usize, off: usize, ln: usize, ax: usize) -> St {
        St {
            step,
            off,
            hi,
            next: lo,
            aux: (lo, ax),
            aux2: (hi, 2),
            alu: lo,
            ab: vec![vec![]; ln + 1],
            m: vec![Csr::default(); NS],
            ..Default::default()
        }
    }
}
/// A hash call computed ahead (key, message, tweak, output); used only if the inputs match.
#[derive(Clone, Copy, Default)]
pub struct Pre {
    pub x: [u64; 12],
    pub t: u64,
    pub lf: u64,
    pub o: Dg,
}
#[inline(always)]
fn pf<T>(v: &[T], i: usize) {
    unsafe { std::arch::x86_64::_mm_prefetch::<{ std::arch::x86_64::_MM_HINT_ET0 }>(v.as_ptr().wrapping_add(i) as *const i8) }
}
pub struct Cx {
    pub mode: Mode,
    sh: Shape,
    w: Vec<u64>,
    st: usize,
    nw: usize,
    cp: bool,
    pub pre: Vec<Pre>,
    pub pi: usize,
    s: St,
    par: Vec<St>,
    tb: usize,
    top: usize,
    set: u8,
    pub id: u64,
    pub ok: bool,
    pub n: Count,
    /// native mode: every hash input and free word
    pub trace: Option<Vec<u64>>,
    /// set-up: the columns of the words, and the blocks of the calls and adders, in the order taken
    pub taken: [Vec<u32>; 3],
    raw: [Vec<crate::cx::Row>; 2],
}
impl Cx {
    pub fn native() -> Cx {
        Cx::new(
            Mode::Native,
            &Shape {
                nb: 0,
                rows: 0,
                lanes: 1,
                zk: false,
                ns: 0,
                bin: 1,
                nfin: 0,
                dom: 0,
                pin: None,
                lv: vec![Level { k: 5, d: 0, t: 0, g: 0 }],
            },
        )
    }
    pub fn new(mode: Mode, sh: &Shape) -> Cx {
        Cx::with(mode, sh, sh.wide().then(Vec::new))
    }
    /// Witness mode storing only words J_IO.. of each block (stride words - J_IO): blocks below tb in order, then copy by copy; ab holds the lanes of each copy, then of the rest.
    /// buf: empty, or the words of an earlier run of the same circuit (every used word is rewritten).
    pub fn compact(sh: &Shape, buf: Vec<u64>) -> Cx {
        Cx::with(Mode::Witness, sh, Some(buf))
    }
    fn with(mode: Mode, sh: &Shape, buf: Option<Vec<u64>>) -> Cx {
        let cp = buf.is_some();
        let st = if cp { sh.words() - J_IO } else { sh.stride() };
        let zb = sh.zb();
        let mut c = Cx {
            mode,
            sh: sh.clone(),
            w: vec![],
            st,
            nw: sh.words(),
            cp,
            pre: vec![],
            pi: 0,
            s: St::new(zb, sh.cap(), 1, 0, sh.lanes, sh.aux()),
            par: vec![],
            tb: 0,
            top: zb + 1,
            set: 1,
            id: 0,
            ok: true,
            n: Count::default(),
            trace: None,
            taken: Default::default(),
            raw: Default::default(),
        };
        c.s.next += 1;
        if mode != Mode::Native {
            sh.check();
            c.w = match buf {
                Some(b) if !b.is_empty() => b,
                _ => vec![0; if cp { st * sh.cap() } else { st * sh.cap().next_multiple_of(64) }],
            };
            (c.s.a0, c.s.a1) = (0usize.wrapping_sub(J_IO * cp as usize), st);
            let o = c.at(zb, J_M);
            c.w[o] = 1;
        }
        c
    }
    #[inline(always)]
    fn at(&self, slot: usize, j: usize) -> usize {
        (slot * self.s.a1 + j).wrapping_add(self.s.a0)
    }
    /// Keep blocks below tb for ordinary use and split the rest among k (a power of two) copies that must run identical gadget code.
    pub fn parallel(&mut self, tb: usize, k: usize) {
        assert!(k.is_power_of_two() && self.par.is_empty());
        self.tb = (tb + k - 1) / k * k;
        assert!(self.top <= self.tb && self.tb > self.sh.zb());
        self.s.hi = self.tb;
        self.s.aux2.0 = self.tb;
        self.par = (0..k).map(|c| St::new(self.tb / k, self.sh.cap() / k, k, c, self.sh.lanes, self.sh.aux())).collect();
        let (st, lo, n) = (self.st, self.tb / k, (self.sh.cap() - self.tb) / k);
        for (c, p) in self.par.iter_mut().enumerate() {
            (p.a0, p.a1) = if self.cp { (((self.tb + c * n - lo) * st).wrapping_sub(J_IO), st) } else { (c * st, k * st) };
            if self.mode == Mode::Witness {
                for a in &mut p.ab {
                    a.reserve(6 * n);
                }
            }
        }
    }
    pub fn copy<T>(&mut self, i: usize, f: impl FnOnce(&mut Cx) -> T) -> T {
        if self.par.is_empty() {
            return f(self);
        }
        std::mem::swap(&mut self.s, &mut self.par[i]);
        let r = f(self);
        std::mem::swap(&mut self.s, &mut self.par[i]);
        r
    }
    #[inline(always)]
    fn var(&mut self, slot: usize, j: usize, v: u64) -> Kv {
        let blk = slot * self.s.step + self.s.off;
        if self.mode != Mode::Native {
            let i = self.at(slot, j);
            self.w[i] = v;
            self.top = self.top.max(blk + 1);
        }
        Kv(Fv { v: F::k(v), lc: if self.mode == Mode::Setup { Lc::one((blk * 256 + j) as u32, F::ONE) } else { Lc(None) } })
    }
    #[inline(always)]
    pub fn cf(&self, c: F) -> Fv {
        Fv { v: c, lc: if self.mode == Mode::Setup && !c.is_zero() { Lc::one(self.sh.one(), c) } else { Lc(None) } }
    }
    #[inline(always)]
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
        assert!(i < 8 && self.set >> i & 1 == 0);
        self.set |= 1 << i;
        let p = self.var(self.sh.zb(), J_M + i, v.v());
        self.eqk(&p, v);
    }
    /// A fresh unconstrained word.
    #[inline(always)]
    pub fn word(&mut self, v: u64) -> Kv {
        self.n.aux += 1;
        if let Some(t) = &mut self.trace {
            t.push(v);
        }
        if self.mode == Mode::Native {
            return self.ck(v);
        }
        let k = self.place(v);
        if self.mode == Mode::Setup {
            self.taken[0].push(k.column());
        }
        k
    }
    #[inline(always)]
    fn place(&mut self, v: u64) -> Kv {
        let s = &mut self.s;
        if let Some(i) = s.free.pop() {
            return self.var(i as usize >> 8, i as usize & 255, v);
        }
        if s.aux.1 >= self.nw {
            s.aux = (s.aux.0 + 1, self.sh.aux());
        }
        if s.aux.0 < s.hi && s.aux.1 < self.nw {
            s.aux.1 += 1;
            let a = s.aux;
            return self.var(a.0, a.1 - 1, v);
        }
        if s.aux2.1 == 2 {
            assert!(s.aux2.0 > s.alu && !self.sh.wide(), "out of auxiliary words");
            s.aux2 = (s.aux2.0 - 1, 0);
        }
        s.aux2.1 += 1;
        let a = s.aux2;
        self.var(a.0, J_X + a.1 - 1, v)
    }
    #[inline(always)]
    pub fn elem(&mut self, v: F) -> Fv {
        if self.mode == Mode::Native {
            self.n.aux += 3;
            if let Some(t) = &mut self.trace {
                t.extend(v.0);
            }
            return Fv { v, lc: Lc(None) };
        }
        let s = &self.s;
        if self.mode == Mode::Witness && s.free.is_empty() && s.aux.1 + 3 <= self.nw && s.aux.0 < s.hi {
            self.top = self.top.max(s.aux.0 * s.step + s.off + 1);
            let i = self.at(s.aux.0, s.aux.1);
            self.s.aux.1 += 3;
            self.n.aux += 3;
            pf(&self.w, i + 2 * self.s.a1);
            self.w[i..i + 3].copy_from_slice(&v.0);
            return Fv { v, lc: Lc(None) };
        }
        self.elem3(v)
    }
    fn elem3(&mut self, v: F) -> Fv {
        let n = self.s.free.len();
        if self.mode == Mode::Witness && n >= 3 {
            for k in 0..3 {
                let i = self.s.free[n - 1 - k] as usize;
                let i = self.at(i >> 8, i & 255);
                self.w[i] = v.0[k];
            }
            self.s.free.truncate(n - 3);
            self.n.aux += 3;
            return Fv { v, lc: Lc(None) };
        }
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
    #[inline(always)]
    fn rec(&mut self, a: &Fv, b: &Fv, c: &Fv) {
        self.n.mul += 1;
        if self.mode == Mode::Native {
            return;
        }
        let l = self.s.mul & (self.sh.lanes - 1);
        self.s.mul += 1;
        let u = &mut self.s.ab[l];
        pf(u, u.len() + 24);
        u.push((a.v, b.v));
        if self.mode == Mode::Setup {
            for (k, x) in [a, b, c].iter().enumerate() {
                self.s.m[4 * l + k].push(&x.lc);
            }
        }
    }
    /// c + sum of products, one gate and one fresh element per 8 products
    pub fn dot<'a>(&mut self, p: impl IntoIterator<Item = (&'a Fv, &'a Fv)>, c: &Fv) -> Fv {
        let mut p = p.into_iter().fuse();
        let mut c = c.clone();
        while let Some(f) = p.next() {
            let (mut g, mut n) = ([f; 8], 1);
            while n < 8 {
                let Some(x) = p.next() else { break };
                g[n] = x;
                n += 1;
            }
            let g = &g[..n];
            if g.len() == 1 {
                return self.mul_add(g[0].0, g[0].1, &c);
            }
            let mut s = Wide::zero();
            for (a, b) in g {
                s.acc(a.v.wide(&b.v));
            }
            let o = self.elem(s.red() + c.v);
            self.recd(g, &o.add(&c));
            c = o;
        }
        c
    }
    #[inline(always)]
    fn recd(&mut self, g: &[(&Fv, &Fv)], c: &Fv) {
        self.n.dot += 1;
        if self.mode != Mode::Native {
            let l = self.sh.lanes;
            for i in 0..8 {
                pf(&self.s.ab[l], self.s.ab[l].len() + 24 + i);
            }
            self.s.ab[l].extend((0..8).map(|i| g.get(i).map_or((F::ZERO, F::ZERO), |x| (x.0.v, x.1.v))));
        }
        if self.mode == Mode::Setup {
            self.s.m[S_DC].push(&c.lc);
            for i in 0..8 {
                let z = Lc(None);
                self.s.m[S_DA + i].push(g.get(i).map_or(&z, |x| &x.0.lc));
                self.s.m[S_DB + i].push(g.get(i).map_or(&z, |x| &x.1.lc));
            }
        }
    }
    /// sum of up to 8 products = c
    pub fn dot_is(&mut self, g: &[(&Fv, &Fv)], c: &Fv) {
        assert!(g.len() <= 8);
        self.ok &= g.iter().fold(F::ZERO, |s, x| s + x.0.v * x.1.v) == c.v;
        self.recd(g, c);
    }
    #[inline(always)]
    fn call(&mut self) -> usize {
        self.n.hash += 1;
        let b = self.s.next;
        if self.mode != Mode::Native {
            self.s.next += 1;
            assert!(b < self.s.hi, "out of blocks");
        }
        if self.mode == Mode::Setup {
            self.taken[1].push((b * self.s.step + self.s.off) as u32);
        }
        b
    }
    fn adder(&mut self) -> usize {
        self.n.alu += 1;
        assert!(!self.sh.wide());
        let b = self.s.alu;
        if self.mode != Mode::Native {
            self.s.alu += 1;
            assert!(b < self.s.aux2.0, "out of adders");
        }
        if self.mode == Mode::Setup {
            self.taken[2].push((b * self.s.step + self.s.off) as u32);
        }
        b
    }
    /// For compiled constraints (cx.rs), outside the copies and in set-up mode.
    pub fn one(&self) -> u32 {
        self.sh.one()
    }
    pub fn wide(&self) -> bool {
        self.sh.wide()
    }
    pub fn copies(&self) -> (usize, usize) {
        (1, 0)
    }
    pub fn alloc_block(&mut self, _: crate::cx::Part) -> u32 {
        let b = self.call();
        self.top = self.top.max(b + 1);
        b as u32
    }
    pub fn alloc_adder(&mut self, _: crate::cx::Part) -> u32 {
        let b = self.adder();
        self.top = self.top.max(b + 1);
        b as u32
    }
    pub fn alloc_word(&mut self, _: crate::cx::Part) -> u32 {
        self.word(0).column()
    }
    pub fn release_cur(&mut self, _: crate::cx::Part, b: u32) {
        self.s.free.extend((0..4).map(|w| 256 * b + (J_CUR + w) as u32));
    }
    pub fn push_row(&mut self, _: crate::cx::Part, over_k: bool, mut r: crate::cx::Row) {
        r.ps.retain(|p| !p.0.is_empty() && !p.1.is_empty());
        assert!(r.ps.len() <= 8);
        self.raw[over_k as usize].push(r);
    }
    /// Appends the compiled rows to the matrices, moving rows out of a lane that is full.
    fn append(&mut self) {
        let [f, k] = std::mem::take(&mut self.raw);
        let (cap, lc) = (1 << self.sh.ng(), |f: &crate::cx::Form| Lc(Some(Box::new(f.clone()))));
        let room = |s: usize| cap - self.s.m[s].ptr.len() - self.par.iter().map(|p| p.m[s].ptr.len()).sum::<usize>();
        let (rm, rl, rd) = (room(0), room(3), room(S_DC));
        let [mut mul, mut lin, mut dot] = crate::cx::deal(f, k, rm);
        while lin.len() > rl {
            let r = lin.pop().unwrap();
            if mul.len() < rm {
                mul.push(r)
            } else {
                dot.push(r)
            }
        }
        while mul.len() > rm {
            dot.push(mul.pop().unwrap());
        }
        while dot.len() > rd && dot.last().unwrap().ps.len() < 2 {
            mul.push(dot.pop().unwrap());
        }
        (self.n.mul, self.n.lin, self.n.dot) = (cap - rm + mul.len(), cap - rl + lin.len(), cap - rd + dot.len());
        let none = (vec![], vec![]);
        let m = &mut self.s.m;
        for r in &mul {
            let p = r.ps.first().unwrap_or(&none);
            m[0].push(&lc(&p.0));
            m[1].push(&lc(&p.1));
            m[2].push(&lc(&r.c));
        }
        for r in &lin {
            m[3].push(&lc(&r.c));
        }
        for r in &dot {
            m[S_DC].push(&lc(&r.c));
            for i in 0..8 {
                let p = r.ps.get(i).unwrap_or(&none);
                m[S_DA + i].push(&lc(&p.0));
                m[S_DB + i].push(&lc(&p.1));
            }
        }
    }
    /// Witness mode: sets a word, by its column.
    pub fn set(&mut self, c: u32, v: u64) {
        let i = self.at(c as usize >> 8, c as usize & 255);
        self.w[i] = v;
    }
    /// Witness mode: the factors in the compiled rows of ci, once their words are set, and a test of these rows.
    pub fn complete(&mut self, ci: &Circuit) {
        use rayon::prelude::*;
        let (w, st) = (&self.w, self.st);
        let ev = |s: usize, r: usize| {
            ci.top[s].row(r).iter().fold(F::ZERO, |a, e| a + e.1.mulk(w[(e.0 as usize >> 8) * st + (e.0 as usize & 255)]))
        };
        let (a, b) = (self.s.ab[0].len(), self.s.ab[1].len() / 8);
        let x: Vec<_> = (a..ci.top[0].ptr.len()).into_par_iter().map(|r| (ev(0, r), ev(1, r))).collect();
        let y: Vec<_> = (8 * b..8 * ci.top[S_DC].ptr.len())
            .into_par_iter()
            .map(|i| (ev(S_DA + i % 8, i / 8), ev(S_DB + i % 8, i / 8)))
            .collect();
        self.ok &= x.par_iter().enumerate().all(|(i, p)| p.0 * p.1 == ev(2, a + i))
            && y.par_chunks(8).enumerate().all(|(i, g)| g.iter().fold(F::ZERO, |s, p| s + p.0 * p.1) == ev(S_DC, b + i))
            && (0..ci.top[3].ptr.len()).into_par_iter().all(|r| ev(3, r).is_zero());
        self.s.ab[0].extend(x);
        self.s.ab[1].extend(y);
        self.top = self.top.max(ci.used);
    }
    /// The 64-byte output block of one compression on wired words.
    pub fn xofl(&mut self, t: &Kv, lf: u64, w: &[Kv]) -> Vec<Kv> {
        let blk = self.call();
        for i in 0..12 {
            self.inp(blk, if i < 4 { J_K + i } else { J_M + i - 4 }, &In::Wire(&w[i]));
        }
        self.inp(blk, J_T, &In::Wire(t));
        let ctl = self.ck(lf | if self.sh.wide() { 1 } else { 129 } << CTL);
        let hi = if self.sh.wide() {
            self.s.free.extend((0..4).map(|w| (blk * 256 + J_CUR + w) as u32));
            crate::wide::J_HI
        } else {
            J_CUR
        };
        self.inp(blk, J_LF, &In::Wire(&ctl));
        let o = compress64(&std::array::from_fn(|i| w[i].v()), &std::array::from_fn(|i| w[4 + i].v()), t.v(), lf);
        (0..8).map(|i| self.var(blk, [J_OUT, hi][i / 4] + i % 4, o[i / 4][i % 4])).collect()
    }
    #[inline(always)]
    pub fn mul(&mut self, a: &Fv, b: &Fv) -> Fv {
        let c = self.elem(a.v * b.v);
        self.rec(a, b, &c);
        c
    }
    /// a * b + c as a fresh element
    #[inline(always)]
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
    /// a / b with the quotient supplied
    pub fn div_by(&mut self, a: &Fv, b: &Fv, q: F) -> Fv {
        let q = self.elem(q);
        self.enforce(&q, b, a);
        q
    }
    pub fn zero(&mut self, a: &Fv) {
        self.ok &= a.v.is_zero();
        self.n.lin += 1;
        if self.mode == Mode::Setup {
            self.s.m[4 * (self.s.lin % self.sh.lanes) + 3].push(&a.lc);
            self.s.lin += 1;
        }
    }
    #[inline(always)]
    pub fn eqk(&mut self, a: &Kv, b: &Kv) {
        self.ok &= a.v() == b.v();
        if self.mode != Mode::Setup {
            return;
        }
        self.s.pend.push(a.xor(b));
        if self.s.pend.len() == 3 {
            let p = Fv::pack(&self.s.pend);
            self.s.pend.clear();
            self.zero(&p);
        }
    }
    pub fn eqd(&mut self, a: &Dv, b: &Dv) {
        for i in 0..4 {
            self.eqk(&a[i], &b[i]);
        }
    }
    #[inline(always)]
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
    /// if b { y } else { x }, b a bit
    pub fn selk(&mut self, b: &Kv, x: &Kv, y: &Kv) -> Kv {
        self.mulk(b, &x.xor(y)).xor(x)
    }
    #[inline(always)]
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
    /// One compression with inputs (key 4 words, message 8 words). With sel = (cur, e), input words 2h, 2h+1 equal cur[2h % 4..] for each set bit h < 6 of e.
    pub fn compress(&mut self, t: &Kv, lf: &Kv, inp: &[In; 12], sel: Option<(&Dv, Kv)>) -> ([Kv; 12], Dv) {
        let blk = self.call();
        if self.mode != Mode::Setup {
            let x: [u64; 12] = std::array::from_fn(|i| match &inp[i] {
                In::New(v) => *v,
                In::Wire(k) => k.v(),
                In::Zero => 0,
            });
            if let Some(t) = &mut self.trace {
                t.extend(x);
            }
            let o = match self.pre.get(self.pi) {
                Some(p) if (0..12).fold((p.t ^ t.v()) | (lf.v() ^ p.lf), |s, i| s | p.x[i] ^ x[i]) == 0 => {
                    self.pi += 1;
                    p.o
                }
                _ => compress(x[..4].try_into().unwrap(), x[4..].try_into().unwrap(), t.v(), lf.v()),
            };
            self.ok &= lf.v() & !0xff_0000_00ff == 0;
            if let Some((cur, e)) = &sel {
                self.ok &= e.v() < 64;
                for i in 0..12 {
                    self.ok &= e.v() >> (i / 2) & 1 == 0 || x[i] == cur[i % 4].v();
                }
            }
            if self.mode == Mode::Witness {
                self.top = self.top.max(blk * self.s.step + self.s.off + 1);
                let i = self.at(blk, J_T);
                for k in 0..4 {
                    pf(&self.w, i + 3 * self.s.a1 + 7 * k);
                }
                let z = &mut self.w[i..i + 22];
                z[10..14].copy_from_slice(&x[..4]);
                z[2..10].copy_from_slice(&x[4..]);
                z[0] = t.v();
                z[1] = lf.v() ^ 1 << CTL;
                z[18..].copy_from_slice(&o);
                if let Some((cur, e)) = &sel {
                    z[1] ^= kmul(e.v(), 2 << CTL);
                    for w in 0..4 {
                        z[14 + w] = cur[w].v();
                    }
                } else {
                    self.s.free.extend((0..4).map(|w| (blk * 256 + J_CUR + w) as u32));
                }
            }
            let k = |v: u64| Kv(Fv { v: F::k(v), lc: Lc(None) });
            return (x.map(k), o.map(k));
        }
        let iv: [Kv; 12] = std::array::from_fn(|i| self.inp(blk, if i < 4 { J_K + i } else { J_M + i - 4 }, &inp[i]));
        self.inp(blk, J_T, &In::Wire(t));
        let mut ctl = lf.xor(&self.ck(1 << CTL)); // the caller keeps lf inside 0xff_0000_00ff
        if let Some((cur, e)) = sel {
            self.ok &= e.v() < 64;
            ctl = ctl.xor(&e.scale(2 << CTL));
            for w in 0..4 {
                self.inp(blk, J_CUR + w, &In::Wire(&cur[w]));
            }
            for i in 0..12 {
                self.ok &= e.v() >> (i / 2) & 1 == 0 || iv[i].v() == cur[i % 4].v();
            }
        } else if self.mode != Mode::Native {
            for w in 0..4 {
                self.s.free.push((blk * 256 + J_CUR + w) as u32);
            }
        }
        self.inp(blk, J_LF, &In::Wire(&ctl));
        self.ok &= lf.v() & !0xff_0000_00ff == 0;
        let o = compress(&std::array::from_fn(|i| iv[i].v()), &std::array::from_fn(|i| iv[4 + i].v()), t.v(), lf.v());
        let out = std::array::from_fn(|w| self.var(blk, J_OUT + w, o[w]));
        (iv, out)
    }
    pub fn kx(&self, k: &Dv, i: usize) -> Dv {
        let c = cls(i);
        std::array::from_fn(|j| k[j].xor(&self.ck(c[j])))
    }
    /// parent nodes over chunk values
    pub fn parents_t(&mut self, tg: &Kv, lv: u64, at: usize, k: &Dv, cv: &[Dv], root: bool) -> Dv {
        if cv.len() == 1 {
            return cv[0].clone();
        }
        let h = cv.len().next_power_of_two() / 2;
        let (a, b) = (self.parents_t(tg, lv, at, k, &cv[..h], false), self.parents_t(tg, lv, at + h, k, &cv[h..], false));
        let lf = self.ck(64 | (20 | 8 * root as u64) << 32);
        let t = tg.xor(&self.ck(ctag(5, lv << 5 | h as u64, at as u64)));
        self.compress(&t, &lf, &std::array::from_fn(|i| In::Wire([k, &a, &b][i / 4].get(i % 4).unwrap())), None).1
    }
    /// keyed hash in role 7 (rank field 255); class 1 header, 2, 3 pads; parents have bit 11 of the class
    pub fn kh7(&mut self, cl: u64, k: &Dv, v: Vec<In>) -> (Vec<Kv>, Dv) {
        let n = v.len();
        let mut it = v.into_iter();
        let (mut s, mut o, mut cv) = (k.clone(), vec![], vec![]);
        let nb = n.max(1).div_ceil(8);
        for i in 0..nb {
            let (t, l, q) = (self.ck(cbase(255 << 12) | ctag(7, cl, i as u64)), self.ck(lfk(i, n)), s.clone());
            let r = self.compress(
                &t,
                &l,
                &std::array::from_fn(|j| {
                    if j < 4 {
                        In::Wire(&q[j])
                    } else {
                        match it.next() {
                            Some(In::New(x)) => In::New(x),
                            Some(In::Wire(x)) => In::Wire(x),
                            _ => In::Zero,
                        }
                    }
                }),
                None,
            );
            o.extend_from_slice(&r.0[4..]);
            s = r.1;
            if i % 16 == 15 || i + 1 == nb {
                cv.push(std::mem::replace(&mut s, k.clone()));
            }
        }
        o.truncate(n);
        let t = self.ck(cbase(255 << 12) | ctag(2, 0, 0));
        (o, self.parents_t(&t, 64 | cl, 0, k, &cv, true))
    }
    /// binary node; b is the position bit
    pub fn node2k(&mut self, t: &Kv, k: &Dv, cur: &Dv, b: &Kv, s: &Dg) -> Dv {
        self.node2l(t, LF, k, cur, b, s)
    }
    pub fn node2l(&mut self, t: &Kv, lf: u64, k: &Dv, cur: &Dv, b: &Kv, s: &Dg) -> Dv {
        let (lf, mut e) = (self.ck(lf), self.ck(12));
        e.acc_bit(b, 60);
        let inp = std::array::from_fn(|i| {
            if i < 4 {
                In::Wire(&k[i])
            } else {
                In::New(if i as u64 / 4 == 1 + b.v() { cur[i % 4].v() } else { s[i % 4] })
            }
        });
        self.compress(t, &lf, &inp, Some((cur, e))).1
    }
    /// (x + y + cin mod 2^64, carry out, x & y); cin must be a bit.
    pub fn alu(&mut self, x: &Kv, y: &Kv, cin: &Kv) -> (Kv, Kv, Kv) {
        let blk = self.adder();
        let xx = self.inp(blk, J_X, &In::Wire(x));
        let yy = self.inp(blk, J_Y, &In::Wire(y));
        let cb = kmul(cin.v(), 2) >> 1 & 1;
        let s = x.v() as u128 + y.v() as u128 + cb as u128;
        let c = self.var(blk, J_C, s as u64 ^ x.v() ^ y.v());
        let co = self.var(blk, J_CO, (s >> 64) as u64 | cb << 1).xor(&cin.scale(2));
        self.rec(&co.0, &co.0, &co.0);
        let an = self.var(blk, J_AND, x.v() & y.v());
        (xx.xor(&yy).xor(&c), co, an)
    }
    /// bit [x < y] for little-endian multi-word integers
    pub fn less(&mut self, x: &[Kv], y: &[Kv]) -> Kv {
        if self.sh.wide() {
            assert!(x.len() == 1);
            let (a, b) = (self.bits(&x[0], 0, 16), self.bits(&y[0], 0, 16));
            let mut l = Kv::default();
            for i in 0..16 {
                l = self.selk(&a[i].xor(&b[i]), &l, &b[i]);
            }
            return l;
        } // no adder: both below 2^16
        let mut c = self.ck(1);
        let f = self.ck(!0);
        for i in 0..x.len() {
            c = self.alu(&x[i], &y[i].xor(&f), &c).1;
        }
        c.xor(&self.ck(1))
    }
    pub fn finish(mut self) -> (Witness, Option<Circuit>) {
        let fl = |c: &mut Cx| {
            while !c.s.pend.is_empty() {
                c.eqk(&Kv::default(), &Kv::default());
            }
        };
        for i in 1..8 {
            if self.set >> i & 1 == 0 {
                let v = self.ck(if i == 5 { self.id } else { 0 });
                self.public(i, &v);
            }
        } // unset public words: the id in word 5, else zero
        fl(&mut self);
        let k = self.par.len();
        for i in 0..k {
            self.copy(i, fl);
        }
        if self.mode == Mode::Setup && !self.sh.wide() {
            self.append();
        }
        let ln = self.sh.lanes;
        let ab: Vec<Vec<(F, F)>> = if self.cp && self.mode == Mode::Witness {
            self.par.iter_mut().chain([&mut self.s]).flat_map(|p| std::mem::take(&mut p.ab)).collect()
        } else {
            (0..=ln)
                .map(|l| {
                    let u = if l == ln { 8 } else { 1 };
                    let mut v = Vec::with_capacity(self.par.iter().chain([&self.s]).map(|p| p.ab[l].len()).sum());
                    if k > 0 {
                        for r in 0..self.par[0].ab[l].len() / u {
                            for p in &self.par {
                                v.extend(&p.ab[l][r * u..(r + 1) * u]);
                            }
                        }
                    }
                    v.extend(&self.s.ab[l]);
                    assert!(v.len() <= u << self.sh.ng(), "out of glue rows {:?}", self.n);
                    v
                })
                .collect()
        };
        let o = self.at(self.sh.zb(), J_M);
        let x = std::array::from_fn(|i| self.w[o + i]);
        let c = (self.mode == Mode::Setup).then(|| {
            let mut c = Circuit::empty(&self.sh);
            c.id = self.id;
            c.used = self.top;
            c.top = std::mem::take(&mut self.s.m);
            if k > 0 {
                (c.kb, c.tb, c.rep) = (k.trailing_zeros() as usize, self.tb, self.par[0].m.clone());
                for (i, p) in self.par.iter_mut().enumerate() {
                    for m in &mut p.m {
                        for e in &mut m.ent {
                            if e.0 as usize >> 8 >= c.tb {
                                assert_eq!(e.0 as usize >> 8 & (k - 1), i);
                                e.0 -= 256 * i as u32;
                            }
                        }
                    }
                    assert!(p.m == c.rep, "copies differ");
                }
            }
            for s in 0..NS {
                assert!(c.base(s) + c.top[s].ptr.len() <= 1 << self.sh.ng(), "out of glue rows {:?}", self.n);
            }
            c.vk = plain(&c.image());
            c
        });
        (Witness { w: self.w, ab, used: self.top, x, ok: self.ok }, c)
    }
}
