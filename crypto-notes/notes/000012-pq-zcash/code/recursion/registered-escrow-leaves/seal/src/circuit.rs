// lane circuit, generic over the wire ring
use crate::base::*;
use crate::field16::*;
use std::arch::x86_64::*;
pub trait Cx {
    type T: Copy;
    fn w(&mut self, i: usize) -> Self::T;
    fn k(&mut self, c: u32) -> Self::T;
    fn x(&mut self, a: &Self::T, b: &Self::T) -> Self::T;
    fn rot(&mut self, a: &Self::T, n: u32, mask: u32) -> Self::T; // rotl(a,n)&mask
    fn bc(&mut self, a: &Self::T, b: u32) -> Self::T;
    fn prod(&mut self, h: usize, a: &Self::T, b: &Self::T);
    fn lin(&mut self, h: usize, a: &Self::T);
    fn fin(&mut self, h: usize);
    fn gv(&mut self, h: usize, b: &Self::T, i: usize) {
        let v = self.w(i);
        self.prod(h, b, &v);
        self.fin(h)
    }
    fn own(&mut self, h: usize) -> Self::T {
        let o = self.w(h);
        self.lin(h, &o);
        self.fin(h);
        o
    }
    fn carry(&mut self, h: usize, _x: &Self::T, _y: &Self::T) -> Self::T {
        self.w(h)
    }
}
#[derive(Clone, Default, Debug)]
pub struct Lay {
    pub a: usize,
    pub b: usize,
    pub nf: usize,
    pub kr: usize,
    pub xw: usize,
    pub cur: Vec<usize>,
    pub out: Vec<usize>,
    pub ch: Vec<usize>,
    pub ca: Vec<usize>,
    pub cp: Vec<usize>,
    pub ks: Vec<usize>,
    pub sel: usize,
    pub key: usize,
    pub d: usize,
    pub kcur: usize,
    pub x: usize,
    pub pw: usize,
    pub nw: usize,
    pub ptw: usize,
    pub ppc: usize,
    pub prc: usize,
    pub pin: usize,
    pub pv: usize,
    pub nvw: usize,
    pub nt: usize,
}
impl Lay {
    pub fn new(a: usize, b: usize, nf: usize, kr: usize, xw: usize) -> Lay {
        let mut l = Lay { a, b, nf, kr, xw, ..Default::default() };
        let mut n = 0;
        let mut al = |k: usize| {
            n += k;
            n - k
        };
        for _ in 0..a {
            l.cur.push(al(8));
            l.out.push(al(8))
        }
        for _ in 0..nf {
            l.ch.push(al(24))
        }
        l.sel = al(1);
        l.d = al(4);
        if b > 0 {
            l.key = al(8)
        }
        l.ks = vec![0; kr + 1];
        if kr > 0 {
            l.ks[0] = al(50);
            l.ks[kr] = al(50);
            l.kcur = al(16)
        }
        l.x = al(xw);
        l.pw = al(0);
        for _ in nf..a {
            l.ch.push(al(24))
        }
        for _ in 0..a {
            l.ca.push(al(336))
        }
        for _ in 0..b {
            l.cp.push(al(224))
        }
        for r in 1..kr {
            l.ks[r] = al(50)
        }
        l.nw = al(0);
        l.ptw = al(2 * a);
        l.ppc = al(b);
        l.prc = al(2 * kr);
        l.pin = al(4);
        l.nvw = 1 + 16 * b;
        l.pv = al(l.nvw);
        l.nt = n.div_ceil(16) * 16;
        l
    }
    /// word that hosts the gate of disclosed word j
    pub fn vhost(&self, j: usize) -> usize {
        if j == 0 { self.d } else { self.ch[(j - 1) / 16] + 8 + (j - 1) % 16 }
    }
}
const IV: [u32; 4] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A];
const PM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const GI: [[usize; 4]; 8] = [
    [0, 4, 8, 12],
    [1, 5, 9, 13],
    [2, 6, 10, 14],
    [3, 7, 11, 15],
    [0, 5, 10, 15],
    [1, 6, 11, 12],
    [2, 7, 8, 13],
    [3, 4, 9, 14],
];
#[inline(always)]
fn add<C: Cx>(c: &mut C, h: &mut usize, x: &C::T, y: &C::T) -> C::T {
    let co = c.carry(*h, x, y);
    let ci = c.rot(&co, 1, !1);
    let a = c.x(x, &ci);
    let b = c.x(y, &ci);
    c.prod(*h, &a, &b);
    let l = c.x(&ci, &co);
    c.lin(*h, &l);
    c.fin(*h);
    *h += 1;
    c.x(&a, y)
}
pub fn comp<C: Cx>(c: &mut C, mut h: usize, cv: &[C::T], m: &[C::T], tw: [C::T; 4]) -> Vec<C::T> {
    let mut v = cv.to_vec();
    for i in IV {
        let t = c.k(i);
        v.push(t)
    }
    v.extend(tw);
    let mut s: [usize; 16] = std::array::from_fn(|i| i);
    for _ in 0..7 {
        for (g, &[a, b, e, d]) in GI.iter().enumerate() {
            for (q, r1, r2) in [(0, 16, 20), (1, 24, 25)] {
                v[a] = add(c, &mut h, &v[a], &v[b]);
                if m.len() > 0 {
                    v[a] = add(c, &mut h, &v[a], &m[s[2 * g + q]])
                }
                let t = c.x(&v[d], &v[a]);
                v[d] = c.rot(&t, r1, !0);
                v[e] = add(c, &mut h, &v[e], &v[d]);
                let t = c.x(&v[b], &v[e]);
                v[b] = c.rot(&t, r2, !0);
            }
        }
        s = std::array::from_fn(|i| s[PM[i]])
    }
    v
}
fn ws<C: Cx>(c: &mut C, i: usize, n: usize) -> Vec<C::T> {
    (i..i + n).map(|j| c.w(j)).collect()
}
pub fn app<C: Cx>(c: &mut C, l: &Lay, s: usize) {
    let ch = ws(c, l.ch[s], 24);
    let se = c.w(l.sel);
    let (e1, e2) = (c.bc(&se, 2 * s as u32), c.bc(&se, 2 * s as u32 + 1));
    for j in 0..8 {
        let h = l.cur[s] + j;
        let t = c.x(&ch[j], &ch[8 + j]);
        c.prod(h, &e1, &t);
        let t = c.x(&ch[j], &ch[16 + j]);
        c.prod(h, &e2, &t);
        c.lin(h, &ch[j]);
        c.own(h);
    }
    let tw = [c.w(l.ptw + 2 * s), c.k(0), c.k(64), c.w(l.ptw + 2 * s + 1)];
    let v = comp(c, l.ca[s], &ch[..8], &ch[8..], tw);
    for j in 0..8 {
        let t = c.x(&v[j], &v[j + 8]);
        c.lin(l.out[s] + j, &t);
        c.own(l.out[s] + j);
    }
}
pub fn prg<C: Cx>(c: &mut C, l: &Lay, s: usize) {
    let k = ws(c, l.key, 8);
    let tw = [c.w(l.ppc + s), c.k(0), c.k(0), c.k(27)];
    let v = comp(c, l.cp[s], &k, &[], tw);
    let se = c.w(l.sel);
    let b = c.bc(&se, 16);
    for j in 0..16 {
        let p = if j < 8 { c.x(&v[j], &v[j + 8]) } else { c.x(&v[j], &k[j - 8]) };
        let h = l.ch[s] + 8 + j;
        let (u, z) = (c.w(l.ch[s] + j % 8), c.w(h));
        let d = c.x(&u, &z);
        let t = c.x(&p, &d);
        c.prod(h, &b, &t);
        c.gv(h, &b, l.pv + 1 + 16 * s + j)
    }
}
fn r64<C: Cx>(c: &mut C, a: &C::T, b: &C::T, n: u32) -> (C::T, C::T) {
    let (a, b, n) = if n >= 32 { (b, a, n - 32) } else { (a, b, n) };
    if n == 0 {
        return (*a, *b);
    }
    let m = !0u32 << n;
    let (p, q, r, s) = (c.rot(a, n, m), c.rot(b, n, !m), c.rot(b, n, m), c.rot(a, n, !m));
    (c.x(&p, &q), c.x(&r, &s))
}
pub fn kec<C: Cx>(c: &mut C, l: &Lay) {
    if l.kr == 0 {
        return;
    }
    let mut a = ws(c, l.ks[0], 50);
    let se = c.w(l.sel);
    let e = c.bc(&se, 15);
    for j in 0..16 {
        let t = c.x(&a[j], &a[16 + j]);
        c.prod(l.kcur + j, &e, &t);
        c.lin(l.kcur + j, &a[j]);
        c.own(l.kcur + j);
    }
    let i1 = c.w(l.pin + 1);
    for j in 32..50 {
        let k = if j == 32 { c.w(l.pin + 3) } else { c.k(if j == 33 { 1 << 31 } else { 0 }) };
        let t = c.x(&a[j], &k);
        c.prod(l.ks[0] + j, &i1, &t);
        c.fin(l.ks[0] + j)
    }
    for r in 0..l.kr {
        let mut p = a[..10].to_vec();
        for i in 10..50 {
            p[i % 10] = c.x(&p[i % 10], &a[i])
        }
        let mut d = vec![];
        for x in 0..5 {
            let (u, v) = r64(c, &p[2 * ((x + 1) % 5)], &p[2 * ((x + 1) % 5) + 1], 1);
            d.push(c.x(&u, &p[2 * ((x + 4) % 5)]));
            d.push(c.x(&v, &p[2 * ((x + 4) % 5) + 1]))
        }
        let mut b = a.clone();
        for i in 0..25 {
            let (x, y) = (i % 5, i / 5);
            let (u, v) = (c.x(&a[2 * i], &d[2 * x]), c.x(&a[2 * i + 1], &d[2 * x + 1]));
            let j = y + 5 * ((2 * x + 3 * y) % 5);
            (b[2 * j], b[2 * j + 1]) = r64(c, &u, &v, RO[i])
        }
        for i in 0..50 {
            let (x, y, q) = (i / 2 % 5, i / 10 * 5, i % 2);
            let h = l.ks[r + 1] + i;
            let (p1, p2) = (2 * (y + (x + 1) % 5) + q, 2 * (y + (x + 2) % 5) + q);
            c.prod(h, &b[p1], &b[p2]);
            let t = c.x(&b[i], &b[p2]);
            c.lin(h, &t);
            if i < 2 {
                let t = c.w(l.prc + 2 * r + i);
                c.lin(h, &t)
            }
            a[i] = c.own(h)
        }
    }
}
pub fn misc<C: Cx>(c: &mut C, l: &Lay) {
    let se = c.w(l.sel);
    let (u, v) = (c.rot(&se, 0, 0x1555), c.rot(&se, 31, 0x1555));
    c.prod(l.sel, &u, &v);
    c.fin(l.sel);
    let b = c.bc(&se, 16);
    let d = ws(c, l.d, 4);
    c.prod(l.d, &b, &d[0]);
    c.gv(l.d, &b, l.pv);
    let t = c.x(&d[1], &d[2]);
    c.prod(l.d + 2, &b, &t);
    c.fin(l.d + 2);
    let p = c.w(l.pin + 2);
    let t = c.x(&d[3], &p);
    c.prod(l.d + 3, &b, &t);
    c.lin(l.d + 3, &t);
    c.fin(l.d + 3);
    let i = c.w(l.pin);
    for j in l.x..l.x + l.xw {
        let t = c.w(j);
        c.prod(j, &i, &t);
        c.fin(j)
    }
}
pub fn circ<C: Cx>(c: &mut C, l: &Lay) {
    for s in 0..l.a {
        app(c, l, s)
    }
    for s in 0..l.b {
        prg(c, l, s)
    }
    kec(c, l);
    misc(c, l)
}
/// scalar lane: gen fills defined wires, otherwise counts violated gates
pub struct Sc<'a> {
    pub w: &'a mut [u32],
    pub acc: u32,
    pub gen: bool,
    pub bad: usize,
}
impl Cx for Sc<'_> {
    type T = u32;
    #[inline]
    fn w(&mut self, i: usize) -> u32 {
        self.w[i]
    }
    #[inline]
    fn k(&mut self, c: u32) -> u32 {
        c
    }
    #[inline]
    fn x(&mut self, a: &u32, b: &u32) -> u32 {
        a ^ b
    }
    #[inline]
    fn rot(&mut self, a: &u32, n: u32, m: u32) -> u32 {
        a.rotate_left(n) & m
    }
    #[inline]
    fn bc(&mut self, a: &u32, b: u32) -> u32 {
        (a >> b & 1).wrapping_neg()
    }
    #[inline]
    fn prod(&mut self, _: usize, a: &u32, b: &u32) {
        self.acc ^= a & b
    }
    #[inline]
    fn lin(&mut self, _: usize, a: &u32) {
        self.acc ^= a
    }
    #[inline]
    fn fin(&mut self, _: usize) {
        if self.acc != 0 {
            self.bad += 1
        }
        self.acc = 0
    }
    fn gv(&mut self, h: usize, b: &u32, i: usize) {
        if self.gen && *b != 0 {
            self.w[i] = self.acc
        }
        self.acc ^= b & self.w[i];
        self.fin(h)
    }
    fn own(&mut self, h: usize) -> u32 {
        if self.gen {
            self.w[h] = self.acc
        }
        self.acc ^= self.w[h];
        self.fin(h);
        self.w[h]
    }
    #[inline]
    fn carry(&mut self, h: usize, x: &u32, y: &u32) -> u32 {
        if self.gen {
            let c = x.wrapping_add(*y) ^ x ^ y;
            self.w[h] = (x & y) | (c & (x ^ y))
        }
        self.w[h]
    }
}
/// bit-sliced K values at 16 points (plane b = bit b; 32-bit lane = point; bit = wire)
pub struct Ex<'a> {
    pub w: &'a [[V; 16]],
    pub mp: &'a [u32],
    pub acc: [V; 16],
    pub c: &'a Mat,
    pub row: usize,
}
macro_rules! u16x {
    ($m:ident) => {
        $m!(15);
        $m!(14);
        $m!(13);
        $m!(12);
        $m!(11);
        $m!(10);
        $m!(9);
        $m!(8);
        $m!(7);
        $m!(6);
        $m!(5);
        $m!(4);
        $m!(3);
        $m!(2);
        $m!(1);
        $m!(0);
    };
}
impl Cx for Ex<'_> {
    type T = [V; 16];
    #[inline(always)]
    fn w(&mut self, i: usize) -> [V; 16] {
        self.w[self.mp[i] as usize]
    }
    #[inline(always)]
    fn k(&mut self, c: u32) -> [V; 16] {
        let mut r = [vz(); 16];
        r[0] = unsafe { _mm512_set1_epi32(c as i32) };
        r
    }
    #[inline(always)]
    fn x(&mut self, a: &[V; 16], b: &[V; 16]) -> [V; 16] {
        std::array::from_fn(|i| x2(a[i], b[i]))
    }
    #[inline(always)]
    fn rot(&mut self, a: &[V; 16], n: u32, m: u32) -> [V; 16] {
        unsafe {
            let (n, k) = (_mm512_set1_epi32(n as i32), _mm512_set1_epi32(m as i32));
            std::array::from_fn(|i| {
                let t = _mm512_rolv_epi32(a[i], n);
                if m == !0 { t } else { _mm512_and_si512(t, k) }
            })
        }
    }
    fn bc(&mut self, a: &[V; 16], b: u32) -> [V; 16] {
        unsafe {
            let n = _mm512_set1_epi32(31 - b as i32);
            std::array::from_fn(|i| _mm512_srai_epi32::<31>(_mm512_sllv_epi32(a[i], n)))
        }
    }
    #[inline(never)]
    fn prod(&mut self, _: usize, a: &[V; 16], b: &[V; 16]) {
        unsafe {
            let mut r = [vz(); 16];
            macro_rules! st {
                ($i:expr) => {
                    let t = r[$i];
                    r[($i + 2) % 16] = x2(r[($i + 2) % 16], t);
                    r[($i + 3) % 16] = x2(r[($i + 3) % 16], t);
                    r[($i + 5) % 16] = x2(r[($i + 5) % 16], t);
                    let ai = a[$i];
                    macro_rules! q {
                        ($j:expr) => {
                            r[($i + $j) % 16] = _mm512_ternarylogic_epi64(r[($i + $j) % 16], ai, b[$j], 0x78);
                        };
                    }
                    u16x!(q);
                };
            }
            u16x!(st);
            for i in 0..16 {
                self.acc[i] = x2(self.acc[i], r[i])
            }
        }
    }
    #[inline(always)]
    fn lin(&mut self, _: usize, a: &[V; 16]) {
        for i in 0..16 {
            self.acc[i] = x2(self.acc[i], a[i])
        }
    }
    #[inline(never)]
    fn fin(&mut self, h: usize) {
        unsafe {
            let m = _mm512_set1_epi32(0xffff);
            let (mut l, mut u) = (vz(), vz());
            for j in (0..16).rev() {
                let r = self.acc[j];
                self.acc[j] = vz();
                l = _mm512_ternarylogic_epi64(_mm512_add_epi32(l, l), r, m, 0x78);
                u = x2(_mm512_add_epi32(u, u), _mm512_srli_epi32::<16>(r))
            }
            for (q, mut v) in [(0, l), (1, u)] {
                for _ in 0..2 {
                    let t = _mm512_srli_epi32::<16>(v);
                    v = x3(
                        x3(_mm512_and_si512(v, m), t, _mm512_slli_epi32::<2>(t)),
                        _mm512_slli_epi32::<3>(t),
                        _mm512_slli_epi32::<5>(t),
                    )
                }
                let p = self.c.at(2 * h + q, self.row);
                _mm_storeu_si128(p as *mut _, _mm512_cvtepi32_epi8(v));
                _mm_storeu_si128(p.add(64) as *mut _, _mm512_cvtepi32_epi8(_mm512_srli_epi32::<8>(v)))
            }
        }
    }
}
/// values in F. ab=None: phi[p]=sum beta_u(ab+c). ab=Some: collect the factors, phi = linear part, disclosed terms
/// skipped
pub struct Fx<'a> {
    pub w: &'a [F],
    pub acc: [F; 32],
    pub phi: Vec<F>,
    pub ab: Option<(Vec<F>, Vec<F>, Vec<usize>)>,
}
impl Cx for Fx<'_> {
    type T = [F; 32];
    #[inline]
    fn w(&mut self, i: usize) -> [F; 32] {
        self.w[32 * i..32 * i + 32].try_into().unwrap()
    }
    fn k(&mut self, c: u32) -> [F; 32] {
        std::array::from_fn(|i| (c >> i & 1) as F)
    }
    #[inline]
    fn x(&mut self, a: &[F; 32], b: &[F; 32]) -> [F; 32] {
        std::array::from_fn(|i| a[i] ^ b[i])
    }
    #[inline]
    fn rot(&mut self, a: &[F; 32], n: u32, m: u32) -> [F; 32] {
        let mut r = *a;
        r.rotate_right(n as usize);
        let mut z = !m;
        while z != 0 {
            r[z.trailing_zeros() as usize] = 0;
            z &= z - 1
        }
        r
    }
    fn bc(&mut self, a: &[F; 32], b: u32) -> [F; 32] {
        [a[b as usize]; 32]
    }
    fn prod(&mut self, h: usize, a: &[F; 32], b: &[F; 32]) {
        if let Some(v) = &mut self.ab {
            v.0.extend(a);
            v.1.extend(b);
            v.2.push(h)
        } else {
            for i in 0..32 {
                self.acc[i] ^= mul(a[i], b[i])
            }
        }
    }
    #[inline]
    fn lin(&mut self, _: usize, a: &[F; 32]) {
        for i in 0..32 {
            self.acc[i] ^= a[i]
        }
    }
    fn fin(&mut self, h: usize) {
        let be = &kt().be;
        for q in 0..2 {
            let mut s = Acc::new();
            for u in 0..16 {
                s.add(be[u], self.acc[16 * q + u])
            }
            self.phi[2 * h + q] = s.red()
        }
        self.acc = [0; 32]
    }
    fn gv(&mut self, h: usize, b: &[F; 32], i: usize) {
        if self.ab.is_none() {
            let v = self.w(i);
            self.prod(h, b, &v)
        }
        self.fin(h)
    }
}
/// tape for the transposed linear layer
#[derive(Default)]
pub struct Tape {
    pub op: Vec<(u8, u32, u32, u32)>,
    pub pr: Vec<(usize, u32, u32)>,
    pub li: Vec<(usize, u32)>,
}
impl Tape {
    fn p(&mut self, o: (u8, u32, u32, u32)) -> u32 {
        self.op.push(o);
        self.op.len() as u32 - 1
    }
    /// seeds adj (32 per node) -> weights on wires, constant
    pub fn back(&self, adj: &mut [[F; 32]], nt: usize) -> (Vec<F>, F) {
        let mut w = vec![0; 32 * nt];
        let mut k = 0;
        for n in (0..self.op.len()).rev() {
            let (o, a, b, m) = self.op[n];
            let g = adj[n];
            let a = a as usize;
            match o {
                0 => {
                    for i in 0..32 {
                        w[32 * a + i] ^= g[i]
                    }
                }
                1 => {
                    for i in 0..32 {
                        if b >> i & 1 == 1 {
                            k ^= g[i]
                        }
                    }
                }
                2 => {
                    for i in 0..32 {
                        adj[a][i] ^= g[i]
                    }
                    for i in 0..32 {
                        adj[b as usize][i] ^= g[i]
                    }
                }
                3 => {
                    for i in 0..32 {
                        if m >> i & 1 == 1 {
                            adj[a][(i + 32 - b as usize) & 31] ^= g[i]
                        }
                    }
                }
                _ => adj[a][b as usize] ^= g.iter().fold(0, |s, x| s ^ x),
            }
        }
        (w, k)
    }
}
impl Cx for Tape {
    type T = u32;
    fn w(&mut self, i: usize) -> u32 {
        self.p((0, i as u32, 0, 0))
    }
    fn k(&mut self, c: u32) -> u32 {
        self.p((1, 0, c, 0))
    }
    fn x(&mut self, a: &u32, b: &u32) -> u32 {
        self.p((2, *a, *b, 0))
    }
    fn rot(&mut self, a: &u32, n: u32, m: u32) -> u32 {
        self.p((3, *a, n, m))
    }
    fn bc(&mut self, a: &u32, b: u32) -> u32 {
        self.p((4, *a, b, 0))
    }
    fn prod(&mut self, h: usize, a: &u32, b: &u32) {
        self.pr.push((h, *a, *b))
    }
    fn lin(&mut self, h: usize, a: &u32) {
        self.li.push((h, *a))
    }
    fn fin(&mut self, _: usize) {}
    fn gv(&mut self, _: usize, _: &u32, _: usize) {}
}
pub fn piece<C: Cx>(c: &mut C, l: &Lay, s: usize) {
    if s < l.a {
        app(c, l, s)
    } else if s < l.a + l.b {
        prg(c, l, s - l.a)
    } else {
        kec(c, l);
        misc(c, l)
    }
}
