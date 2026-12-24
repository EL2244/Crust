// Fold lookup over GF(2^128) on a toy commitment (the "oracle": Reed-Solomon encoded rows under a Merkle root). The
// spend's main proof, which would check the non-linear predicates, is ideal.
// No argument: tests of the side conditions. Argument `bench`: the time to hash the table.
use std::arch::x86_64::*;
use std::time::Instant;
type F = u128;
#[inline(always)]
fn red(l: F, m: F, h: F) -> F {
    let lo = l ^ (m << 64);
    let hi = h ^ (m >> 64);
    let t = hi ^ (hi >> 127) ^ (hi >> 126) ^ (hi >> 121);
    lo ^ t ^ (t << 1) ^ (t << 2) ^ (t << 7)
}
#[inline(always)]
fn mul(a: F, b: F) -> F {
    unsafe {
        let x: __m128i = std::mem::transmute(a);
        let y: __m128i = std::mem::transmute(b);
        let p = _mm_set_epi64x(0, 0x87);
        let l = _mm_clmulepi64_si128(x, y, 0);
        let h = _mm_clmulepi64_si128(x, y, 17);
        let m = _mm_xor_si128(_mm_clmulepi64_si128(x, y, 1), _mm_clmulepi64_si128(x, y, 16));
        let m = _mm_xor_si128(_mm_xor_si128(m, _mm_clmulepi64_si128(h, p, 1)), _mm_slli_si128(h, 8));
        std::mem::transmute(_mm_xor_si128(_mm_xor_si128(l, _mm_clmulepi64_si128(m, p, 1)), _mm_slli_si128(m, 8)))
    }
}
#[inline(always)]
fn dot(a: &[F], b: &[F]) -> F {
    unsafe {
        let (mut l, mut m, mut h) = (_mm_setzero_si128(), _mm_setzero_si128(), _mm_setzero_si128());
        for i in 0..a.len() {
            let x: __m128i = std::mem::transmute(a[i]);
            let y: __m128i = std::mem::transmute(b[i]);
            l = _mm_xor_si128(l, _mm_clmulepi64_si128(x, y, 0));
            h = _mm_xor_si128(h, _mm_clmulepi64_si128(x, y, 17));
            m = _mm_xor_si128(m, _mm_xor_si128(_mm_clmulepi64_si128(x, y, 1), _mm_clmulepi64_si128(x, y, 16)));
        }
        red(std::mem::transmute(l), std::mem::transmute(m), std::mem::transmute(h))
    }
}
fn pw(mut a: F, mut e: u128) -> F {
    let mut r = 1;
    while e > 0 {
        if e & 1 == 1 {
            r = mul(r, a)
        }
        a = mul(a, a);
        e >>= 1
    }
    r
}
struct K {
    exp: Vec<u16>,
    log: Vec<u16>,
    e0: Vec<F>,
    e1: Vec<F>,
}
impl K {
    fn new() -> K {
        let mut g = 2u128;
        let w = loop {
            let w = pw(g, u128::MAX / 65535);
            if [3u128, 5, 17, 257].iter().all(|p| pw(w, 65535 / p) != 1) {
                break w;
            }
            g += 1
        };
        let bs: Vec<F> = (0..17).map(|i| pw(w, i)).collect();
        let em = |x: usize| (0..16).filter(|i| x >> i & 1 == 1).fold(0, |a, i| a ^ bs[i]);
        let poly = (0..65536usize).find(|&x| em(x) == bs[16]).unwrap();
        let mut exp = vec![0u16; 131070];
        let mut log = vec![0u16; 65536];
        let mut x = 1usize;
        for i in 0..65535 {
            exp[i] = x as u16;
            exp[i + 65535] = x as u16;
            log[x] = i as u16;
            x <<= 1;
            if x >> 16 == 1 {
                x = (x & 65535) ^ poly
            }
        }
        K { exp, log, e0: (0..256).map(|x| em(x)).collect(), e1: (0..256).map(|x| em(x << 8)).collect() }
    }
    #[inline(always)]
    fn m(&self, a: u16, b: u16) -> u16 {
        if a == 0 || b == 0 { 0 } else { self.exp[self.log[a as usize] as usize + self.log[b as usize] as usize] }
    }
    fn inv(&self, a: u16) -> u16 {
        self.exp[65535 - self.log[a as usize] as usize]
    }
    #[inline(always)]
    fn e(&self, a: u16) -> F {
        self.e0[(a & 255) as usize] ^ self.e1[(a >> 8) as usize]
    }
    fn wts(&self, n: usize) -> Vec<u16> {
        (0..n as u16).map(|i| self.inv((0..n as u16).filter(|&j| j != i).fold(1, |a, j| self.m(a, i ^ j)))).collect()
    }
    fn lag(&self, w: &[u16], x: u16) -> Vec<u16> {
        let n = w.len();
        if (x as usize) < n {
            let mut v = vec![0; n];
            v[x as usize] = 1;
            return v;
        }
        let z = (0..n as u16).fold(1, |a, j| self.m(a, x ^ j));
        (0..n).map(|i| self.m(self.m(z, w[i]), self.inv(x ^ i as u16))).collect()
    }
    fn p(&self, x: u16, k: usize) -> u16 {
        (0..k).fold(1, |a, _| self.m(a, x))
    }
}
const LN: usize = 11;
const N: usize = 1 << LN;
const L: usize = 8;
const T: usize = 20;
const D: usize = L + T - 1;
const DQ: usize = D + L - 1;
const ETA: usize = 3;
const M: usize = 14;
const RE: usize = 5;
const RB: usize = 4;
const NE: usize = RE * L;
const NB: usize = RB * L;
const RF: usize = RE + 2 + ETA;
// Layout of the witness. Field elements: 0 masks the random combination that ties the rows to the main proof;
// from 1+17k, for input k: the two halves of the table entry, the sum of z_i p_i, and the 14 pads. Bits: the two
// indices.
const fn ie(k: usize) -> usize {
    1 + k * (M + 3)
}
type H = [u8; 32];
struct Rng(blake3::OutputReader);
impl Rng {
    fn new(tag: &str, d: &[u8]) -> Rng {
        let mut h = blake3::Hasher::new();
        h.update(&[tag.len() as u8]);
        h.update(tag.as_bytes());
        h.update(d);
        Rng(h.finalize_xof())
    }
    fn fs(&mut self, n: usize) -> Vec<F> {
        let mut b = vec![0u8; 16 * n];
        self.0.fill(&mut b);
        b.chunks(16).map(|c| F::from_le_bytes(c.try_into().unwrap())).collect()
    }
    fn f(&mut self) -> F {
        self.fs(1)[0]
    }
}
fn by(v: &[F]) -> Vec<u8> {
    v.iter().flat_map(|x| x.to_le_bytes()).collect()
}
fn ab(s: &H, tag: u8, d: &[u8]) -> H {
    let mut h = blake3::Hasher::new_keyed(s);
    h.update(d);
    h.update(&[tag]);
    *h.finalize().as_bytes()
}
fn lo(h: &H) -> F {
    F::from_le_bytes(h[..16].try_into().unwrap())
}
fn node(i: usize, a: &H, b: &H) -> H {
    let mut k = [0u8; 32];
    k[..8].copy_from_slice(&(i as u64).to_le_bytes());
    k[8] = 1;
    let mut d = [0u8; 64];
    d[..32].copy_from_slice(a);
    d[32..].copy_from_slice(b);
    *blake3::keyed_hash(&k, &d).as_bytes()
}
#[derive(Clone)]
struct Col {
    f: [F; RF],
    b: [u16; RB],
    salt: H,
}
fn leaf(i: usize, c: &Col) -> H {
    let mut k = [0u8; 32];
    k[..8].copy_from_slice(&(i as u64).to_le_bytes());
    let mut d = [0u8; RF * 16 + RB * 2 + 32];
    for j in 0..RF {
        d[16 * j..16 * j + 16].copy_from_slice(&c.f[j].to_le_bytes())
    }
    for j in 0..RB {
        d[RF * 16 + 2 * j..RF * 16 + 2 * j + 2].copy_from_slice(&c.b[j].to_le_bytes())
    }
    d[RF * 16 + RB * 2..].copy_from_slice(&c.salt);
    *blake3::keyed_hash(&k, &d).as_bytes()
}
struct Ctx {
    k: K,
    wl: Vec<u16>,
    wd: Vec<u16>,
    wq: Vec<u16>,
    lq: Vec<Vec<F>>,
}
#[derive(Clone)]
struct Off {
    xoff: H,
    root: H,
    r: Vec<Vec<F>>,
    y0: F,
}
struct St {
    pf: Vec<Vec<F>>,
    pb: Vec<Vec<u16>>,
    ext: Vec<Vec<F>>,
    mask: Vec<F>,
    tree: Vec<H>,
    seed: H,
    me: Vec<F>,
    z: [usize; 2],
    s: H,
    c0: Vec<F>,
    all: Vec<Col>,
}
#[derive(Clone)]
struct On {
    anchor: H,
    e: Vec<[F; 2]>,
    v: F,
    q: Vec<F>,
    cols: Vec<Col>,
    paths: Vec<Vec<H>>,
}
fn pt(i: usize) -> u16 {
    (32768 + i) as u16
}
fn col(c: &Ctx, pf: &[Vec<F>], pb: &[Vec<u16>], seed: &H, i: usize) -> Col {
    let lg = c.k.lag(&c.wd, pt(i));
    let lf: Vec<F> = lg.iter().map(|&x| c.k.e(x)).collect();
    let mut o = Col { f: [0; RF], b: [0; RB], salt: ab(seed, 9, &(i as u32).to_le_bytes()) };
    for j in 0..RF {
        o.f[j] = dot(&pf[j], &lf)
    }
    for j in 0..RB {
        o.b[j] = (0..=D).fold(0, |a, s| a ^ c.k.m(pb[j][s], lg[s]))
    }
    o
}
fn off_ch(o: &Off) -> (Vec<F>, H, Vec<F>) {
    let s = ab(&o.xoff, 1, &o.root);
    let g = Rng::new("g", &s).fs(ETA * (RE + 2 + RB));
    let s = ab(&s, 2, &by(&o.r.concat()));
    let mut c0 = Rng::new("c", &s).fs(NE + NB);
    c0[0] = 1;
    (g, s, c0)
}
fn offline(c: &Ctx, seed: H, roots: [[F; 2]; 2], z: [usize; 2]) -> (Off, St) {
    let mut g = Rng::new("p", &seed);
    let mut me = vec![0; NE];
    let mut mb = vec![0u16; NB];
    me[0] = g.f();
    for k in 0..2 {
        me[ie(k)] = roots[k][0];
        me[ie(k) + 1] = roots[k][1];
        for i in 0..M {
            let p = g.f();
            me[ie(k) + 3 + i] = p;
            let zi = z[k] >> i & 1;
            mb[k * M + i] = zi as u16;
            if zi == 1 {
                me[ie(k) + 2] ^= p
            }
        }
    }
    let mut pf: Vec<Vec<F>> = (0..RF).map(|_| g.fs(D + 1)).collect();
    for j in 0..RE {
        pf[j][..L].copy_from_slice(&me[j * L..j * L + L])
    }
    let sm = (0..L).fold(0, |a, s| a ^ pf[RE][s] ^ mul(c.k.e(c.k.p(s as u16, L - 1)), pf[RE + 1][s]));
    pf[RE][0] ^= sm;
    let pb: Vec<Vec<u16>> = (0..RB)
        .map(|j| {
            let mut r: Vec<u16> = mb[j * L..j * L + L].to_vec();
            r.extend(g.fs(3).iter().flat_map(|x| (0..8).map(move |i| (x >> (16 * i)) as u16)).take(T));
            r
        })
        .collect();
    let mut tree = vec![[0u8; 32]; 2 * N];
    let all: Vec<Col> = (0..N).map(|i| col(c, &pf, &pb, &seed, i)).collect();
    for i in 0..N {
        tree[N + i] = leaf(i, &all[i])
    }
    for i in (1..N).rev() {
        tree[i] = node(i, &tree[2 * i], &tree[2 * i + 1])
    }
    // xoff stands for a digest of the main proof's statement and commitment; that proof is ideal here, so it is derived
    // from the seed
    let mut o = Off { xoff: ab(&seed, 0, b"x_off and main root"), root: tree[1], r: vec![], y0: 0 };
    let (ga, _, _) = off_ch(&o);
    let rows: Vec<Vec<F>> =
        (0..RE + 2).map(|j| pf[j].clone()).chain(pb.iter().map(|r| r.iter().map(|&x| c.k.e(x)).collect())).collect();
    o.r = (0..ETA)
        .map(|k| {
            (0..=D)
                .map(|s| {
                    (0..RE + 2 + RB).fold(pf[RE + 2 + k][s], |a, j| a ^ mul(ga[k * (RE + 2 + RB) + j], rows[j][s]))
                })
                .collect()
        })
        .collect();
    let (_, s, c0) = off_ch(&o);
    o.y0 = dot(&c0[..NE], &me) ^ (0..NB).fold(0, |a, i| if mb[i] == 1 { a ^ c0[NE + i] } else { a });
    let mut ext = vec![];
    let mut mask = vec![];
    for x in 0..=DQ {
        let lf: Vec<F> = c.k.lag(&c.wd, x as u16).iter().map(|&y| c.k.e(y)).collect();
        let ev: Vec<F> = rows.iter().map(|r| dot(r, &lf)).collect();
        mask.push(ev[RE] ^ mul(c.k.e(c.k.p(x as u16, L - 1)), ev[RE + 1]));
        ext.push(ev[..RE].iter().chain(ev[RE + 2..].iter()).cloned().collect());
    }
    let s = ab(&s, 3, &o.y0.to_le_bytes());
    (o, St { pf, pb, ext, mask, tree, seed, me, z, s, c0, all })
}
// coefficients (slot-major: cf[s][row]) and target of the batched linear claim
fn coefs(c0: &[F], y0: F, ch: &[F], be: F, r: &[F], e: &[[F; 2]], v: F) -> (Vec<Vec<F>>, F) {
    let mut a: Vec<F> = c0.iter().map(|&x| mul(x, ch[0])).collect();
    let mut y = mul(ch[0], y0);
    for k in 0..2 {
        let x = ch[1 + k];
        a[ie(k)] ^= x;
        a[ie(k) + 1] ^= mul(x, be);
        a[ie(k) + 2] ^= x;
        let mut t = v;
        for i in 0..M {
            a[ie(k) + 3 + i] ^= mul(x, r[i]);
            a[NE + k * M + i] ^= mul(x, e[i][k]);
            t ^= mul(r[i], e[i][k])
        }
        y ^= mul(x, t)
    }
    ((0..L).map(|s| (0..RE + RB).map(|j| a[j * L + s]).collect()).collect(), y)
}
fn qs(s: &H) -> Vec<usize> {
    let mut g = Rng::new("q", s);
    let mut v = vec![];
    while v.len() < T {
        let x = g.f();
        for i in 0..8 {
            let j = (x >> (16 * i)) as usize % N;
            if v.len() < T && !v.contains(&j) {
                v.push(j)
            }
        }
    }
    v
}
fn online(c: &Ctx, o: &Off, st: &St, tab: &[[F; 2]], anchor: H, buf: &mut Vec<F>) -> On {
    let mut s = ab(&st.s, 4, &anchor);
    let be = lo(&s);
    const HH: usize = 6;
    let (mut e, mut r) = (vec![], vec![]);
    let mut loc: Vec<Vec<F>> = (0..2)
        .map(|k| {
            let b = st.z[k] >> HH << HH;
            tab[b..b + (1 << HH)].iter().map(|x| x[0] ^ mul(be, x[1])).collect()
        })
        .collect();
    for i in 0..HH {
        let f = |k: usize| {
            let p = (st.z[k] & ((1 << HH) - 1)) >> i & !1;
            loc[k][p] ^ loc[k][p + 1] ^ st.me[ie(k) + 3 + i]
        };
        let m = [f(0), f(1)];
        s = ab(&s, 5, &by(&m));
        let ri = lo(&s);
        for b in loc.iter_mut() {
            for j in 0..(1usize << (HH - 1 - i)) {
                b[j] = b[2 * j] ^ mul(ri, b[2 * j] ^ b[2 * j + 1])
            }
        }
        e.push(m);
        r.push(ri)
    }
    let w: Vec<F> = eqt(&r, 1).iter().flat_map(|&x| [x, mul(x, be)]).collect();
    let flat = tab.as_flattened();
    buf.clear();
    buf.extend(flat.chunks(2 << HH).map(|c| dot(c, &w)));
    for i in HH..M {
        let f = |k: usize| {
            let p = st.z[k] >> i & !1;
            buf[p] ^ buf[p + 1] ^ st.me[ie(k) + 3 + i]
        };
        let m = [f(0), f(1)];
        s = ab(&s, 5, &by(&m));
        let ri = lo(&s);
        for j in 0..(1usize << (M - 1 - i)) {
            buf[j] = buf[2 * j] ^ mul(ri, buf[2 * j] ^ buf[2 * j + 1])
        }
        e.push(m);
        r.push(ri)
    }
    let v = buf[0];
    s = ab(&s, 6, &v.to_le_bytes());
    let ch = Rng::new("x", &s).fs(3);
    let (cf, _) = coefs(&st.c0, o.y0, &ch, be, &r, &e, v);
    let q: Vec<F> = (0..=DQ)
        .map(|x| {
            st.mask[x]
                ^ if x < L {
                    dot(&cf[x], &st.ext[x])
                } else {
                    let t: Vec<F> = (0..L).map(|s| dot(&cf[s], &st.ext[x])).collect();
                    dot(&t, &c.lq[x])
                }
        })
        .collect();
    s = ab(&s, 7, &by(&q));
    let ix = qs(&s);
    On {
        anchor,
        e,
        v,
        q,
        cols: ix.iter().map(|&i| col(c, &st.pf, &st.pb, &st.seed, i)).collect(),
        paths: ix.iter().map(|&i| (0..LN).map(|l| st.tree[((N + i) >> l) ^ 1]).collect()).collect(),
    }
}
fn verify(c: &Ctx, o: &Off, p: &On) -> Option<(F, Vec<F>, F)> {
    verify_without(c, o, p, "")
}
// returns the public claim (beta, r, v); the check named off is left out
fn verify_without(c: &Ctx, o: &Off, p: &On, off: &str) -> Option<(F, Vec<F>, F)> {
    if p.cols.len() != T
        || p.paths.len() != T
        || p.paths.iter().any(|x| x.len() != LN)
        || p.e.len() != M
        || p.q.len() != DQ + 1
        || o.r.len() != ETA
        || o.r.iter().any(|x| x.len() != D + 1)
    {
        return None;
    }
    let (ga, s, c0) = off_ch(o);
    let mut s = ab(&ab(&s, 3, &o.y0.to_le_bytes()), 4, &p.anchor);
    let be = lo(&s);
    let mut r = vec![];
    for m in &p.e {
        s = ab(&s, 5, &by(m));
        r.push(lo(&s))
    }
    s = ab(&s, 6, &p.v.to_le_bytes());
    let ch = Rng::new("x", &s).fs(3);
    let (cf, y) = coefs(&c0, o.y0, &ch, be, &r, &p.e, p.v);
    if p.q[..L].iter().fold(0, |a, x| a ^ x) != y && off != "sum" {
        return None;
    }
    s = ab(&s, 7, &by(&p.q));
    for (n, &i) in qs(&s).iter().enumerate() {
        let cl = &p.cols[n];
        let mut h = leaf(i, cl);
        for l in 0..LN {
            let j = (N + i) >> l;
            h = if j & 1 == 0 { node(j / 2, &h, &p.paths[n][l]) } else { node(j / 2, &p.paths[n][l], &h) }
        }
        if h != o.root && off != "paths" {
            return None;
        }
        let em = |w: &[u16]| -> Vec<F> { c.k.lag(w, pt(i)).iter().map(|&x| c.k.e(x)).collect() };
        let (ld, lq, ll) = (em(&c.wd), em(&c.wq), em(&c.wl));
        let all: Vec<F> = cl.f[..RE + 2].iter().cloned().chain(cl.b.iter().map(|&x| c.k.e(x))).collect();
        for k in 0..ETA {
            if dot(&o.r[k], &ld) != cl.f[RE + 2 + k] ^ dot(&ga[k * (RE + 2 + RB)..(k + 1) * (RE + 2 + RB)], &all) {
                return None;
            }
        }
        let dat: Vec<F> = all[..RE].iter().chain(all[RE + 2..].iter()).cloned().collect();
        let t: Vec<F> = (0..L).map(|s| dot(&cf[s], &dat)).collect();
        if dot(&p.q, &lq) != cl.f[RE] ^ mul(c.k.e(c.k.p(pt(i), L - 1)), cl.f[RE + 1]) ^ dot(&t, &ll) && off != "columns"
        {
            return None;
        }
    }
    Some((be, r, p.v))
}
fn eqt(r: &[F], s: F) -> Vec<F> {
    let mut v = vec![s];
    for &x in r {
        let h: Vec<F> = v.iter().map(|&y| mul(x, y)).collect();
        for i in 0..v.len() {
            v[i] ^= h[i]
        }
        v.extend(h)
    }
    v
}
fn bench(tab: &[[F; 2]]) {
    let med = |mut v: Vec<f64>| {
        v.sort_by(|a, b| a.partial_cmp(b).unwrap());
        v[v.len() / 2] * 1e6
    };
    let lv: Vec<H> = tab.iter().map(|x| by(x).try_into().unwrap()).collect();
    println!(
        "table root, 16383 compressions, median: {:.0} us",
        med((0..51)
            .map(|_| {
                let t = Instant::now();
                let mut v = lv.clone();
                let mut n = v.len();
                while n > 1 {
                    n /= 2;
                    for i in 0..n {
                        v[i] = node(n + i, &v[2 * i], &v[2 * i + 1])
                    }
                }
                std::hint::black_box(v[0]);
                t.elapsed().as_secs_f64()
            })
            .collect())
    );
}
fn main() {
    let k = K::new();
    let (wl, wd, wq) = (k.wts(L), k.wts(D + 1), k.wts(DQ + 1));
    let lq = (0..=DQ).map(|x| k.lag(&wl, x as u16).iter().map(|&y| k.e(y)).collect()).collect();
    let c = Ctx { k, wl, wd, wq, lq };
    let mut g = Rng::new("table", b"");
    let tab: Vec<[F; 2]> = (0..1 << M).map(|_| [g.f(), g.f()]).collect();
    let mut buf = vec![];
    if std::env::args().nth(1).as_deref() == Some("bench") {
        return bench(&tab);
    }
    // pad reuse: a first run of our lookup aborts, exposing only its challenges beta and r_1; a second run, under
    // another anchor, uses the same commitment and pads
    for it in 0..3u32 {
        let z = [g.f() as usize % (1 << M), g.f() as usize % (1 << M)];
        let seed = ab(&[2; 32], 0, &it.to_le_bytes());
        let (o, st) = offline(&c, seed, [tab[z[0]], tab[z[1]]], z);
        let mut t2 = tab.clone();
        let fr = (0..).map(|i| i * 7 + 3).find(|i| *i != z[0] && *i != z[1]).unwrap();
        t2[fr] = [g.f(), g.f()];
        for nonce in [false, true] {
            // nonce modelled by folding a secret 256-bit value into what is absorbed before beta; it is never shown for
            // the aborted session
            let a1pub = [1u8; 32];
            let a1 = if nonce { ab(&a1pub, 77, &ab(&seed, 78, b"secret nonce")) } else { a1pub };
            let p1 = online(&c, &o, &st, &tab, a1, &mut buf);
            let (b1, r1, _) = verify(&c, &o, &p1).unwrap();
            let r11 = r1[0];
            drop(p1);
            let p2 = online(&c, &o, &st, &t2, [2u8; 32], &mut buf);
            let (b2, _, _) = verify(&c, &o, &p2).unwrap();
            // server
            let (_, s, _) = off_ch(&o);
            let s = ab(&ab(&s, 3, &o.y0.to_le_bytes()), 4, &a1pub);
            let linked = lo(&s) == b1;
            let dl: Vec<F> = (0..1 << (M - 1))
                .map(|y| {
                    let f =
                        |t: &Vec<[F; 2]>, b: F| t[2 * y][0] ^ t[2 * y + 1][0] ^ mul(b, t[2 * y][1] ^ t[2 * y + 1][1]);
                    f(&tab, b1) ^ f(&t2, b2)
                })
                .collect();
            let mut found = vec![];
            let mut d = [0u8; 33];
            d[32] = 5;
            for x in 0..dl.len() {
                d[..16].copy_from_slice(&(p2.e[0][0] ^ dl[x]).to_le_bytes());
                for y in 0..dl.len() {
                    d[16..32].copy_from_slice(&(p2.e[0][1] ^ dl[y]).to_le_bytes());
                    if lo(blake3::keyed_hash(&s, &d).as_bytes()) == r11 {
                        found.push((x, y))
                    }
                }
            }
            println!(
                "pad reuse: nonce={} linked={} hashes {} found z>>1 {:?} true {:?}",
                nonce,
                linked,
                dl.len() * dl.len(),
                found,
                (z[0] >> 1, z[1] >> 1)
            );
        }
    }
    // oracle reuse: two runs on one commitment open enough columns to interpolate every row
    {
        let z = [1234usize, 9876];
        let (o, st) = offline(&c, [9; 32], [tab[z[0]], tab[z[1]]], z);
        let mut cols: Vec<(usize, Col)> = vec![];
        for a in [3u8, 4] {
            let p = online(&c, &o, &st, &tab, [a; 32], &mut buf);
            for cl in p.cols {
                let i = (0..N).find(|&i| st.all[i].salt == cl.salt).unwrap();
                if !cols.iter().any(|x| x.0 == i) {
                    cols.push((i, cl))
                }
            }
        }
        let n = cols.len();
        let u = &cols[..D + 1];
        let mut ok = true;
        for s in 0..L {
            let lg: Vec<u16> = u
                .iter()
                .map(|a| {
                    u.iter()
                        .filter(|b| b.0 != a.0)
                        .fold(1, |m, b| c.k.m(m, c.k.m(s as u16 ^ pt(b.0), c.k.inv(pt(a.0) ^ pt(b.0)))))
                })
                .collect();
            for j in 0..RF {
                ok &= u.iter().zip(&lg).fold(0, |m, (a, &l)| m ^ mul(a.1.f[j], c.k.e(l))) == st.pf[j][s]
            }
            for j in 0..RB {
                ok &= u.iter().zip(&lg).fold(0, |m, (a, &l)| m ^ c.k.m(a.1.b[j], l)) == st.pb[j][s]
            }
        }
        println!("oracle reuse: distinct columns {}, all rows and masks recovered {}", n, ok);
    }
    // table check: wrong table served to a client that does not check the digest
    {
        let z = [100usize, 200];
        let (o, st) = offline(&c, [7; 32], [tab[100], tab[200]], z);
        for b in [100usize, 101, 5000] {
            let mut t = tab.clone();
            t[b][0] ^= 1;
            let p = online(&c, &o, &st, &t, [1; 32], &mut buf);
            println!("table check: entry {} corrupted: hidden claim verifies {}", b, verify(&c, &o, &p).is_some())
        }
    }
    // a committed entry that is not the table's: the honest q, a q moved to meet the sum, and the same with columns
    // moved to meet q
    {
        let (o, st) = offline(&c, [5; 32], [[tab[100][0] ^ 1, tab[100][1]], tab[200]], [100, 200]);
        let p = online(&c, &o, &st, &tab, [1; 32], &mut buf);
        let (be, r, _) = verify_without(&c, &o, &p, "sum").unwrap();
        let s = ab(&p.e.iter().fold(ab(&st.s, 4, &p.anchor), |s, m| ab(&s, 5, &by(m))), 6, &p.v.to_le_bytes());
        let y = coefs(&st.c0, o.y0, &Rng::new("x", &s).fs(3), be, &r, &p.e, p.v).1;
        let mut p2 = p.clone();
        let d = y ^ p.q[..L].iter().fold(0, |a, x| a ^ x);
        p2.q[0] ^= d;
        let ix = qs(&ab(&s, 7, &by(&p2.q)));
        p2.cols = ix.iter().map(|&i| st.all[i].clone()).collect();
        p2.paths = ix.iter().map(|&i| (0..LN).map(|l| st.tree[((N + i) >> l) ^ 1]).collect()).collect();
        let (mut p3, ga) = (p2.clone(), off_ch(&o).0);
        for (cl, &i) in p3.cols.iter_mut().zip(&ix) {
            let u = mul(d, c.k.e(c.k.lag(&c.wq, pt(i))[0]));
            cl.f[RE] ^= u;
            for k in 0..ETA {
                cl.f[RE + 2 + k] ^= mul(ga[k * (RE + 2 + RB) + RE], u)
            }
        }
        for (p, off) in [(&p, "sum"), (&p2, "columns"), (&p3, "paths")] {
            let a = [verify(&c, &o, p).is_some(), verify_without(&c, &o, p, off).is_some()];
            assert!(a == [false, true]);
            println!("false entry: accepted {}, without the check of the {} {}", a[0], off, a[1])
        }
    }
    // equal inputs: the lookup accepts the same note as both inputs
    {
        let (o, st) = offline(&c, [6; 32], [tab[7], tab[7]], [7, 7]);
        let p = online(&c, &o, &st, &tab, [1; 32], &mut buf);
        println!("equal inputs: z1=z2 accepted {}", verify(&c, &o, &p).is_some());
    }
}
