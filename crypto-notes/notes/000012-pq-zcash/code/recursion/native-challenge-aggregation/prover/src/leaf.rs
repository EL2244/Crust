//! Ten-message leaf argument with native challenges: shared definitions, Derive and the oracle-free Check.
use crate::block::*;
use crate::circuit::*;
use crate::field::*;
use crate::oracle::*;
use crate::hash::*;
use crate::pcs::*;
use crate::verify::*;
use std::sync::OnceLock;
pub const R: usize = 10;
pub const N2: usize = 4;
pub const PADCOL: usize = 64;
pub const PAD0: usize = 73;
#[derive(Clone)]
pub struct Par {
    pub g: [u32; R],
}
#[derive(Clone)]
pub struct Stub {
    pub salt: [u64; 2],
    pub d: [Dg; R],
    pub n: [u64; R],
}
impl Par {
    pub fn stub_bytes(&self, db: usize) -> usize {
        16 + db * R + self.g.iter().map(|&b| if b == 0 { 0 } else { (b as usize + 6 + 7) / 8 }).sum::<usize>()
    }
}
pub fn binv(d: &[F], s: F) -> Vec<F> {
    let n = d.len();
    let mut p = vec![s; n + 1];
    for i in 0..n {
        p[i + 1] = p[i] * d[i];
    }
    let mut o = p.clone();
    o.pop();
    let mut suf = F::ONE;
    for i in (0..n).rev() {
        o[i] = p[i] * suf;
        suf = suf * d[i];
    }
    o
}
/// Lagrange weights of the coset off + H_k (the derivative of its vanishing polynomial is 1)
pub fn lag(x: F, k: usize, off: u64) -> Vec<F> {
    binv(&(0..1u64 << k).map(|i| x + F::k(omega_fast(off + i))).collect::<Vec<_>>(), F::ONE)
}
/// weights on H_{k+1} and on H_k
pub fn lag2(x: F, k: usize) -> (Vec<F>, Vec<F>) {
    let b = lag(x, k + 1, 0);
    let mut s = x;
    for _ in 0..k {
        s = s.sq() + s;
    }
    let u = (s + F::ONE).inv();
    let a = b[..1 << k].iter().map(|e| *e * u).collect();
    (b, a)
}
pub fn lagn(x: F, n: usize) -> Vec<F> {
    let o = binv(&(0..n as u64).map(|i| x + F::k(omega(i))).collect::<Vec<_>>(), F::ONE);
    (0..n).map(|i| o[i].mulk(kinv((0..n).filter(|&j| j != i).fold(1, |s, j| kmul(s, omega((i ^ j) as u64)))))).collect()
}
pub struct St {
    pub bs: [u64; 64],
    pub inv63: LinMap,
    pub fb: Vec<[F; 64]>,
}
pub fn lm3(m: &LinMap, x: &F) -> F {
    m.word(0, x.0[0]) + m.word(1, x.0[1]) + m.word(2, x.0[2])
}
pub fn st() -> &'static St {
    static S: OnceLock<St> = OnceLock::new();
    S.get_or_init(|| {
        let tr = |mut x: u64| {
            let mut s = 0;
            for _ in 0..64 {
                s ^= x;
                x = kmul(x, x);
            }
            s
        };
        let mut m: Vec<(u64, u64)> =
            (0..64).map(|i| ((0..64).fold(0, |s, j| s | tr(kmul(1 << i, 1 << j)) << j), 1u64 << i)).collect();
        for c in 0..64 {
            let p = (c..64).find(|&i| m[i].0 >> c & 1 == 1).unwrap();
            m.swap(c, p);
            let q = m[c];
            for i in 0..64 {
                if i != c && m[i].0 >> c & 1 == 1 {
                    m[i].0 ^= q.0;
                    m[i].1 ^= q.1;
                }
            }
        }
        let e: Vec<F> = (0..192)
            .map(|i| {
                let mut e = F::ZERO;
                e.0[i / 64] = 1 << (i % 64);
                e.frob(129)
            })
            .collect();
        let fb = e
            .iter()
            .map(|x| {
                let mut o = [*x; 64];
                for t in (0..63).rev() {
                    o[t] = o[t + 1].sq();
                }
                o
            })
            .collect();
        St { bs: std::array::from_fn(|u| m[u].1), inv63: LinMap::new(&e), fb }
    })
}
/// x^(2^-t), t < 64
pub fn tw(x: F) -> [F; 64] {
    let mut o = [lm3(&st().inv63, &x); 64];
    for t in (0..63).rev() {
        o[t] = o[t + 1].sq();
    }
    o
}
/// sum_i v_i^(2^-t) w_i
pub fn twdot(v: &[F], w: &[F]) -> [F; 64] {
    let mut c: Vec<F> = v.iter().map(|x| lm3(&st().inv63, x)).collect();
    let mut o = [F::ZERO; 64];
    for t in (0..64).rev() {
        let mut s = Wide::zero();
        for (x, y) in c.iter_mut().zip(w) {
            s.acc(x.wide(y));
            *x = x.sq();
        }
        o[t] = s.red();
    }
    o
}
pub fn psi(k: &[F]) -> LinMap {
    LinMap::new(&st().fb.iter().map(|e| dot(e, k)).collect::<Vec<_>>())
}
pub fn pows(x: F, s: F, n: usize) -> Vec<F> {
    let mut o = vec![s];
    for i in 1..n {
        o.push(o[i - 1] * x);
    }
    o
}
pub fn outer(hi: &[F], lo: &[F]) -> Vec<F> {
    hi.iter().flat_map(|h| lo.iter().map(move |l| *h * *l)).collect()
}
pub fn f0(sh: &Shape) -> Fmt {
    Fmt { level: 0, w: sh.rows + 3, salt: true }
}
pub fn lens(sh: &Shape) -> [usize; 4] {
    [64, 128, 5 << (N2 + 1), 2 << (sh.nb - N2)]
}
/// Everything that depends on the challenges only, filled round by round.
#[derive(Default, Clone)]
pub struct Co {
    pub r: Vec<F>,
    pub mu: Vec<F>,
    pub lz: Vec<F>,
    pub l1: Vec<F>,
    pub lq: Vec<F>,
    pub lb: Vec<F>,
    pub l3: Vec<F>,
    pub bw: Vec<F>,
    pub th: Vec<F>,
    pub mk: Vec<F>,
    pub sg: Vec<F>,
    pub ga: Vec<F>,
    pub kap: F,
    pub rr: F,
    pub lr2: Vec<F>,
    pub lr: Vec<F>,
    pub q0: Vec<u64>,
    pub g0: Vec<F>,
    pub lf2: Vec<F>,
    pub lf: Vec<F>,
    pub q1: Vec<u64>,
    pub g1: Vec<F>,
}
impl Co {
    pub fn step(&mut self, sh: &Shape, i: usize, g: &mut G) {
        let (nb, ln) = (sh.nb, sh.lanes);
        match i {
            0 => {
                let mut p = g.f();
                for _ in 0..nb + 2 {
                    self.r.push(p);
                    p = p.sq();
                }
                self.mu = pows(p, F::ONE, ln + 1);
            }
            1 => {
                let (b, a) = lag2(g.f(), 6);
                self.bw = b[64..].to_vec();
                self.lz = a;
            } // s6(z) * Lagrange on H' = upper half of the weights on H_7
            2 => {
                let (b, a) = lag2(g.f(), 6);
                self.bw.extend(b);
                self.l1 = a;
            }
            3 => {
                let x = g.f();
                let (b, a) = lag2(g.f(), N2);
                self.bw.extend(outer(&lagn(x, 5), &b));
                self.lq = lagn(x, 3);
                self.lb = a;
            }
            4 => {
                let (b, a) = lag2(g.f(), nb - N2);
                self.bw.extend(b);
                self.l3 = a;
                let be = pows(g.f(), F::ONE, 4);
                let t = g.f();
                self.th = pows(t, t, 8 + ln);
                let l = lens(sh);
                let (o2, o3) = (192, 192 + l[2]);
                let w = &mut self.bw;
                for i in 0..64 {
                    w[i] = w[i] * be[3];
                }
                for i in 64..192 {
                    w[i] = w[i] * be[2];
                }
                for i in o2..o3 {
                    w[i] = w[i] * be[1];
                }
                for i in 0..64 {
                    w[64 + i] += be[3].mulk(1 << i);
                }
                let e = eq_table(&self.r[..2 + N2], be[2]);
                for q in 0..3 {
                    for b in 0..1 << N2 {
                        w[o2 + (q << (N2 + 1)) + b] += e[q + 4 * b];
                    }
                }
                for (i, e) in eq_table(&self.r[2 + N2..], be[1]).iter().enumerate() {
                    w[o3 + i] += *e;
                }
                self.mk = [tw(self.l3[0]), tw(self.l3[1]), tw(g.f())].concat();
                for _ in 0..ln {
                    self.mk.extend([self.l3[0], self.l3[1]]);
                }
                self.l3[0] = F::ZERO;
                self.l3[1] = F::ZERO;
            }
            5 => {
                self.sg = pows(g.f(), F::ONE, 64);
                let p = pows(g.f(), F::ONE, 3 + 2 * ln);
                self.ga = outer(&[p[1], p[2], p[0]], &self.sg);
                self.ga.extend(&p[3..]);
                self.kap = g.f();
            }
            6 => {
                self.rr = g.f();
                (self.lr2, self.lr) = lag2(self.rr, 6);
            }
            7 => {
                let x = g.f();
                self.g0 = pows(x, x, sh.lv[0].t);
                self.q0 = g.pos(sh.lv[0].t, sh.lv[0].d);
            }
            8 => {
                (self.lf2, self.lf) = lag2(g.f(), sh.lv[1].k);
            }
            _ => {
                let x = g.f();
                self.g1 = pows(x, x, sh.lv[1].t);
                self.q1 = g.pos(sh.lv[1].t, sh.lv[1].d);
            }
        }
    }
    pub fn padw(&self) -> Vec<F> {
        self.bw.iter().copied().chain(self.mk.iter().zip(&self.ga).map(|(a, b)| *a * *b)).collect()
    }
    pub fn gcoef(&self, ln: usize) -> Vec<F> {
        (0..ln).flat_map(|l| [self.ga[192 + 2 * l], self.ga[193 + 2 * l], self.mu[l + 1], self.th[8 + l]]).collect()
    }
    pub fn eb(&self) -> Vec<F> {
        outer(&self.l3, &self.lb)
    }
    pub fn ew(&self) -> Vec<F> {
        outer(&self.lq, &self.l1)
    }
}
pub fn start(vk: &Dg, pa: &Par, xd: &[u64], salt: &[u64; 2]) -> G {
    G::new(&[&vk[..], &pa.g.map(|b| b as u64), xd, salt].concat())
}
pub fn xdig(x: &[u64; 8]) -> Dg {
    shake(&[&[3], &x[..]].concat())[..4].try_into().unwrap()
}
/// A record: what the parent needs. Active: recomputed from (x, stub). Inactive: (digest of x, stub, y) as given.
#[derive(Clone)]
pub struct Rec {
    pub co: Co,
    pub d: [Dg; R],
    pub y: F,
    pub id: [u64; 8],
}
/// Verifier-side shape and glue-capacity check; an oversized circuit would silently lose rows.
pub fn fits(ci: &Circuit) -> bool {
    let sh = &ci.sh;
    let zb = sh.zb();
    sh.k0() == 6
        && sh.zk
        && zb == 2 << N2
        && sh.lv[0].t <= 64
        && sh.rows >= 48
        && sh.rows + 3 <= 64
        && sh.m(1) >= 8
        && sh.lanes <= 40
        && ci.m.iter().all(|m| m.ptr.len() <= 3 * sh.lanes * ((1usize << sh.nb) - zb))
}
pub fn derive_raw(ci: &Circuit, pa: &Par, xd: &Dg, s: &Stub, y: F) -> Option<Rec> {
    if !fits(ci) {
        return None;
    }
    let mut g = start(&ci.vk, pa, xd, &s.salt);
    let mut co = Co::default();
    for i in 0..R {
        if (pa.g[i] == 0 && s.n[i] != 0) || !g.query(&s.d[i], s.n[i], pa.g[i]) {
            return None;
        }
        co.step(&ci.sh, i, &mut g);
    }
    Some(Rec { co, d: s.d, y, id: g.c })
}
pub fn derive(ci: &Circuit, pa: &Par, x: &[u64; 8], s: &Stub) -> Option<Rec> {
    if x[0] != 1 {
        return None;
    }
    let mut r = derive_raw(ci, pa, &xdig(x), s, F::ZERO)?;
    r.y = (0..8).fold(F::ZERO, |a, i| a + r.co.th[i].mulk(x[i]));
    Some(r)
}
fn sel(x: u64, d: usize) -> Vec<u64> {
    let mut o: Vec<u64> = (0..d).map(|i| x >> i & 1).collect();
    for s in 0..d / 3 {
        let p = o[3 * s + 2] & o[3 * s + 1];
        let q = o[3 * s] & (o[3 * s + 2] ^ p);
        o.extend([p, q]);
    }
    o
}
fn openall(c: &mut Cx, rd: &mut Rd, f: Fmt, lv: &Level, q: &[u64], ex: &mut Vec<Kv>, pb: &mut Vec<Kv>) -> Vec<Kv> {
    let mut roots = vec![];
    for j in 0..lv.t {
        let b: Vec<Kv> = sel(*q.get(j).unwrap_or(&0), lv.d).iter().map(|&v| c.word(v)).collect();
        let (data, rt) = open(c, rd, f, lv.d, j, &b);
        ex.extend(data);
        pb.extend(b);
        roots.extend(rt);
    }
    let mut cur: Vec<Kv> = roots[..4].to_vec();
    for (i, ch) in roots[4..].chunks(8).enumerate() {
        cur.extend_from_slice(ch);
        cur = c.hw(tweak(T_ROOT, f.level, 0, i as u64), &cur).to_vec();
    }
    cur
}
fn w3(c: &mut Cx, v: F) -> Vec<Kv> {
    v.0.iter().map(|&x| c.word(x)).collect()
}
/// Oracle-free part: hashing, 3 x 63 squarings, 1 + lanes products, one inner product. Returns the words on which the
/// public linear equation is imposed.
pub fn check(c: &mut Cx, sh: &Shape, q0: &[u64], q1: &[u64], body: &[u64]) -> Vec<Kv> {
    let rd = &mut Rd { p: body, i: 0 };
    let (ln, nf) = (sh.lanes, 1 << sh.m(1));
    let (mut ex, mut pb, mut u) = (vec![], vec![], vec![]);
    let r0 = openall(c, rd, f0(sh), &sh.lv[0], q0, &mut u, &mut pb);
    let r1 = openall(c, rd, fmt(sh, 1), &sh.lv[1], q1, &mut u, &mut pb);
    let mut tr = Tr::new(r0.clone().try_into().ok().unwrap(), T_TR);
    pb.extend(r0);
    let mut msg = |c: &mut Cx, tr: &mut Tr, pb: &mut Vec<Kv>, n: usize| {
        let m = tr.fresh(c, &rd.n(3 * n));
        pb.extend(tr.st.clone());
        m
    };
    for n in lens(sh) {
        ex.extend(msg(c, &mut tr, &mut pb, n));
    }
    let yw = msg(c, &mut tr, &mut pb, 192 + 2 * ln);
    let y: Vec<Fv> = yw.chunks(3).map(Fv::pack).collect();
    let mut s: Vec<Fv> = (0..3)
        .map(|k| {
            let mut a = y[64 * k + 63].clone();
            for t in (0..63).rev() {
                a = c.mul_add(&a, &a, &y[64 * k + t]);
            }
            a
        })
        .collect();
    for l in 0..=ln {
        if l > 0 {
            s = vec![y[190 + 2 * l].clone(), y[191 + 2 * l].clone(), Fv::default()];
        }
        let o = w3(c, s[0].v * s[1].v + s[2].v);
        c.enforce(&s[0], &s[1], &Fv::pack(&o).add(&s[2]));
        ex.extend(o);
    }
    ex.extend(yw);
    ex.extend(msg(c, &mut tr, &mut pb, sh.rows + 67));
    tr.wired(c, &r1);
    pb.extend(tr.st.clone());
    ex.extend(msg(c, &mut tr, &mut pb, 2 << sh.lv[1].k));
    let f = msg(c, &mut tr, &mut pb, nf);
    ex.extend(u);
    let a: Vec<Kv> = rd.n(3 * nf).iter().map(|&v| c.word(v)).collect();
    let mut acc = Fv::default();
    for p in 0..nf {
        let (x, w) = (Fv::pack(&f[3 * p..]), Fv::pack(&a[3 * p..]));
        if p + 1 < nf {
            acc = c.mul_add(&x, &w, &acc);
        } else {
            let o = w3(c, x.v * w.v + acc.v);
            c.enforce(&x, &w, &Fv::pack(&o).add(&acc));
            ex.extend(o);
        }
    }
    ex.extend(a);
    ex.extend(pb);
    c.ok &= rd.i == body.len();
    ex
}
/// The two matrix terms left to evaluate: block term and glue term.
pub struct Mt {
    pub kt: Vec<F>,
    pub om: Vec<F>,
    pub bl: Vec<F>,
    pub bh: Vec<F>,
    pub s: F,
}
/// Data shared by all leaves of one seal: the point for the hint, the batching powers.
pub struct Pt {
    pub r: Vec<F>,
    pub e: Vec<F>,
    pub eta: Vec<F>,
    pub pw: Vec<F>,
}
pub fn point(sh: &Shape, g: &mut G) -> Pt {
    let r: Vec<F> = (0..sh.m(1)).map(|_| g.f()).collect();
    let x = g.f();
    let n = sh.lv.iter().map(|l| l.t * (l.d + l.d / 3 * 2)).sum::<usize>() + 4 * R;
    let p = pows(x, F::ONE, 5 + n);
    Pt { e: eq_table(&r, F::ONE), r, eta: p[..5].to_vec(), pw: p[5..].to_vec() }
}
/// Weights on the leaf-dependent prefix of the exposed words (the rest, hint and public words, has weights common to
/// all leaves), target without matrix terms.
pub fn weights(sh: &Shape, rec: &Rec, pt: &Pt) -> (Vec<F>, F, Mt) {
    let (c, et, m) = (&rec.co, &pt.eta, sh.rows + 3);
    let mut w: Vec<F> = Vec::with_capacity(8000);
    let (k1, m1) = (sh.lv[1].k, sh.m(1));
    let p3 = |w: &mut Vec<F>, e: F| w.extend([e, cmul(&F::Y, &e), cmul(&F::Y2, &e)]);
    for e in c.bw.iter().chain(&c.mu) {
        p3(&mut w, *e);
    }
    for e in &c.ga {
        p3(&mut w, *e * et[1]);
    }
    for i in (0..m).chain(64..128) {
        p3(&mut w, c.lr2[i] * et[2] + if i < 64 { et[1] } else { F::ZERO });
    }
    for i in 0..2 << k1 {
        p3(&mut w, c.lf2[i] * et[3] + if i < 1 << k1 { et[2] } else { F::ZERO });
    }
    for g in &c.g0 {
        let g = *g * et[2];
        w.extend(c.lr[..m].iter().map(|l| *l * g));
    }
    for g in &c.g1 {
        let g = *g * et[3];
        for l in &c.lf {
            p3(&mut w, *l * g);
        }
    }
    let mut t = Wide::zero();
    let mut i = 0;
    let mut t2 = F::ZERO;
    for (q, l) in [(&c.q0, sh.lv[0]), (&c.q1, sh.lv[1])] {
        for x in q {
            for b in sel(*x, l.d) {
                if b == 1 {
                    t2 += pt.pw[i];
                }
                i += 1;
            }
        }
    }
    for d in &rec.d {
        for v in d {
            t.acc(pt.pw[i].widek(*v));
            i += 1;
        }
    }
    // hint evaluation: queries, zone, public words
    let tn = |x: u64| (0..m1).fold(F::ONE, |s, b| s * (F::ONE + pt.r[b].mulk(1 ^ omega_fast(x >> b))));
    let mut a = Wide::zero();
    for (x, g) in c.q0.iter().zip(&c.g0) {
        let mut v = c.lf.clone();
        for b in (0..k1).rev() {
            let s = omega_fast(x >> (m1 + b));
            for i in 0..1 << b {
                let h = v[i + (1 << b)].mulk(s);
                v[i] += h;
            }
        }
        a.acc((v[0] * *g).wide(&tn(*x)));
    }
    for (x, g) in c.q1.iter().zip(&c.g1) {
        a.acc(g.wide(&tn(*x)));
    }
    let tri: Vec<F> = c.lr[..48].chunks(3).map(|l| l[0] + cmul(&F::Y, &l[1]) + cmul(&F::Y2, &l[2])).collect();
    let mut z = Wide::zero();
    for (i, ch) in c.padw().chunks(16).enumerate() {
        z.acc(dot(ch, &tri).wide(&pt.e[PAD0 + i]));
    }
    let rp = pows(c.rr, c.kap, 64);
    for (i, s) in [0, m - 3, 63].iter().enumerate() {
        let e = &pt.e[PADCOL + 3 * i..];
        z.acc(rp[*s].wide(&(e[0] + cmul(&F::Y, &e[1]) + cmul(&F::Y2, &e[2]))));
    }
    for i in 0..8 {
        let j = J_M + i;
        z.acc((c.th[i] * c.lr[j >> 2]).wide(&pt.e[sh.zb() * 4 + (j & 3)]));
    }
    a.acc(z.red().wide(&c.lf[0]));
    let (bl, bh) = (eq_table(&pt.r[2..2 + N2], F::ONE), outer(&c.lf, &eq_table(&pt.r[2 + N2..], F::ONE)));
    let (x, y) = (twdot(&c.lb, &bl), twdot(&c.l3, &bh));
    let kt = (0..64).map(|t| c.sg[t] * x[t] * y[t]).collect();
    (
        w,
        rec.y + t.red() + t2 + a.red() * et[4],
        Mt { kt, om: outer(&c.lr[..sh.rows], &eq_table(&pt.r[..2], F::ONE)), bl, bh, s: et[4] },
    )
}
pub fn common(pt: &Pt) -> Vec<F> {
    std::iter::once(pt.eta[3])
        .chain(pt.e.iter().map(|e| *e * pt.eta[4]))
        .flat_map(|e| [e, cmul(&F::Y, &e), cmul(&F::Y2, &e)])
        .chain(pt.pw.iter().copied())
        .collect()
}
/// N_k[g] = sum over the row of b*_u om[j]
pub fn nvec(om: &[F]) -> [Vec<F>; 3] {
    let (m, bs) = (mats(), &st().bs);
    let mut t = vec![F::ZERO; 1 << 14];
    for u in 0..64 {
        for j in 0..J_AUX {
            t[u * 256 + j] = om[j].mulk(bs[u]);
        }
    }
    std::array::from_fn(|k| {
        m.ptr[k]
            .windows(2)
            .map(|p| m.col[k][p[0] as usize..p[1] as usize].iter().fold(F::ZERO, |s, &y| s + t[y as usize]))
            .collect()
    })
}
pub fn evec(c: &Co, m: &Mt) -> Vec<F> {
    let (ps, ew) = (psi(&m.kt), c.ew());
    let mut o = vec![F::ZERO; 1 << 14];
    for i in 0..64 {
        for j in 0..RW {
            o[i * 256 + j] = lm3(&ps, &(c.lz[i] * ew[j]));
        }
    }
    o
}
pub fn egl(sh: &Shape, c: &Co) -> Vec<F> {
    outer(&c.eb()[sh.zb()..], &c.lq)
}
pub fn direct(ci: &Circuit, c: &Co, m: &Mt) -> F {
    let (n, e) = (nvec(&m.om), evec(c, m));
    let b = dot(&n[0], &e) * c.ga[0] + dot(&n[1], &e) * c.ga[64] + dot(&n[2], &e);
    let eg = egl(&ci.sh, c);
    (b + dot(
        &c.gcoef(ci.sh.lanes),
        &right_mul(ci, &m.om, &outer(&m.bh, &m.bl)).iter().map(|r| dot(r, &eg)).collect::<Vec<_>>(),
    )) * m.s
}
/// Stand-alone check of a leaf (relay, or block without aggregate); the caller supplies the coins, which must be
/// private or derived from G(stub, body).
pub fn relay(ci: &Circuit, pa: &Par, x: &[u64; 8], s: &Stub, body: &[u64], coins: &[u64]) -> (bool, Count) {
    relay_without(ci, pa, x, s, body, coins, 0)
}
/// Test hook: equation number off (1..4) is dropped; 0 drops nothing.
pub fn relay_without(
    ci: &Circuit,
    pa: &Par,
    x: &[u64; 8],
    s: &Stub,
    body: &[u64],
    coins: &[u64],
    off: usize,
) -> (bool, Count) {
    let Some(r) = derive(ci, pa, x, s) else { return (false, Count::default()) };
    let mut c = Cx::native();
    let ex = check(&mut c, &ci.sh, &r.co.q0, &r.co.q1, body);
    let mut pt = point(&ci.sh, &mut G::new(coins));
    if off > 0 {
        pt.eta[off] = F::ZERO;
    }
    let (mut w, t, m) = weights(&ci.sh, &r, &pt);
    w.extend(common(&pt));
    assert_eq!(w.len(), ex.len());
    let mut a = Wide::zero();
    for (x, y) in w.iter().zip(&ex) {
        a.acc(x.widek(y.v()));
    }
    (c.ok && a.red() == t + direct(ci, &r.co, &m), c.n)
}
