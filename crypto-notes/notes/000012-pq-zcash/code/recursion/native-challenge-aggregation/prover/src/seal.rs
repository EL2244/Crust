//! The seal: one proof over k oracle-free checks, one public linear equation, matrix terms batched by commitment-free
//! sumchecks.
use crate::leaf::check;
use crate::block::*;
use crate::field::*;
use crate::oracle::*;
use crate::prove::*;
use crate::verify::*;
use std::time::Instant;
use crate::circuit::*;
use crate::hash::*;
use crate::leaf::*;
pub fn demo(c: &mut Cx, n: usize, s: u64) {
    let mut acc = c.digest(&[s, 2, 3, 4]);
    let mut tot = c.word(5);
    let z = c.ck(0);
    for i in 0..n {
        let p = (acc[0].v() % 3) as usize;
        let e1 = c.bit(p == 1);
        let e2 = c.bit(p == 2);
        c.enforce(e1.f(), e2.f(), z.f());
        let t = c.ck(tweak(T_APP, 0, 0, i as u64));
        let nx = c.node(&t, &acc, &e1, &e2, [&[i as u64, s, 1, 2], &[9, 9, s, i as u64]]);
        if i % 24 == 0 {
            let l = c.less(&acc, &nx);
            tot = c.alu(&tot, &nx[1], &l).0;
        }
        acc = nx;
    }
    for i in 0..4 {
        c.public(1 + i, &acc[i]);
    }
    c.public(5, &tot);
}
/// Peak resident memory of this process, in MB.
pub fn peak_mb() -> f64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| s.lines().find(|l| l.starts_with("VmHWM"))?.split_whitespace().nth(1)?.parse::<f64>().ok())
        .unwrap_or(0.)
        * 1024.
        / 1e6
}
pub fn shape(s: &str) -> Shape {
    let a: Vec<usize> = s.split(',').map(|x| x.parse().unwrap()).collect();
    Shape {
        nb: a[0],
        rows: a[1],
        lanes: a[2],
        zk: a[3] == 1,
        lv: a[4..].chunks(4).map(|c| Level { k: c[0], d: c[1], t: c[2], g: c[3] as u32 }).collect(),
    }
}
pub fn par(s: &str) -> Par {
    Par { g: s.split(',').map(|x| x.parse().unwrap()).collect::<Vec<u32>>().try_into().unwrap() }
}

/// The seal circuit is k aligned copies of one check circuit (loc), so its matrices are evaluated at the cost of one
/// copy.
pub struct Sealer {
    pub leaf: Circuit,
    pub ci: Circuit,
    pub loc: Circuit,
    pub k: usize,
    pub pos: Vec<u32>,
    pub n: Count,
}
#[derive(Clone)]
pub struct Seal {
    pub proof: Vec<u64>,
    pub def: Vec<F>,
}
pub fn sealer(leaf: Circuit, sh: &Shape, nl: usize, k: usize) -> Sealer {
    assert!(!sh.zk && sh.lanes == 1 && k <= 1 << (sh.nb - nl));
    let ls = Shape { nb: nl, ..sh.clone() };
    let mut c = Cx::new(Mode::Setup, &ls);
    let mut pos: Vec<u32> = check(&mut c, &leaf.sh, &[], &[], &[]).iter().map(|x| x.pos()).collect();
    pos.push(ls.one());
    let n = c.n.clone();
    let loc = c.finish().1.unwrap();
    let mut m: [Csr; 4] = Default::default();
    for j in 0..4 {
        for i in 0..k {
            let o = m[j].ent.len() as u32;
            m[j].ent.extend(loc.m[j].ent.iter().map(|e| (e.0 + ((i as u32) << (nl + 8)), e.1)));
            m[j].ptr.extend(loc.m[j].ptr.iter().map(|p| p + o));
            let e = m[j].ent.len() as u32;
            m[j].ptr.resize((i + 1) << (nl + 2), e);
        }
    }
    let vk = shake(&[&[5, k as u64], &loc.vk[..], &sh.encode()].concat())[..4].try_into().unwrap();
    Sealer { leaf, ci: Circuit { sh: sh.clone(), m, vk }, loc, k, pos, n }
}
fn key(s: &Sealer, r: &[Rec]) -> Dg {
    let mut w = vec![4];
    w.extend(s.ci.vk);
    w.extend(s.leaf.vk);
    for x in r {
        w.extend(x.id);
        w.extend(x.y.0);
    }
    shake(&w)[..4].try_into().unwrap()
}
fn padto(v: &[F], n: usize) -> Vec<F> {
    let mut v = v.to_vec();
    v.resize(n, F::ZERO);
    v
}
fn absorb(g: &mut G, m: &[F]) -> F {
    g.query(&m.iter().flat_map(|x| x.0).collect::<Vec<_>>(), 0, 0);
    g.f()
}
fn scp(g: &mut G, o: &mut Vec<F>, ps: &mut Vec<(Vec<F>, Vec<F>)>, n: usize) -> Vec<F> {
    (0..n)
        .map(|_| {
            let m = ps.iter().fold([F::ZERO; 2], |a, p| {
                let b = sc_msg(&p.0, &p.1);
                [a[0] + b[0], a[1] + b[1]]
            });
            o.extend(m);
            let r = absorb(g, &m);
            for p in ps.iter_mut() {
                p.0 = fold1(&p.0, r);
                p.1 = fold1(&p.1, r);
            }
            r
        })
        .collect()
}
fn scv(g: &mut G, d: &mut std::slice::Iter<F>, t: &mut F, n: usize) -> Vec<F> {
    (0..n)
        .map(|_| {
            let m = [*d.next().unwrap(), *d.next().unwrap()];
            let r = absorb(g, &m);
            *t = m[0] + r * (*t + m[1] + r * m[1]);
            r
        })
        .collect()
}
fn rows4(sh: &Shape, v: &[F]) -> Vec<F> {
    let mut o = vec![F::ZERO; 4 << sh.nb];
    for (n, x) in v.iter().enumerate() {
        o[4 * (sh.zb() + n / 3) + n % 3] = *x;
    }
    o
}
/// returns (sum of matrix terms, proof)
pub fn defer_prove(ci: &Circuit, cl: &[(&Co, Mt)], g: &mut G) -> (F, Vec<F>) {
    let (sh, mt) = (&ci.sh, mats());
    let (cw, ln) = (sh.words() - J_IO, sh.lanes);
    let mut o = vec![];
    let es: Vec<Vec<F>> = cl.iter().map(|(c, m)| evec(c, m)).collect();
    let egs: Vec<Vec<F>> = cl.iter().map(|x| egl(sh, x.0)).collect();
    let bs: Vec<Vec<F>> = cl.iter().map(|x| outer(&x.1.bh, &x.1.bl)).collect();
    let ags: Vec<Vec<F>> = cl
        .iter()
        .zip(&egs)
        .map(|((c, _), eg)| {
            let cf = c.gcoef(ln);
            let mut ag = vec![F::ZERO; cw << sh.nb];
            for k in 0..4 {
                for n in 0..ci.m[k].ptr.len() {
                    let u = cf[4 * (n % ln) + k] * eg[n / ln];
                    for e in ci.m[k].row(n) {
                        ag[cix(cw, e.0)] += cmul(&e.1, &u);
                    }
                }
            }
            ag
        })
        .collect();
    let mut ps: Vec<_> = (0..cl.len())
        .map(|i| {
            let (c, m) = &cl[i];
            let mut l = vec![F::ZERO; 1 << 14];
            for k in 0..3 {
                for (r, p) in mt.ptr[k].windows(2).enumerate() {
                    if p[0] < p[1] {
                        let u = es[i][r] * c.ga[64 * k];
                        for &y in &mt.col[k][p[0] as usize..p[1] as usize] {
                            l[y as usize] += u;
                        }
                    }
                }
            }
            let mut s = vec![Wide::zero(); 256];
            for u in 0..64 {
                for j in 0..J_AUX {
                    s[j].acc(l[u * 256 + j].widek(st().bs[u]));
                }
            }
            for (a, b) in ags[i].chunks(cw).zip(&bs[i]) {
                for j in 0..cw {
                    s[J_IO + j].acc(a[j].wide(b));
                }
            }
            (
                padto(&m.om, 256).iter().map(|x| *x * m.s).collect::<Vec<_>>(),
                s.iter().map(|w| w.red()).collect::<Vec<_>>(),
            )
        })
        .collect();
    let v = ps.iter().fold(F::ZERO, |s, p| s + dot(&p.0, &p.1));
    absorb(g, &[v]);
    let ej = eq_table(&scp(g, &mut o, &mut ps, 8), F::ONE);
    let s1: Vec<F> = ps.iter().map(|p| p.0[0]).collect();
    let mut pb: Vec<_> = nvec(&ej)
        .into_iter()
        .enumerate()
        .map(|(k, n)| {
            let mut e = vec![F::ZERO; 1 << 14];
            for i in 0..cl.len() {
                let u = s1[i] * cl[i].0.ga[64 * k];
                for (a, b) in e.iter_mut().zip(&es[i]) {
                    *a += u * *b;
                }
            }
            (n, e)
        })
        .collect();
    let vb = pb.iter().fold(F::ZERO, |s, p| s + dot(&p.0, &p.1));
    o.push(vb);
    absorb(g, &[vb]);
    scp(g, &mut o, &mut pb, 14);
    let mut ps: Vec<_> = (0..cl.len())
        .map(|i| {
            (
                bs[i].iter().map(|x| *x * s1[i]).collect::<Vec<_>>(),
                ags[i].chunks(cw).map(|a| dot(a, &ej[J_IO..])).collect::<Vec<_>>(),
            )
        })
        .collect();
    let eb = eq_table(&scp(g, &mut o, &mut ps, sh.nb), F::ONE);
    let mut pr: Vec<_> = right_mul(ci, &ej, &eb)
        .iter()
        .enumerate()
        .map(|(k, n)| {
            let mut e = vec![F::ZERO; n.len()];
            for i in 0..cl.len() {
                let u = ps[i].0[0] * cl[i].0.gcoef(ln)[k];
                for (a, b) in e.iter_mut().zip(&egs[i]) {
                    *a += u * *b;
                }
            }
            (rows4(sh, n), e)
        })
        .collect();
    for (k, p) in pr.iter_mut().enumerate() {
        let mut e = vec![F::ZERO; egs[0].len()];
        e[..p.1.len()].copy_from_slice(&p.1);
        for i in 0..cl.len() {
            let u = ps[i].0[0] * cl[i].0.gcoef(ln)[k];
            for n in p.1.len()..e.len() {
                e[n] += u * egs[i][n];
            }
        }
        p.1 = rows4(sh, &e);
    }
    scp(g, &mut o, &mut pr, sh.nb + 2);
    (v, o)
}
/// tm: (seconds per block, seconds summed over leaves)
pub fn defer_verify(ci: &Circuit, cl: &[(&Co, Mt)], g: &mut G, v: F, d: &[F], tm: &mut [f64; 2]) -> bool {
    let sh = &ci.sh;
    if d.len() != 2 * (24 + 2 * sh.nb) + 1 {
        return false;
    }
    let t0 = Instant::now();
    let d = &mut d.iter();
    let one = F::ONE;
    absorb(g, &[v]);
    let mut t = v;
    let rj = scv(g, d, &mut t, 8);
    let mut tb = *d.next().unwrap();
    t += tb;
    absorb(g, &[tb]);
    let rg = scv(g, d, &mut tb, 14);
    let rb = scv(g, d, &mut t, sh.nb);
    let rr = scv(g, d, &mut t, sh.nb + 2);
    let e = |r: &[F]| eq_table(r, one);
    let (ej, eg, er) = (e(&rj), e(&rg), e(&rr));
    let nk = nvec(&ej).map(|n| dot(&n, &eg));
    let ms: Vec<F> = right_mul(ci, &ej, &e(&rb)).iter().map(|n| dot(&rows4(sh, n), &er)).collect();
    let (g1, gq, gz, b1, b2, rq, r1, r2) = (
        e(&rg[..6]),
        e(&rg[6..8]),
        e(&rg[8..]),
        e(&rb[..N2]),
        e(&rb[N2..]),
        e(&rr[..2]),
        e(&rr[2..2 + N2]),
        e(&rr[2 + N2..]),
    );
    tm[0] += t0.elapsed().as_secs_f64();
    let t0 = Instant::now();
    for (c, m) in cl {
        let s = dot(&m.om, &ej) * m.s;
        let (x, y, z) = (twdot(&c.l1, &g1), twdot(&c.lq, &gq), twdot(&c.lz, &gz));
        tb += s
            * (nk[0] * c.ga[0] + nk[1] * c.ga[64] + nk[2])
            * (0..64).fold(F::ZERO, |a, i| a + m.kt[i] * x[i] * y[i] * z[i]);
        t += s
            * dot(&m.bl, &b1)
            * dot(&m.bh, &b2)
            * dot(&c.lq, &rq)
            * dot(&c.lb, &r1)
            * dot(&c.l3, &r2)
            * dot(&c.gcoef(sh.lanes), &ms);
    }
    tm[1] += t0.elapsed().as_secs_f64();
    t.is_zero() && tb.is_zero()
}
pub fn seal(s: &Sealer, r: &[Rec], b: &[&[u64]], force: bool, log: bool) -> Option<Seal> {
    let nl = s.loc.sh.nb;
    let mut w = Witness { w: vec![], ab: vec![], used: s.k << nl, x: [1, 0, 0, 0, 0, 0, 0, 0] };
    for (r, b) in r.iter().zip(b) {
        let mut c = Cx::new(Mode::Witness, &s.loc.sh);
        check(&mut c, &s.leaf.sh, &r.co.q0, &r.co.q1, b);
        if !c.ok && !force {
            return None;
        }
        let mut u = c.finish().0;
        u.ab.resize(4 << nl, (F::ZERO, F::ZERO));
        w.w.extend(u.w);
        w.ab.extend(u.ab);
    }
    w.w.resize(s.ci.sh.stride() << s.ci.sh.nb, 0);
    let mut def = vec![];
    let proof = prove(&s.ci, &key(s, r), w, log, &mut |sd| {
        let t0 = Instant::now();
        let mut g = G::new(&sd);
        let pt = point(&s.leaf.sh, &mut g);
        let xi = pows(g.f(), F::ONE, r.len());
        let mut cm = common(&pt);
        let one = g.f();
        cm.push(one);
        let (mut o, mut t, mut cl) = (vec![], F::ZERO, vec![]);
        for i in 0..r.len() {
            let (w, u, mut m) = weights(&s.leaf.sh, &r[i], &pt);
            o.extend(s.pos.iter().zip(w.iter().chain(&cm)).map(|(p, w)| (*p + ((i as u32) << (nl + 8)), *w * xi[i])));
            t += (u + one) * xi[i];
            m.s = m.s * xi[i];
            cl.push((&r[i].co, m));
        }
        let (v, d) = defer_prove(&s.leaf, &cl, &mut g);
        def = d;
        if log {
            eprint!("(deferral {:.1}) ", t0.elapsed().as_secs_f64() * 1e3);
        }
        (o, t + v)
    })?;
    Some(Seal { proof, def })
}
pub fn verify_seal(s: &Sealer, r: &[Rec], p: &Seal, tm: &mut [f64; 2]) -> bool {
    if r.len() != s.k {
        return false;
    }
    let nl = s.loc.sh.nb;
    let mut c = Cx::native();
    let k = c.cd(&key(s, r));
    let x = std::array::from_fn(|_| c.ck(0));
    let mut ok = false;
    verify_in(&mut c, &s.ci, k, &x, &p.proof, &mut |sd, pv, rw, cf, xg| {
        let mut g = G::new(&sd);
        let pt = point(&s.leaf.sh, &mut g);
        let xi = pows(g.f(), F::ONE, r.len());
        let mut cm = common(&pt);
        let one = g.f();
        cm.push(one);
        let (ej, eb, eh) =
            (eq_table(&rw[..8], F::ONE), eq_table(&rw[8..8 + nl], F::ONE), eq_table(&rw[8 + nl..], F::ONE));
        let ep: Vec<F> = s.pos.iter().map(|p| ej[*p as usize & 255] * eb[*p as usize >> 8]).collect();
        let ec = dot(&cm, &ep[ep.len() - cm.len()..]);
        let gl =
            eval_glue(&s.loc, cf, &xg[..nl + 2], &rw[..8 + nl]) * dot(&eh[..s.k], &eq_table(&xg[nl + 2..], F::ONE));
        let (mut e, mut t, mut cl) = (F::ZERO, pv, vec![]);
        let t0 = Instant::now();
        for i in 0..r.len() {
            let (w, u, mut m) = weights(&s.leaf.sh, &r[i], &pt);
            e += (dot(&w, &ep) + ec) * xi[i] * eh[i];
            t += (u + one) * xi[i];
            m.s = m.s * xi[i];
            cl.push((&r[i].co, m));
        }
        tm[1] += t0.elapsed().as_secs_f64();
        ok = defer_verify(&s.leaf, &cl, &mut g, t, &p.def, tm);
        (e, gl)
    });
    c.ok && ok
}
