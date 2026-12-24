// Sets 87 and 65: device, host, spend relation and the rule for shared accounts ("list rule"); one reply per rk. id =
// (purpose, index), 4 bytes each; ver = (build, mode); mode 0 is deterministic, mode 1 adds the device's own
// randomness. Not constant time.
// H2 = cSHAKE256(N="",S="KS "||tag) over u32-length-prefixed parts. Its tags include ak (a public key), kd (one shifted
// key), kt (all shifted keys of an action), m (the message), pl (an account's list of keys and threshold) and plf
// (filler for unused seats of that list).
use crate::{base::*, rng};
use rayon::prelude::*;
fn hx(tag: &str, parts: &[&[u8]]) -> X {
    let s = ["KS ", tag].concat();
    let mut v = vec![1, 136, 1, 0, 1, 8 * s.len() as u8];
    v.extend(s.bytes());
    v.resize(136, 0);
    for p in parts {
        v.extend((p.len() as u32).to_le_bytes());
        v.extend(*p)
    }
    X::pad(136, &[&v], 4)
}
fn h2(tag: &str, parts: &[&[u8]], n: usize) -> Vec<u8> {
    hx(tag, parts).n(n)
}
type B = Vec<u8>;
pub struct C {
    p: P,
    sh: u32,
    b: i32,
    t: u8,
    u: u8,
    rho: B,
    a: Vec<V>,
    pid: B,
    dom: B,
}
#[derive(Clone)]
struct Ex {
    t: V,
    kappa: B,
    xh: B,
    ver: [u8; 2],
}
#[derive(Clone)]
struct Dev {
    seed: B,
    id: [u8; 8],
    ver: [u8; 2],
}
struct Sess {
    d: Dev,
    dom: B,
    sig: B,
    parts: Vec<u16>,
    seen: Vec<B>,
} // the device's RAM after one approval
struct Row {
    r: V,
    t1: V,
    e: V,
    pk: B,
    salt: B,
    next: u32,
}
#[derive(Clone)]
struct Pl {
    th: u8,
    ak: Vec<B>,
}
struct Part {
    rows: Vec<(Row, B, Ex)>,
    pos: Vec<u8>,
    redraw: usize,
}
fn kd(pk: &[u8]) -> B {
    h2("kd", &[&pk[32..]], 32)
}
fn kt(pks: &[&B]) -> B {
    h2("kt", &[&pks.iter().flat_map(|p| kd(p)).collect::<B>()], 32)
}
fn mk(dom: &[u8], sig: &[u8], i: u16, n: u8, kd: &[u8]) -> B {
    [dom, &h2("m", &[sig, &i.to_le_bytes(), &[n], kd], 32)].concat()
}
fn ak(e: &Ex) -> B {
    h2("ak", &[&e.kappa, &pack(&e.t, 23, md)], 32)
}
fn hpl(c: &C, l: &Pl) -> B {
    h2("pl", &[&c.dom[13..], &[l.th], &l.ak.concat()], 32)
}
impl C {
    fn new(p: P, sh: u32, label: &str, net: &[u8; 4], t: u8, u: u8, weak: bool) -> C {
        let b = if p == P87 { 3456 } else { 4080 };
        let eb = 4096 - p.eta;
        let rho = h(&[format!("{} {}", label, p.name()).as_bytes()], 32);
        let rg: B = [-b, b - 1, -eb, eb - 1].iter().flat_map(|x: &i32| x.to_le_bytes()).collect();
        let pid =
            if weak { vec![0; 32] } else { h2("pid", &[&[p.k as u8, p.l as u8, 19 - sh as u8], &rho, &rg, net], 32) };
        C {
            p,
            sh,
            b,
            t,
            u,
            a: expand_a(p, &rho),
            rho,
            pid,
            dom: [&b"key-shift"[..], net, &[p.name() as u8, t, u]].concat(),
        }
    }
    fn std(p: P, t: u8, u: u8) -> C {
        C::new(p, 1, "shared matrix", b"main", t, u, false)
    }
    fn g(&self) -> i32 {
        G1 >> self.sh
    }
    fn cap(&self) -> i32 {
        G1 - 2 * self.p.beta() - 1 - self.p.tau as i32 * self.b
    }
    fn eb(&self) -> i32 {
        4096 - self.p.eta
    }
    fn keys(&self, d: &Dev) -> (V, V, B) {
        let k = h2("key", &[&d.seed, &self.pid, &d.id], 256);
        let (s1, s2) = expand_s(self.p, &k[..64]);
        (s1, s2, k)
    }
    fn export(&self, d: &Dev) -> Ex {
        let (s1, s2, k) = self.keys(d);
        Ex { t: add(&mv(&self.a, &nttv(&s1)), &s2), kappa: k[128..192].to_vec(), xh: k[192..].to_vec(), ver: d.ver }
    }
    fn press(&self, d: &Dev, sig: &[u8], parts: &[u16]) -> Sess {
        Sess { d: d.clone(), dom: self.dom.clone(), sig: sig.to_vec(), parts: parts.to_vec(), seen: vec![] }
    }
    fn pass(&self, s: &Sess, q: &[u8], trng: &[u8], cap: usize) -> Option<(B, usize)> {
        self.first(s, q, trng, cap, (true, true))
    }
    /// The first trial at which the tests on z and on the low part give `want`. Only tests ask for a trial that fails.
    fn first(&self, s: &Sess, q: &[u8], trng: &[u8], cap: usize, want: (bool, bool)) -> Option<(B, usize)> {
        let p = self.p;
        let (s1, s2, k) = self.keys(&s.d);
        let (s1, s2) = (nttv(&s1), nttv(&s2));
        let kr = h2("coin", &[&k[64..128], &q[163..], &q[99..163], trng], 64);
        let mu = h(&[&q[2..66], &[0, 0], &mk(&s.dom, &s.sig, u16::from_le_bytes([q[0], q[1]]), q[98], &q[66..98])], 64);
        let rp = h(&[&kr, &mu], 64);
        for n in 0..cap {
            let y = map(&expand_mask(p, &rp, n * p.l), |v| (v + (1 << self.sh) - 1) >> self.sh);
            let w = mv(&self.a, &nttv(&y));
            let ct = h(&[&mu, &pack(&hi(&w), 4, |x| x)], p.cl);
            let c = ntt(&ball(p, &ct));
            let z = add(&y, &sc(&c, &s1));
            if (inf(&z) < self.g() - p.beta()) != want.0 {
                continue;
            }
            if (inf(&lo(&sub(&w, &sc(&c, &s2)))) < G2 - p.beta()) != want.1 {
                continue;
            }
            return Some(([ct, pack(&z, 20 - self.sh, |x| self.g() - x)].concat(), n + 1));
        }
        None
    }
    /// request = i(2) tr(64) kd(32) n(1) salt(64) ver(2). The reply is computed twice and compared, as a precaution
    /// against faults in deterministic signing (Groot Bruinderink and Pessl, ePrint 2018/355).
    fn sign(&self, s: &mut Sess, q: &[u8], trng: &[u8]) -> Option<(B, usize)> {
        if q.len() != 165
            || q[163..] != s.d.ver
            || s.dom != self.dom
            || s.sig.len() != 32
            || q[98] < 1
            || q[98] > self.t
            || !s.parts.contains(&u16::from_le_bytes([q[0], q[1]]))
            || (s.d.ver[1] == 1) != (trng.len() == 64)
            || (s.d.ver[1] == 0 && !trng.is_empty())
        {
            return None;
        }
        if s.seen.iter().any(|x| x == q) || s.seen.iter().filter(|x| x[..2] == q[..2]).count() >= 4 {
            return None;
        }
        s.seen.push(q.to_vec());
        let l = 65536 / self.p.l;
        let a = self.pass(s, q, trng, l)?;
        let tag = h2("tag", &[&a.0], 16);
        let b = self.pass(s, q, trng, l)?;
        if h2("tag", &[&b.0], 16) != tag {
            return None;
        }
        Some(b)
    }
    fn req(&self, w: &Row, i: u16, n: u8, ver: [u8; 2]) -> B {
        [&i.to_le_bytes()[..], &h(&[&w.pk], 64), &kd(&w.pk), &[n], &w.salt, &ver].concat()
    }
    fn zdec(&self, r: &[u8]) -> V {
        unpack(&r[self.p.cl..], 20 - self.sh, |x| self.g() - x)
    }
    /// Err = bad reply (ctr stays); Ok(None) = checked reply fails Acc
    fn shift(&self, t: &V, w: &Row, m: &[u8], rep: &[u8], chk: bool) -> Result<Option<B>, ()> {
        let p = self.p;
        if rep.len() != p.cl + 32 * p.l * (20 - self.sh as usize) {
            return Err(());
        }
        let (ct, z) = (&rep[..p.cl], self.zdec(rep));
        let c = ntt(&ball(p, ct));
        let v = sub(&mv(&self.a, &nttv(&z)), &sc(&c, &nttv(t)));
        if chk
            && (inf(&z) >= self.g() - p.beta()
                || inf(&lo(&v)) >= G2 - p.beta()
                || h(&[&h(&[&h(&[&w.pk], 64), &[0, 0], m], 64), &pack(&hi(&v), 4, |x| x)], p.cl) != ct)
        {
            return Err(());
        }
        let z2 = add(&z, &sc(&c, &nttv(&w.r)));
        let zh = nttv(&z2);
        let hh = zip(&v, &sc(&c, &nttv(&w.e)), |a, b| (dec(a).0 != dec(a + b).0) as i32);
        Ok(
            if inf(&z2) > self.cap()
                || (0..256).any(|i| zh.iter().all(|q| md(q[i]) == 0))
                || hh.iter().flatten().sum::<i32>() > p.om as i32
            {
                None
            } else {
                Some(enc_sig(p, ct, &z2, &hh))
            },
        )
    }
    fn inp(&self, pl: &Pl, real: &[(u8, [u8; 2])], sig: &[u8], i: u16, n: u8, weak: bool) -> B {
        let mut v = vec![];
        if !weak {
            for (p, r) in real {
                v.push(*p);
                v.extend(&pl.ak[*p as usize - 1]);
                v.extend(r)
            }
        }
        h2("in", &[&self.pid, &self.dom[13..], &hpl(self, pl), b"host", &v, sig, &i.to_le_bytes(), &[n]], 64)
    }
    /// the host's randomness, from (x_h, kappa_h, In, ctr); x_h is the host secret exported with the first spend key
    fn rand(&self, t: &V, xh: &[u8], kap: &[u8], ip: &[u8], c0: u32, filt: bool) -> Row {
        assert!(kap.len() == 64);
        for ctr in c0.. {
            let mut x = hx("rand", &[xh, kap, ip, &ctr.to_le_bytes()]);
            let r: V =
                (0..self.p.l).map(|_| std::array::from_fn(|_| x.below(2 * self.b as u32) as i32 - self.b)).collect();
            let u = add(t, &mv(&self.a, &nttv(&r)));
            let (t1, e) = (map(&u, |x| p2r(x).0), map(&u, |x| p2r(x).1));
            if filt
                && (t1.iter().flatten().any(|&x| x < 1 || x > 1022)
                    || e.iter().flatten().any(|&x| x < -self.eb() || x >= self.eb()))
            {
                continue;
            }
            return Row {
                pk: [&self.rho[..], &pack(&t1, 10, |x| x)].concat(),
                r,
                t1,
                e,
                salt: h2("salt", &[xh, kap, ip, &ctr.to_le_bytes()], 64),
                next: ctr + 1,
            };
        }
        unreachable!()
    }
    /// link(n,request): the channel to row n's device; None = refusal or loss. bad = a faulty host (advances ctr, no
    /// reply check)
    fn build(
        &self,
        pl: &Pl,
        real: &[(u8, Ex)],
        kap: &[u8],
        sig: &[u8],
        i: u16,
        bad: bool,
        link: &mut dyn FnMut(u8, &[u8]) -> Option<B>,
    ) -> Option<Part> {
        let rv: Vec<_> = real.iter().map(|x| (x.0, x.1.ver)).collect();
        let (xh, mut rows, mut redraw) = (&real[0].1.xh[..], vec![], 0);
        for n in 1..=self.t {
            let ip = self.inp(pl, &rv, sig, i, n, false);
            let thr =
                |c: u32| Dev { seed: h2("dummy", &[xh, kap, &ip, &c.to_le_bytes()], 32), id: [0; 8], ver: [1, 0] };
            let mut tw = thr(0); /* fresh per attempt: first ctr of the attempt */
            let isr = n as usize <= real.len();
            let mut ex = if isr { real[n as usize - 1].1.clone() } else { self.export(&tw) };
            let mut w = self.rand(&ex.t, xh, kap, &ip, 0, true);
            let mut miss = 0;
            loop {
                let q = self.req(&w, i, n, ex.ver);
                let rep = if isr {
                    link(n, &q)
                } else {
                    self.pass(&self.press(&tw, sig, &[i]), &q, &[], 65536 / self.p.l).map(|x| x.0)
                };
                match rep.ok_or(()).and_then(|r| self.shift(&ex.t, &w, &mk(&self.dom, sig, i, n, &kd(&w.pk)), &r, !bad))
                {
                    Ok(Some(s)) => {
                        rows.push((w, s, ex));
                        break;
                    }
                    Ok(None) => {
                        redraw += 1;
                        if !isr {
                            tw = thr(w.next);
                            ex = self.export(&tw)
                        }
                        w = self.rand(&ex.t, xh, kap, &ip, w.next, true)
                    }
                    Err(_) => {
                        miss += 1;
                        if miss > 8 {
                            return None;
                        }
                        if bad {
                            w = self.rand(&ex.t, xh, kap, &ip, w.next, true)
                        }
                    }
                }
            }
        }
        Some(Part { rows, pos: real.iter().map(|x| x.0).collect(), redraw })
    }
    fn sized(&self, pk: &[u8]) -> bool {
        pk.len() == 32 + 320 * self.p.k
    }
    fn rel(&self, pk: &[u8], t: &V, r: &V, e: &V) -> bool {
        self.sized(pk)
            && (t.len(), r.len(), e.len()) == (self.p.k, self.p.l, self.p.k)
            && r.iter().flatten().all(|&x| x >= -self.b && x < self.b)
            && e.iter().flatten().all(|&x| x >= -self.eb() && x < self.eb())
            && inf(&sub(&zip(&unpack(&pk[32..], 10, |x| x), e, |a, b| (a << 13) + b), &add(t, &mv(&self.a, &nttv(r)))))
                == 0
    }
    /// list rule, on the witness
    fn rule(&self, k: &[u8], pl: &Pl, a: &Part) -> bool {
        let th = pl.th as usize;
        pl.ak.len() == self.u as usize
            && th >= 1
            && pl.th <= self.u.min(self.t)
            && a.rows.len() == self.t as usize
            && a.pos.len() >= th
            && a.rows.iter().all(|x| self.sized(&x.0.pk))
            && kt(&a.rows.iter().map(|x| &x.0.pk).collect::<Vec<_>>()) == k
            && a.rows.iter().all(|(w, _, e)| self.rel(&w.pk, &e.t, &w.r, &w.e))
            && (0..th).all(|n| {
                a.pos[n] >= 1
                    && a.pos[n] <= self.u
                    && (n == 0 || a.pos[n - 1] < a.pos[n])
                    && ak(&a.rows[n].2) == pl.ak[a.pos[n] as usize - 1]
            })
    }
    fn ver(&self, pk: &[u8], m: &[u8], s: &[u8]) -> bool {
        self.sized(pk)
            && s.len() == self.p.cl + 640 * self.p.l + self.p.om + self.p.k
            && pk[..32] == self.rho[..]
            && unpack(&pk[32..], 10, |x| x).iter().flatten().all(|&x| x >= 1 && x <= 1022)
            && both(self.p, pk, m, s)
            && inf(&dec_sig(self.p, s).1) <= self.cap()
    }
    fn auth(&self, k: &[u8], sig: &[u8], i: u16, au: &[(&B, &B)]) -> bool {
        au.len() == self.t as usize
            && au.iter().all(|x| self.sized(x.0))
            && kt(&au.iter().map(|x| x.0).collect::<Vec<_>>()) == k
            && au.iter().enumerate().all(|(n, (pk, s))| self.ver(pk, &mk(&self.dom, sig, i, n as u8 + 1, &kd(pk)), s))
    }
    fn acct(&self, x: &mut X, m: u8, th: u8) -> (Vec<Dev>, Vec<Ex>, Pl) {
        let d: Vec<_> = (0..m).map(|_| dev(x)).collect();
        let e: Vec<_> = d.iter().map(|d| self.export(d)).collect();
        let vs = x.n(32);
        let a = (0..self.u).map(|j| if j < m { ak(&e[j as usize]) } else { h2("plf", &[&vs, &[j]], 32) }).collect();
        (d, e, Pl { th, ak: a })
    }
    fn honest(&self, d: &[Dev], e: &[Ex], pl: &Pl, pos: &[u8], kap: &[u8], sig: &[u8], i: u16, tr: &mut usize) -> Part {
        let real: Vec<_> = pos.iter().map(|&p| (p, e[p as usize - 1].clone())).collect();
        self.build(pl, &real, kap, sig, i, false, &mut |n, q| {
            self.sign(&mut self.press(&d[pos[n as usize - 1] as usize - 1], sig, &[i]), q, &[]).map(|x| {
                *tr += x.1;
                x.0
            })
        })
        .unwrap()
    }
}
fn au(a: &Part) -> Vec<(&B, &B)> {
    a.rows.iter().map(|x| (&x.0.pk, &x.1)).collect()
}
fn kk(a: &Part) -> B {
    kt(&a.rows.iter().map(|x| &x.0.pk).collect::<Vec<_>>())
}
fn dev(x: &mut X) -> Dev {
    Dev { seed: x.n(32), id: [1, 0, 0, 0, 0, 0, 0, 0], ver: [1, 0] }
}
fn rq(x: &mut X, ver: [u8; 2]) -> B {
    [&[0, 0][..], &x.n(96), &[1], &x.n(64), &ver].concat()
}
fn sum<const N: usize>(n: usize, f: impl Fn(usize) -> [usize; N] + Sync + Send) -> [usize; N] {
    (0..n).into_par_iter().map(f).reduce(|| [0; N], |a, b| std::array::from_fn(|i| a[i] + b[i]))
}
fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{:02x}", x)).collect()
}
fn solve(c: &C, d: &C, t: &V, u: &V) -> V {
    let l = c.p.l;
    let q = Q as i64;
    let rh = nttv(&sub(t, u));
    let mut s = vec![[0; 256]; l];
    for i in 0..256 {
        let mut m: Vec<Vec<i64>> = (0..l)
            .map(|r| (0..l).map(|j| md(c.a[r][j][i] - d.a[r][j][i]) as i64).chain([md(rh[r][i]) as i64]).collect())
            .collect();
        for k in 0..l {
            let iv = pw(m[k][k], (Q - 2) as u32);
            for j in 0..=l {
                m[k][j] = m[k][j] * iv % q
            }
            for r in 0..l {
                if r != k {
                    let f = m[r][k];
                    for j in 0..=l {
                        m[r][j] = (m[r][j] - f * m[k][j]).rem_euclid(q)
                    }
                }
            }
        }
        for k in 0..l {
            s[k][i] = m[k][l] as i32
        }
    }
    sc(&[1; 256], &s)
}
pub fn vecs(n: usize) {
    for p in [P87, P65] {
        let c = C::std(p, 2, 4);
        for i in 0..n {
            let mut x = rng("vector", i);
            let (d, e, pl) = c.acct(&mut x, 1, 1);
            let (sig, kap) = (x.n(32), x.n(64));
            let w = c.rand(&e[0].t, &e[0].xh, &kap, &c.inp(&pl, &[(1, [1, 0])], &sig, 7, 1, false), 0, true);
            let q = c.req(&w, 7, 1, [1, 0]);
            let (r, a) = c.sign(&mut c.press(&d[0], &sig, &[7]), &q, &[]).unwrap();
            println!(
                "{} {} {} {} {} {}",
                p.name(),
                hex(&[&d[0].seed[..], &d[0].id, &c.dom, &sig, &[7, 0]].concat()),
                hex(&q),
                a,
                hex(&r),
                if i < 2 {
                    hex(&[pack(&e[0].t, 23, md), c.keys(&d[0]).2[128..].to_vec()].concat())
                } else {
                    "-".into()
                }
            )
        }
    }
}
pub fn matrix(set: usize, n: usize) {
    let c = C::std(if set == 87 { P87 } else { P65 }, 1, 1);
    let l = |b: &[u8]| b.iter().map(|x| format!("{},", x)).collect::<String>();
    let a = pack(&c.a.concat(), 8 * n as u32, |x| if n > 0 { x } else { 0 });
    println!("static const uint8_t RHO0[32]={{{}}};", l(&c.rho));
    if n > 0 {
        println!(
            "static const uint8_t AHASH[16]={{{}}};\nstatic const uint8_t AB[]__attribute__((aligned(4)))={{{}0}};\n#define AH ((const {}*)AB)",
            l(&X::new(168, &[&c.rho, &a]).n(16)),
            l(&a),
            if n == 4 { "int32_t" } else { "uint8_t" }
        )
    }
}
/// Inputs that break one check of the device, the host, the list rule or the validator and pass all others. Returns
/// (cases, accepted).
fn single(c: &C, cl: &C, i: usize) -> [usize; 2] {
    let (p, mut x, mut out) = (c.p, rng("single", i), vec![]);
    let (d, e, pl) = c.acct(&mut x, 1, 1);
    let (s, k) = (x.n(32), x.n(64));
    let a = c.honest(&d, &e, &pl, &[1], &k, &s, 0, &mut 0);
    let (w, t) = (&a.rows[0].0, &e[0].t);
    let msg = |w: &Row| mk(&c.dom, &s, 0, 1, &kd(&w.pk));
    let reply = |w: &Row| c.sign(&mut c.press(&d[0], &s, &[0]), &c.req(w, 0, 1, [1, 0]), &[]).unwrap().0;
    let (q, m, rep) = (c.req(w, 0, 1, [1, 0]), msg(w), reply(w));
    // device: short request, short sighash, row number above T, missing and stray randomness
    out.push(c.sign(&mut c.press(&d[0], &s, &[0]), &q[..99], &[]).is_some());
    out.push(c.sign(&mut c.press(&d[0], &s[..31], &[0]), &q, &[]).is_some());
    out.push(c.sign(&mut c.press(&d[0], &s, &[0]), &c.req(w, 0, 2, [1, 0]), &[]).is_some());
    out.push(
        c.sign(&mut c.press(&Dev { ver: [1, 1], ..d[0].clone() }, &s, &[0]), &c.req(w, 0, 1, [1, 1]), &[]).is_some(),
    );
    out.push(c.sign(&mut c.press(&d[0], &s, &[0]), &q, &[0; 5]).is_some());
    // host: a long reply, and replies with the right challenge from a trial that fails one of the signer's tests
    out.push(c.shift(t, w, &m, &[&rep[..], &[0]].concat(), true).is_ok());
    for want in [(false, true), (true, false)] {
        let bad = (0..=255).find_map(|j| {
            let mut q = q.clone();
            q[99] ^= j;
            let r = c.first(&c.press(&d[0], &s, &[0]), &q, &[], 999, want)?.0;
            let v = sub(&mv(&c.a, &nttv(&c.zdec(&r))), &sc(&ntt(&ball(p, &r[..p.cl])), &nttv(t)));
            let mu = h(&[&q[2..66], &[0, 0], &m], 64);
            (inf(&c.zdec(&r)) < c.g() && h(&[&mu, &pack(&hi(&v), 4, |x| x)], p.cl) == r[..p.cl]).then_some(r)
        });
        out.push(c.shift(t, w, &m, &bad.unwrap(), true).is_ok())
    }
    // Acc: a shift that makes the response zero, and a low part that needs too many hints
    let with = |r: V, e: V| Row { r, e, t1: vec![], pk: w.pk.clone(), salt: vec![], next: 0 };
    let inverse = ntt(&ball(p, &rep[..p.cl])).map(|v| pw(md(v) as i64, (Q - 2) as u32) as i32);
    let r = map(&sc(&inverse, &nttv(&c.zdec(&rep))), |v| md(-v));
    assert!(inf(&add(&c.zdec(&rep), &sc(&ntt(&ball(p, &rep[..p.cl])), &nttv(&r)))) == 0);
    out.push(c.shift(t, &with(r, w.e.clone()), &m, &rep, true).unwrap().is_some());
    out.push(c.shift(t, &with(w.r.clone(), map(&w.e, |v| 3 * v)), &m, &rep, true).unwrap().is_some());
    // validator: another matrix, t1 at 0 and at 1023, a standard signature above the cap
    let c2 = C::new(p, 1, "second matrix", b"main", 1, 1, false);
    let (d2, e2, pl2) = c2.acct(&mut x, 1, 1);
    let b = c2.honest(&d2, &e2, &pl2, &[1], &k, &s, 0, &mut 0);
    assert!(c2.auth(&kk(&b), &s, 0, &au(&b)));
    out.push(c.auth(&kk(&b), &s, 0, &au(&b)));
    for (end, other) in [(0, 1023), (1023, 0)] {
        let (w, g) = (0..)
            .map(|j| c.rand(t, &e[0].xh, &k, &[], j, false))
            .filter(|w| w.t1.concat().contains(&end) && !w.t1.concat().contains(&other))
            .find_map(|w| Some((c.shift(t, &w, &msg(&w), &reply(&w), true).unwrap()?, w)).map(|x| (x.1, x.0)))
            .unwrap();
        assert!(both(p, &w.pk, &msg(&w), &g));
        out.push(c.ver(&w.pk, &msg(&w), &g))
    }
    let u = std::iter::repeat_with(|| dev(&mut x))
        .find(|u| c.export(u).t.concat().iter().all(|&v| (1..=1022).contains(&p2r(v).0)))
        .unwrap();
    let ((s1, s2, key), tu) = (c.keys(&u), c.export(&u).t);
    let pk = [&c.rho[..], &pack(&map(&tu, |x| p2r(x).0), 10, |x| x)].concat();
    let g =
        stock_sign(p, &enc_sk(p, &c.rho, &key[..32], &h(&[&pk], 64), &s1, &s2, &map(&tu, |x| p2r(x).1)), &m, &[0; 32]);
    assert!(both(p, &pk, &m, &g));
    out.push(c.ver(&pk, &m, &g));
    // lengths: two short keys, a short signature, and a witness that leaves out rows of the equation
    let g = &a.rows[0].1;
    out.push(c.auth(&kk(&a), &s, 0, &[(&w.pk[..31].to_vec(), g)]));
    out.push(c.ver(&w.pk[..w.pk.len() - 1], &m, g));
    out.push(c.ver(&w.pk, &m, &g[..g.len() - 1]));
    out.push(c.rel(&w.pk, t, &w.r, &w.e[..1].to_vec()));
    // list rule and number of rows, at T = 3 and u = 5
    let (d, e, pl) = cl.acct(&mut x, 4, 2);
    let mut a = cl.honest(&d, &e, &pl, &[1, 2], &k, &s, 0, &mut 0);
    assert!(cl.rule(&kk(&a), &pl, &a));
    out.push(cl.rule(&kk(&a), &Pl { th: 2, ak: [&pl.ak[..], &pl.ak[..1]].concat() }, &a));
    for pos in [vec![1], vec![0, 2], vec![1, 6], vec![1, 2, 3, 4]] {
        let th = if pos.len() == 4 { 4 } else { 2 };
        let b = cl.honest(&d, &e, &pl, &[1, 2, 3][..th.min(3)], &k, &s, 0, &mut 0);
        out.push(cl.rule(&kk(&b), &Pl { th: th as u8, ak: pl.ak.clone() }, &Part { pos, ..b }))
    }
    for n in [0, 2] {
        let old = a.rows[n].0.r[0][0];
        a.rows[n].0.r[0][0] = if old == 0 { 1 } else { 0 };
        out.push(cl.rule(&kk(&a), &pl, &a));
        a.rows[n].0.r[0][0] = old
    }
    let (k3, tail) = (kk(&a), a.rows[2].0.pk.split_off(31));
    out.push(cl.rule(&k3, &pl, &a));
    a.rows[2].0.pk.extend(tail);
    a.rows.pop();
    out.push(cl.rule(&kk(&a), &pl, &a));
    out.push(cl.auth(&kk(&a), &s, 0, &au(&a)));
    [out.len(), out.iter().filter(|b| **b).count()]
}
pub fn all(n: usize) {
    assert!(
        hex(&{
            let mut v = vec![1, 136, 1, 0, 1, 120];
            v.extend(b"Email Signature");
            v.resize(136, 0);
            v.extend([0, 1, 2, 3]);
            X::pad(136, &[&v], 4).n(8)
        }) == "d008828e2b80ac9d"
    );
    for p in [P87, P65] {
        let c = C::std(p, 1, 1);
        println!("== set {} r [-{},{}) e [-{},{}) cap {}", p.name(), c.b, c.b, c.eb(), c.eb(), c.cap());
        let r = sum(n, |i| {
            let mut x = rng("row", i);
            let (d, e, pl) = c.acct(&mut x, 1, 1);
            let (s, k) = (x.n(32), x.n(64));
            let mut t = 0;
            let a = c.honest(&d, &e, &pl, &[1], &k, &s, 3, &mut t);
            [
                (c.rule(&kk(&a), &pl, &a) && c.auth(&kk(&a), &s, 3, &au(&a))) as usize,
                a.redraw,
                t,
                a.rows[0].0.next as usize,
            ]
        });
        println!(
            "one row: accepted {}/{} (two stock verifiers, cap, t1 range, list rule); redraws {}; trials/reply {:.2}; Rand tries/attempt {:.1}",
            r[0],
            n,
            r[1],
            r[2] as f64 / (n + r[1]) as f64,
            r[3] as f64 / (n + r[1]) as f64
        );
        let cl = C::std(p, 3, 5);
        let r = sum(n / 20, |i| {
            let mut x = rng("list", i);
            let th = 1 + (i % 3) as u8;
            let (d, e, pl) = cl.acct(&mut x, 4, th);
            let pos: Vec<u8> = [[1, 2, 4], [2, 3, 4], [1, 3, 4]][i / 3 % 3][..th as usize].to_vec();
            let (s, k) = (x.n(32), x.n(64));
            let mut a = cl.honest(&d, &e, &pl, &pos, &k, &s, 0, &mut 0);
            let kd0 = kk(&a);
            let ok = cl.rule(&kd0, &pl, &a) && cl.auth(&kd0, &s, 0, &au(&a));
            let mut b = 0;
            {
                let mut u = au(&a);
                u.swap(0, 1);
                let k2 = kt(&u.iter().map(|x| x.0).collect::<Vec<_>>());
                b += cl.auth(&k2, &s, 0, &u) as usize + cl.auth(&kd0, &s, 0, &u) as usize
            }
            b += cl.auth(&kd0, &s, 1, &au(&a)) as usize;
            b += C::std(p, 3, 6).auth(&kd0, &s, 0, &au(&a)) as usize;
            b += C::new(p, 1, "shared matrix", b"test", 3, 5, false).auth(&kd0, &s, 0, &au(&a)) as usize;
            for t in [0, th + 1] {
                let mut l = pl.clone();
                l.th = t;
                a.pos.push(5);
                b += cl.rule(&kd0, &l, &a) as usize;
                a.pos.pop();
            }
            let mut l = pl.clone();
            l.th = 2;
            let tw = cl.honest(&d, &e, &l, &[2, 2], &k, &s, 0, &mut 0);
            b += cl.rule(&kk(&tw), &l, &tw) as usize;
            [ok as usize, b]
        });
        println!(
            "list form T=3,u=5,th=1..3: accepted {}/{}; negatives (swap x2, part, class, net, th=0, th+1 via filler, one key twice) {} cases, accepted {}",
            r[0],
            n / 20,
            8 * (n / 20),
            r[1]
        );
        // host rollback: interrupted in a session (refusal), lost reply, garbled reply
        for bad in [true, false] {
            let r = sum(n / 20, |i| {
                let mut x = rng("rollback", i);
                let th = 1 + (i % 2) as u8;
                let (d, e, pl) = cl.acct(&mut x, 2, th);
                let pos: Vec<u8> = (1..=th).collect();
                let (s, k) = (x.n(32), x.n(64));
                let real: Vec<_> = pos.iter().map(|&p| (p, e[p as usize - 1].clone())).collect();
                let mut ss: Vec<_> = d.iter().map(|d| cl.press(d, &s, &[0])).collect();
                let a = cl
                    .build(&pl, &real, &k, &s, 0, bad, &mut |n, q| {
                        cl.sign(&mut ss[n as usize - 1], q, &[]).map(|x| x.0)
                    })
                    .unwrap();
                let b = cl
                    .build(&pl, &real, &k, &s, 0, bad, &mut |n, q| {
                        let r = cl.sign(&mut ss[n as usize - 1], q, &[]).map(|x| x.0);
                        if r.is_none() {
                            ss[n as usize - 1].seen.clear()
                        }
                        r
                    })
                    .unwrap();
                let mut o = [(au(&a) != au(&b)) as usize, 0, 0, 0];
                for m in 1..3 {
                    let mut first = [true; 3];
                    let g = cl
                        .build(&pl, &real, &k, &s, 0, bad, &mut |n, q| {
                            let mut r = cl.sign(&mut cl.press(&d[n as usize - 1], &s, &[0]), q, &[])?.0;
                            if std::mem::take(&mut first[n as usize]) {
                                if m == 1 {
                                    return None;
                                }
                                let j = x.below(8 * r.len() as u32) as usize;
                                r[j / 8] ^= 1 << (j % 8)
                            }
                            Some(r)
                        })
                        .unwrap();
                    o[m] = (au(&a) != au(&g)) as usize;
                    if m == 2 {
                        o[3] = !cl.auth(&kk(&g), &s, 0, &au(&g)) as usize
                    }
                }
                o
            });
            println!(
                "{}: au differs after refusal {} / loss {} / garbled reply {} (invalid au {}) of {}",
                if bad { "faulty host (control)" } else { "host" },
                r[0],
                r[1],
                r[2],
                r[3],
                n / 20
            )
        }
        for weak in [true, false] {
            let (a, b) = (
                C::new(p, 1, "shared matrix", b"main", 1, 1, weak),
                C::new(p, 0, "shared matrix", b"main", 1, 1, weak),
            );
            let k = sum(n / 10, |i| {
                let mut x = rng("width", i);
                let d = dev(&mut x);
                let (q, s) = (rq(&mut x, d.ver), x.n(32));
                let (u, v) = (
                    a.sign(&mut a.press(&d, &s, &[0]), &q, &[]).unwrap().0,
                    b.sign(&mut b.press(&d, &s, &[0]), &q, &[]).unwrap().0,
                );
                [(inf(&zip(&a.zdec(&u), &b.zdec(&v), |a, b| 2 * a - b)) < 2000) as usize]
            });
            println!(
                "two widths, pid {}: aligned pairs {}/{}",
                if weak { "unbound (control)" } else { "bound" },
                k[0],
                n / 10
            )
        }
        let k = sum(n / 10, |i| {
            let mut x = rng("build", i);
            let d = dev(&mut x);
            let (q, s) = (rq(&mut x, d.ver), x.n(32));
            let u = c.zdec(&c.sign(&mut c.press(&d, &s, &[0]), &q, &[]).unwrap().0);
            let mut o = 0;
            for j in 0..4 {
                let mut e = d.clone();
                match j {
                    0 => e.ver = [2, 0],
                    1 => e.ver = [1, 1],
                    2 => e.id[0] = 2,
                    _ => e.id[4] = 1,
                }
                let mut q = q.clone();
                q[163..].copy_from_slice(&e.ver);
                let z = [0; 64];
                let v = c.sign(&mut c.press(&e, &s, &[0]), &q, if j == 1 { &z } else { &[] }).unwrap().0;
                o += (inf(&sub(&u, &c.zdec(&v))) < 2000) as usize
            }
            [o]
        });
        println!("other ver, mode (stuck TRNG), purpose, index: aligned {}/{}", k[0], 4 * (n / 10));
        for weak in [true, false] {
            let (a, b) = (
                C::new(p, 1, "shared matrix", b"main", 1, 1, weak),
                C::new(p, 1, "second matrix", b"main", 1, 1, weak),
            );
            let k = sum(50, |i| {
                let d = dev(&mut rng("matrix", i));
                [(inf(&solve(&a, &b, &a.export(&d).t, &b.export(&d).t)) <= p.eta) as usize]
            });
            println!("two matrices, pid {}: s1 recovered {}/50", if weak { "unbound (control)" } else { "bound" }, k[0])
        }
        for weak in [true, false] {
            let k = sum(200, |i| {
                let mut x = rng("quorum", i);
                let (_, e, pl) = cl.acct(&mut x, 3, 2);
                let (s, k) = (x.n(32), x.n(64));
                let v = [1, 0];
                let f = |j: usize, l: &[(u8, [u8; 2])], n, fl| {
                    cl.rand(&e[j].t, &e[0].xh, &k, &cl.inp(&pl, l, &s, 0, n, weak), 0, fl)
                };
                let (u, w) = (f(1, &[(1, v), (2, v)], 2, false), f(2, &[(1, v), (3, v)], 2, false));
                let a = f(0, &[(1, v), (2, v)], 1, true).pk;
                [
                    (inf(&sub(&zip(&u.t1, &w.t1, |a, b| cen((a - b) << 13)), &sub(&e[1].t, &e[2].t))) <= 8192) as usize,
                    (a == f(0, &[(1, v), (3, v)], 1, true).pk) as usize,
                    (a == f(0, &[(1, v), (2, [2, 0])], 1, true).pk) as usize,
                ]
            });
            println!(
                "In {}: quorum change shows tB-tC {}/200, repeats row 1 {}/200; ver change repeats row 1 {}/200",
                if weak { "without places, keys, vers (control)" } else { "full" },
                k[0],
                k[1],
                k[2]
            )
        }
        let r = sum(n / 20, |i| {
            let mut x = rng("negative", i);
            let (d, e, pl) = c.acct(&mut x, 1, 1);
            let d2 = dev(&mut x);
            let e2 = c.export(&d2);
            let (s, k) = (x.n(32), x.n(64));
            let mut a = c.honest(&d, &e, &pl, &[1], &k, &s, 0, &mut 0);
            let k0 = kk(&a);
            let q = c.req(&a.rows[0].0, 0, 1, [1, 0]);
            let m = mk(&c.dom, &s, 0, 1, &kd(&a.rows[0].0.pk));
            let mut b = 0;
            let one = |d: &Dev, q: &[u8], t: &[u8]| c.sign(&mut c.press(d, &s, &[0]), q, t);
            b += one(&d[0], &q[..164], &[]).is_some() as usize;
            for j in [0, 98, 163, 164] {
                let mut q = q.clone();
                q[j] ^= 1;
                b += one(&d[0], &q, &[]).is_some() as usize
            }
            b += one(&d[0], &q, &[0; 64]).is_some() as usize;
            b += c.sign(&mut cl.press(&d[0], &s, &[0]), &q, &[]).is_some() as usize;
            let mut se = c.press(&d[0], &s, &[0]);
            assert!(c.sign(&mut se, &q, &[]).is_some());
            b += c.sign(&mut se, &q, &[]).is_some() as usize;
            for j in 1..5 {
                let mut q = q.clone();
                q[100] ^= j;
                let r = c.sign(&mut se, &q, &[]).is_some();
                if j < 4 { assert!(r) } else { b += r as usize }
            }
            let at = one(&d[0], &q, &[]).unwrap().1;
            b += c.pass(&se, &q, &[], at - 1).is_some() as usize;
            for j in [10, 70] {
                let mut q = q.clone();
                q[j] ^= 1;
                let r = one(&d[0], &q, &[]).unwrap().0;
                b += c.shift(&e[0].t, &a.rows[0].0, &m, &r, true).is_ok() as usize;
                if let Ok(Some(g)) = c.shift(&e[0].t, &a.rows[0].0, &m, &r, false) {
                    b += c.ver(&a.rows[0].0.pk, &m, &g) as usize
                }
            }
            b += c.shift(&e[0].t, &a.rows[0].0, &m, &one(&d2, &q, &[]).unwrap().0, true).is_ok() as usize;
            let mut s2 = s.clone();
            s2[5] ^= 1;
            b += c.auth(&k0, &s2, 0, &au(&a)) as usize;
            let mut k1 = k0.clone();
            k1[0] ^= 1;
            b += c.auth(&k1, &s, 0, &au(&a)) as usize + c.rule(&k1, &pl, &a) as usize;
            {
                let w = &a.rows[0].0;
                for v in [c.b, -c.b - 1] {
                    let mut r = w.r.clone();
                    r[0][0] = v;
                    let t = sub(&zip(&w.t1, &w.e, |a, b| (a << 13) + b), &mv(&c.a, &nttv(&r)));
                    b += c.rel(&w.pk, &t, &r, &w.e) as usize
                }
                for v in [c.eb(), -c.eb() - 1] {
                    let mut ee = w.e.clone();
                    let mut t = e[0].t.clone();
                    t[0][0] += v - ee[0][0];
                    ee[0][0] = v;
                    b += c.rel(&w.pk, &t, &w.r, &ee) as usize
                }
            }
            a.rows[0].2.kappa[0] ^= 1;
            b += c.rule(&k0, &pl, &a) as usize;
            a.rows[0].2 = e2;
            b += c.rule(&k0, &pl, &a) as usize;
            let (s1, s2, k) = c.keys(&d[0]);
            let pk = [&c.rho[..], &pack(&map(&e[0].t, |x| p2r(x).0), 10, |x| x)].concat();
            let g = stock_sign(
                p,
                &enc_sk(p, &c.rho, &k[..32], &h(&[&pk], 64), &s1, &s2, &map(&e[0].t, |x| p2r(x).1)),
                &m,
                &[0; 32],
            );
            assert!(both(p, &pk, &m, &g));
            b += (inf(&dec_sig(p, &g).1) <= c.cap()) as usize;
            [b]
        });
        println!("negatives: {} cases, accepted {}", 25 * (n / 20), r[0]);
        let r = sum(n / 400, |i| single(&c, &cl, i));
        println!("one check broken at a time: {} cases, accepted {}", r[0], r[1]);
        // one salt bit of the first request is flipped on the way to the device; the echo is keyed by the exported host
        // secret
        for echo in [false, true] {
            let r = sum(500, |i| {
                let mut x = rng("echo", i);
                let (d, e, pl) = c.acct(&mut x, 1, 1);
                let (s, k) = (x.n(32), x.n(64));
                let a = c.honest(&d, &e, &pl, &[1], &k, &s, 0, &mut 0);
                let mut first = true;
                let b = c
                    .build(&pl, &[(1, e[0].clone())], &k, &s, 0, false, &mut |_, q| {
                        let mut u = q.to_vec();
                        if std::mem::take(&mut first) {
                            u[99 + i / 8] ^= 1 << (i % 8)
                        }
                        let r = c.sign(&mut c.press(&d[0], &s, &[0]), &u, &[])?.0;
                        let t = |q: &[u8]| h2("echo", &[&e[0].xh, q, &r[..p.cl]], 16);
                        if echo && t(&u) != t(q) { None } else { Some(r) }
                    })
                    .unwrap();
                assert!(c.auth(&kk(&b), &s, 0, &au(&b)));
                [(a.rows[0].0.pk == b.rows[0].0.pk && a.rows[0].1 != b.rows[0].1) as usize]
            });
            println!(
                "flipped salt bit, {}: two signatures under one rk {}/500",
                if echo { "echo" } else { "no echo (control)" },
                r[0]
            )
        }
    }
}
/// Median times in microseconds: one try of Rand, Shift with the reply check, each verifier from key bytes.
pub fn time(n: usize) {
    for p in [P87, P65] {
        let c = C::std(p, 1, 1);
        let mut t = vec![vec![]; 4];
        for i in 0..n {
            let mut x = rng("time", i);
            let (d, e, pl) = c.acct(&mut x, 1, 1);
            let (s, k) = (x.n(32), x.n(64));
            let a = c.honest(&d, &e, &pl, &[1], &k, &s, 0, &mut 0);
            let (w, g, _) = &a.rows[0];
            let (ip, m) = (c.inp(&pl, &[(1, [1, 0])], &s, 0, 1, false), mk(&c.dom, &s, 0, 1, &kd(&w.pk)));
            let r = c.sign(&mut c.press(&d[0], &s, &[0]), &c.req(w, 0, 1, [1, 0]), &[]).unwrap().0;
            for j in 0..4 {
                let z = std::time::Instant::now();
                let m = match j {
                    0 => c.rand(&e[0].t, &e[0].xh, &k, &ip, 0, true).next,
                    1 => c.shift(&e[0].t, w, &m, &r, true).unwrap().is_some() as u32,
                    _ => verify(p, j - 2, &w.pk, &m, g) as u32,
                };
                t[j].push(z.elapsed().as_secs_f64() * 1e6 / m as f64)
            }
        }
        let t: Vec<_> = t
            .iter_mut()
            .map(|v| {
                v.sort_by(f64::total_cmp);
                v[n / 2].round()
            })
            .collect();
        println!("set {}: try {}, shift {}, verify {} and {}", p.name(), t[0], t[1], t[2], t[3])
    }
}
/// Ties the rounding functions to the unmodified signer, and prints a checksum of their values on all residues for the
/// Lean definitions.
pub fn rounding(n: usize) {
    let use_hint = |h: bool, v: i32| {
        let (r1, r0) = dec(v);
        if !h {
            r1
        } else if r0 > 0 {
            (r1 + 1) % 16
        } else {
            (r1 + 15) % 16
        }
    };
    for p in [P87, P65] {
        let c = C::std(p, 1, 1);
        let ok = sum(n, |i| {
            let mut x = rng("rounding", i);
            let d = dev(&mut x);
            let ((s1, s2, k), t, m) = (c.keys(&d), c.export(&d).t, x.n(48));
            let t1 = map(&t, |v| p2r(v).0);
            let pk = [&c.rho[..], &pack(&t1, 10, |v| v)].concat();
            let tr = h(&[&pk], 64);
            let g = stock_sign(p, &enc_sk(p, &c.rho, &k[..32], &tr, &s1, &s2, &map(&t, |v| p2r(v).1)), &m, &[0; 32]);
            let (ct, z) = dec_sig(p, &g);
            let mut w = sub(&mv(&c.a, &nttv(&z)), &sc(&ntt(&ball(p, ct)), &nttv(&map(&t1, |v| v << 13))));
            let y = &g[p.cl + 640 * p.l..];
            for i in 0..p.k {
                let set = &y[if i == 0 { 0 } else { y[p.om + i - 1] as usize }..y[p.om + i] as usize];
                for j in 0..256 {
                    w[i][j] = use_hint(set.contains(&(j as u8)), w[i][j]);
                }
            }
            [(h(&[&h(&[&tr, &[0, 0], &m], 64), &pack(&w, 4, |v| v)], p.cl) == ct) as usize]
        });
        println!("set {}: signatures of the unmodified signer that our rounding verifies {}/{}", p.name(), ok[0], n);
    }
    let step = |s: i64, v: i32| (s * 1000003 + v as i64).rem_euclid((1 << 31) - 1);
    let s =
        (0..Q).fold(0, |s, v| [dec(v).0, dec(v).1, use_hint(true, v), p2r(v).0, p2r(v).1].into_iter().fold(s, step));
    println!("checksum over all residues {s}");
}
