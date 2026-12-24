//! AuthSign, alone or with AuthWalk (id sg). The signature check is a parameter.
use crate::gadgets::*;
#[derive(Clone, Default)]
pub struct Link {
    pub kind: u64,
    pub below: Dg,
    pub x: Dg,
    pub beta: Dg,
}
/// p1 = place + 1; links are listed from the top of c; uw: the upgrade word of the key leaf
#[derive(Clone, Default)]
pub struct Sw {
    pub on: u64,
    pub h: Hd,
    pub t: u64,
    pub hv: Dg,
    pub m: Dg,
    pub c: Dg,
    pub p1: u64,
    pub left: u64,
    pub key: Dg,
    pub uw: Dg,
    pub up: Up,
    pub sig: Vec<u64>,
    pub links: Vec<Link>,
    pub l: Vec<Dg>,
    pub y: Vec<Dg>,
    /** the release's t */
    pub tx: Dg,
}
pub type Vf<'a> = &'a dyn Fn(&mut Cx, &[Kv], &Dv);
pub fn c0() -> Dg {
    hx("c0", &[&Z])
}
pub fn h2(c: &mut Cx, b: &Kv, t: [S; 2], a: &[A]) -> (Vec<Kv>, Dv) {
    let k: Vec<Kv> = (0..4).map(|i| c.ck(cv(t[0])[i]).xor(&b.scale(cv(t[0])[i] ^ cv(t[1])[i]))).collect();
    let (l, mut it) = (c.ck(lf(0, 8)), ins(a).into_iter());
    let r =
        c.compress(&Kv::default(), &l, &std::array::from_fn(|j| if j < 4 { In::Wire(&k[j]) } else { it.next().unwrap() }), None);
    (r.0[4..].to_vec(), r.1)
}
#[track_caller]
fn zero(c: &mut Cx, x: &Kv) {
    c.same(x, &Kv::default())
}
/// policy, leaf, path, message, signature: (avk, m, c, t, place')
pub fn signed(c: &mut Cx, alg: u64, w: &Sw, vf: Vf) -> (Dv, Vec<Kv>, Vec<Kv>, Kv, Kv) {
    let (q, mut x) = hi(c, "kl", &[N(&w.key), N(&w.uw)]);
    let (k, mut pl) = (c.cd(&cv("kn")), Kv::default());
    for i in 0..4 {
        let s = w.up.get(i).copied().unwrap_or_default();
        let b = c.flag(s.0 == 1);
        pl.acc(&b.scale(1 << i));
        x = c.node(&Kv::default(), lf(0, 8), &k, &x, &b, &s.1)
    }
    let a = [c.ck(alg)];
    let (p, avk) = hi(c, "pol", &[W(&a), N(&[w.t]), A::Z(2), W(&x), N(&w.hv)]);
    let (o, s) = (c.ck(1), c.ck(16));
    let u = gt(c, &o, &p[1]);
    zero(c, &u);
    let u = gt(c, &p[1], &s);
    zero(c, &u);
    let (mc, msg) = hi(c, "msg", &[N(&w.m), N(&w.c), W(&avk)]);
    vf(c, &q[..4], &msg);
    (avk, mc[..4].to_vec(), mc[4..8].to_vec(), p[1].clone(), pl)
}
/// pops the live links down to c_0: (bit: any link, their roots or 0)
pub fn walk(c: &mut Cx, n: usize, avk: &Dv, m: &[Kv], top: &[Kv], w: &Sw) -> (Kv, Vec<Kv>) {
    let u = unary(c, n + 1, w.links.len().min(n));
    let (h, e, mut cur, mut o) = (hot(&u), c.cd(&c0()), top.to_vec(), vec![]);
    for i in 0..n {
        let y = w.links.get(i).cloned().unwrap_or_default();
        let (live, b) = (not(c, &u[i]), c.flag(y.kind == 1));
        let au = hi(c, "ak", &[W(avk), N(&y.beta)]).1;
        let x = h2(c, &b, ["rk", "fcw"], &[N(&y.x), W(&au)]).1;
        let (q, up) = hi(c, "c", &[N(&y.below), W(&iw(&[&b])), W(&x)]);
        tie(c, &live, &up, &cur);
        cur = q[..4].to_vec();
        tie(c, &h[i + 1], &cur, &e);
        let r = h2(c, &b, ["au", "af"], &[W(&x), W(m)]).1;
        o.extend(gate(c, &live, &r))
    }
    (not(c, &u[0]), o)
}
pub fn one_(c: &mut Cx, kind: u64, a: &[A]) -> (Vec<Kv>, Dv) {
    let (v, x) = hi(c, "ch", a);
    let k = iw(&[&c.ck(kind)]);
    (v, hi(c, "list", &[W(&k), W(&x)]).1)
}
pub fn sg(c: &mut Cx, k: &Dv, alg: u64, n: usize, w: &Sw, vf: Vf) -> Dv {
    assert!(n <= CH);
    let (eps, z, o1) = (c.cd(&name(ACT, &[])), zk(4), c.ck(1));
    let (a, s, ct, o0) = {
        let on = c.word((w.on == 1) as u64);
        c.must(on.f(), on.f(), on.f());
        let (q, h) = hi(c, "hd", &[N(&w.h)]);
        let (ty, off) = (c.ck(AUTHS), not(c, &on));
        tie(c, &on, &[&h[..], &q[..1]].concat(), &[&k[..], &[ty]].concat());
        tie(c, &off, &[&q[12..20], k].concat(), &[&eps[..], &z, &z].concat());
        (q[12..16].to_vec(), q[16..20].to_vec(), on, q[20..].to_vec())
    };
    let (avk, m, top, t, pl) = signed(c, alg, w, vf);
    let (nc, o) = (not(c, &ct), hi(c, "on", &[W(&avk), W(&m)]).1);
    tie(c, &ct, &o, &o0);
    let (q, h) = hi(c, "as", &[W(&avk), W(&m), W(&top), N(&[w.p1, w.left]), A::Z(2)]);
    tie(c, &ct, &h, &s);
    tie(c, &nc, &[&s[..], &q[12..14]].concat(), &[&z[..], &[z[0].clone(), t]].concat());
    let u = gt(c, &o1, &q[13]);
    zero(c, &u);
    let u = gt(c, &q[12], &pl);
    zero(c, &u);
    let (p, l) = (add(c, &pl, &o1), sub(c, &q[13], &o1));
    let st = hi(c, "as", &[W(&avk), W(&m), W(&top), W(&iw(&[&p, &l]))]).1;
    let (wk, r) = walk(c, n, &avk, &m, &top, w);
    tie(c, &wk, &[&a[..], &[l]].concat(), &[&eps[..], &z[..1]].concat());
    let y = one_(c, ACT, &[W(&r), A::Z(4 * (CH - n))]).1;
    let (a, nk) = (crate::base::sel(c, &wk, &a, &y), not(c, &wk));
    let s = gate(c, &nk, &st);
    let ty = iw(&[&c.ck(AUTHS)]);
    hi(c, "hd", &[W(&ty), A::Z(8), W(&a), W(&s), W(&o)]).1
}
/// native: an account of the given key digests and an empty approval; the witness for key i lacks only child, state and signature
pub struct Acct {
    pub t: u64,
    pub keys: Vec<Dg>,
    pub tr: Vec<Vec<Dg>>,
    pub avk: Dg,
    pub m: Dg,
}
impl Acct {
    pub fn new(alg: u64, t: u64, keys: Vec<Dg>, g: &mut Rng) -> Acct {
        let mut tr: Vec<Vec<Dg>> = vec![(0..16).map(|i| keys.get(i).map_or(Z, |k| hx("kl", &[k, &nw(9)]))).collect()];
        for h in 0..4 {
            let y = tr[h].chunks(2).map(|p| hx("kn", &[&p[0], &p[1]])).collect();
            tr.push(y)
        }
        let avk = hx("pol", &[&[alg, t, 0, 0], &tr[4][0], &nw(5)]);
        Acct { t, keys, tr, avk, m: g.dg() }
    }
    pub fn msg(&self) -> Dg {
        hx("msg", &[&self.m, &c0(), &self.avk])
    }
    pub fn wit(&self, i: usize) -> Sw {
        Sw {
            h: hd(AUTHS, [0; 3], [Z, Z, name(ACT, &[]), Z, Z]),
            t: self.t,
            left: self.t,
            hv: nw(5),
            m: self.m,
            c: c0(),
            key: self.keys[i],
            uw: nw(9),
            up: (0..4).map(|h| ((i >> h & 1) as u64, self.tr[h][i >> h ^ 1])).collect(),
            ..Default::default()
        }
    }
}
