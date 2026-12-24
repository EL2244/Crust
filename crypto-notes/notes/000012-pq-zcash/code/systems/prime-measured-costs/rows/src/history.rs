//! Read and Sync on gap paths; the release step; the validators' trees (native).
use crate::{auth::*, gadgets::*};
fn up(c: &mut Cx, t: S, x: &[Kv], p: &[(u64, Dg)], n: usize) -> (Vec<Vec<Kv>>, Vec<Kv>) {
    let (k, mut o, mut v) = (c.cd(&cv(t)), vec![x.to_vec()], vec![]);
    for i in 0..n {
        let s = p.get(i).copied().unwrap_or_default();
        let b = c.flag(s.0 == 1);
        let y = c.node(&Kv::default(), lf(0, 8), &k, &dv(&o[i]), &b, &s.1);
        o.push(y.to_vec());
        v.push(b)
    }
    (o, v)
}
#[track_caller]
fn at(c: &mut Cx, i: usize, it: &[Vec<Kv>]) -> (Vec<Kv>, Kv) {
    let h = hot(&unary(c, it.len(), i.min(it.len() - 1)));
    (pick(c, &h, it), num(&h))
}
#[track_caller]
fn sel(c: &mut Cx, b: &Kv, x: &[Kv], y: &[Kv]) -> Vec<Kv> {
    let g = gate(c, b, &xor(x, y));
    xor(x, &g)
}
/** g = 1 needs x != y */
#[track_caller]
fn ne(c: &mut Cx, g: &Kv, x: &[Kv], y: &Dg) {
    let (y, o) = (c.cd(y), c.cf(F::ONE));
    let t = nz(c, &xor(x, &y));
    c.must(g.f(), &t.add(&o), &Fv::default())
}
#[track_caller]
fn le(c: &mut Cx, g: &Kv, x: &Kv, y: &Kv) {
    let t = gt(c, x, y);
    tie(c, g, &[t], &zk(1))
}
#[track_caller]
fn lec(c: &mut Cx, x: &Kv, y: u64) {
    let (y, z) = (c.ck(y), Kv::default());
    let t = gt(c, x, &y);
    c.same(&t, &z)
}
/** the target t: H_zb(T) for the span root T = ch[2], or (kind 1) the free word ch[1]; gives (0, t, H_zb(T) + t, T) */
pub fn anchor(c: &mut Cx, w: &Mem) -> (Vec<Kv>, Dv) {
    let mut v = w.ch.concat();
    v.resize(12, 0);
    let r = hi(c, "zb", &[N(&v[8..])]);
    let t = c.digest(&if w.kind == 1 { v[4..8].try_into().unwrap() } else { val(&r.1) });
    ([zk(4), t.to_vec(), xor(&r.1, &t), r.0].concat(), t)
}
/** g = 1 needs a under the span */
#[track_caller]
pub fn under(c: &mut Cx, g: &Kv, a: &[Kv], q: &[Kv], p: &Up) {
    let r = up(c, "ys", a, p, DS).0;
    tie(c, g, &[zk(4), r[DS].clone()].concat(), &q[8..]);
    not_empty(c, g, a)
}
fn not_empty(c: &mut Cx, g: &Kv, a: &[Kv]) {
    ne(c, g, a, &empty())
}
/// leaf (z, z') and its path in the file of e; lo; x (served reads)
#[derive(Clone)]
pub struct Gap {
    pub z: [Dg; 2],
    pub up: Up,
    pub lo: Dg,
    pub e: u64,
    pub x: Dg,
    /** the epoch's last position */
    pub fin: Dg,
}
impl Default for Gap {
    fn default() -> Gap {
        Gap { z: [Z, [!0; 4]], up: vec![], lo: Z, e: 0, x: nw(1), fin: Z }
    }
}
fn leaf(c: &mut Cx, y: &Gap) -> (Vec<Kv>, Vec<Kv>) {
    let (q, h) = hi(c, "yl", &[N(&y.z.concat())]);
    let o = up(c, "yf", &h, &y.up, FD).0;
    (q, at(c, y.up.len(), &o).0)
}
/// 1..n epochs in a row, idle slots repeat the last; x = nf(mk, e), or (dual, own = 0) a free word chained on s. Gives (lo, e, root) of the first; (hi, e + 1, s) of the last
fn reads(c: &mut Cx, n: usize, dual: Option<(&Kv, &[Kv])>, mk: &Dv, g: &[Gap]) -> (Vec<Kv>, Vec<Kv>) {
    let (u, one, d, mut o, mut first) =
        (unary(c, n, g.len().clamp(1, n) - 1), c.ck(1), Gap::default(), Vec::<Vec<Kv>>::new(), vec![]);
    for i in 0..n {
        let y = g.get(i).or(g.last()).unwrap_or(&d);
        let (q, r) = leaf(c, y);
        let (t, h) = {
            let (t, h) = hi(c, "ez", &[N(&y.fin), N(&[y.e]), A::Z(3), W(&r), N(&y.lo)]);
            ([&t[12..], &t[4..12]].concat(), h)
        };
        let e1 = add(c, &t[4], &one);
        let h = hi(c, "ep", &[W(&h), W(&iw(&[&e1]))]).1;
        if i > 0 {
            let lv = not(c, &u[i - 1]);
            tie(c, &lv, &t[..5], &o[i - 1][..5])
        }
        let (x, s) = match dual {
            None => (hi(c, "nf", &[W(mk), W(&t[4..8])]).1.to_vec(), vec![]),
            Some((own, s0)) => {
                let s = if i == 0 { s0 } else { &o[i - 1][5..] };
                let (a, b) = (place(), place()); // the input of nf, of sq
                let v = if own.v() == 1 {
                    lies_at(a, &[val(mk), nw(y.e)].concat())
                } else {
                    [lies_at(b, &vals(&s[..4])), y.x.to_vec()].concat()
                };
                let (m, f) = h2(c, own, ["sq", "nf"], &[N(&v)]);
                let k = not(c, own);
                tie_at(a, c, own, &m, &[&mk[..], &t[4..8]].concat());
                tie_at(b, c, &k, &m[..4], s);
                (sel(c, own, &m[4..], &f), f.to_vec())
            }
        };
        let g = [c.less(&q[..4], &x), c.less(&x, &q[4..])];
        c.same(&g[0], &one);
        c.same(&g[1], &one);
        o.push([&h[..], &[e1], &s].concat());
        if i == 0 {
            first = t
        }
    }
    let t = pick(c, &hot(&u), &o);
    lec(c, &first[4], ELAST - 1);
    lec(c, &t[4], ELAST);
    (first, t)
}
/** d = ak, nk, rcm, psi; value v: (cm, mk) */
fn note(c: &mut Cx, d: &[Dg], v: u64) -> (Dv, Dv) {
    let (q, pk) = hi(c, "pk", &[N(&d[0]), N(&d[1])]);
    let (t, cm) = hi(c, "cm", &[N(&d[2]), W(&pk), N(&[v]), A::Z(3), N(&d[3])]);
    let (mk, o) = (hi(c, "mk", &[W(&t[..4]), W(&q[4..]), W(&cm)]).1, c.ck(1));
    lec(c, &t[8], MAXV);
    ne(c, &o, &cm, &Z);
    (cm, mk)
}
/** g = 1 needs cm in the file that the first read opened */
#[track_caller]
fn birth(c: &mut Cx, g: &Kv, cm: &Dv, f: &[Kv], y: &Gap) {
    let (q, r) = leaf(c, y);
    tie(c, g, &[&q[..4], &r].concat(), &[&cm[..], &f[8..]].concat())
}
#[derive(Clone, Default)]
pub struct Gw {
    pub on: u64,
    pub own: u64,
    pub h: Hd,
    pub d: [Dg; 4],
    pub v: u64,
    pub b: Gap,
    pub g: Vec<Gap>,
}
/// Sync (own): birth or a child Live, then n epochs -> Live. Read (own = 0): nothing or a child Seg, then n epochs -> Seg
pub fn sync(c: &mut Cx, n: usize, kid: Option<&Dv>, w: &Gw) -> Dv {
    let z = zk(4);
    let (on, own) = (if kid.is_some() { c.flag(w.on == 1) } else { Kv::default() }, c.flag(w.own == 1));
    let (off, srv) = (not(c, &on), not(c, &own));
    let ty = c.ck(SEG).xor(&own.scale(SEG ^ LIVE));
    let l = if let Some(k) = kid {
        let (l, h) = hi(c, "hd", &[W(&[ty.clone()]), N(&w.h[1..])]);
        tie(c, &on, &h, k);
        tie(c, &off, k, &z);
        l
    } else {
        zk(24)
    };
    let (cm, mk) = note(c, &w.d, w.v);
    let at = place(); // the epoch under s0
    let s0 = {
        let (q, s) = hi(c, "s0", &[N(&[lie_at(at, w.g.first().map_or(0, |y| y.e))]), A::Z(3)]);
        (q, sel(c, &on, &s, &l[12..16]))
    };
    let (f, t) = reads(c, n, Some((&own, &s0.1)), &mk, &w.g);
    let g = c.mulk(&on, &own);
    tie(c, &on, &f[..4], &l[8..12]);
    tie(c, &g, &[&cm[..], &f[4..5]].concat(), &[&l[12..16], &l[1..2]].concat());
    birth(c, &g.xor(&own), &cm, &f, &w.b);
    here_at(at, c, |c| c.eqk(&s0.0[0], &f[4]));
    tie(c, &g.xor(&on), &f[4..5], &l[2..3]);
    let a = sel(c, &on, &f[..5], &[&l[4..8], &l[1..2]].concat());
    let v = sel(c, &srv, &[&t[4..5], &z[..1], &z, &cm].concat(), &[&a[4..], &t[4..5], &a[..4], &t[5..]].concat());
    hi(c, "hd", &[W(&iw(&[&ty, &v[0], &v[1]])), W(&v[2..6]), W(&t[..4]), W(&v[6..]), A::Z(8)]).1
}
/// md 0 [Bun] Sign, Walk, Join, Close; 1 [Bun] Close; 2 [Stamp] keep one word; pay, then as 0, on 3 no child, 4 [Auths] (last signer), 5 [Act], 6 [Live]; 7..12 pass a Stamp, Bun, Act, Auths, Range, Seg. lift 0 none, 1 path, 2 equal, 3 no child anchor. inp 0 idle, 1 new, 2 output, 3 birth + reads, 4 child, 5 child + reads; d28.. = pk, rcm, au, n8.. = w, fee, vBal, e, emax, feemax; a the anchor; old[i]: reads of an input that is not new
#[derive(Clone, Default)]
pub struct Rl {
    pub md: usize,
    pub s: Sw,
    pub m: Mem,
    pub a: Mem,
    pub lift: usize,
    pub inp: [usize; 4],
    pub d: Vec<Dg>,
    pub n: Vec<u64>,
    pub new: [Mem; 4],
    pub old: [Gw; 4],
}
/** a word and the list that holds it */
fn mem(c: &mut Cx, kind: u64, m: &Mem) -> (Vec<Kv>, Dv) {
    let mut v = m.ch.concat();
    v.resize(4 * CH, 0);
    let (t, h) = hi(c, "ch", &[N(&v)]);
    let x = at(c, m.at, &t.chunks(4).map(|x| x.to_vec()).collect::<Vec<_>>()).0;
    let o = up(c, "nd", &h, &m.up, DL).0;
    let (r, d) = at(c, m.up.len(), &o);
    let q = iw(&[&c.ck(kind), &d]);
    (x, hi(c, "list", &[W(&q), W(&r)]).1)
}
fn list2(c: &mut Cx, l: &[Dg]) -> (Vec<Kv>, Dv) {
    let mut v = l.concat();
    v.resize(8 * CH, 0);
    let (a, b) = (hi(c, "ch", &[N(&v[..4 * CH])]), hi(c, "ch", &[N(&v[4 * CH..8 * CH])]));
    let (h, d, e) = (hi(c, "nd", &[W(&a.1), W(&b.1)]).1, c.flag(l.len() > CH), c.cd(&em(0)));
    let f = not(c, &d);
    tie(c, &f, &b.1, &e);
    let (r, k) = (sel(c, &d, &a.1, &h), iw(&[&c.ck(ACT), &d]));
    ([a.0, b.0].concat(), hi(c, "list", &[W(&k), W(&r)]).1)
}
fn root(c: &mut Cx, rk: &[Kv], p: &Dv, q: &Dv) -> Dv {
    let (b, o) = (c.flag(bytes(&val(p)) > bytes(&val(q))), c.ck(1));
    ne(c, &o, p, &Z);
    ne(c, &o, q, &Z);
    let g = gate(c, &b, &xor(p, q));
    hi(c, "dg", &[W(rk), W(&xor(p, &g)), W(&xor(q, &g))]).1
}
/** four slots and the fee under the target q; all idle unless g = 1; act, sp: the child l is an Act, a Live. A slot: d = ak | au, nk, rcm, pk, psi, position before, theta; n = v, e0; the first two slots can read */
fn pay(c: &mut Cx, nr: usize, g: &Kv, act: &Kv, sp: &Kv, l: &[Kv], q: &[Kv], w: &Rl) -> Vec<Kv> {
    let (mut d, mut n) = (w.d.clone(), w.n.clone());
    d.resize(31, Z);
    n.resize(14, 0);
    let (one, mx, tx) = (c.ck(1), c.ck(MAXV), c.digest(&w.s.tx).to_vec());
    let (mut ds, mut s, mut so, ng, kd) = (vec![], mx.clone(), Kv::default(), not(c, g), [&l[8..12], &l[1..2]].concat());
    for i in 0..4 {
        let (d, n, rs) = (&d[7 * i..], &n[2 * i..], nr > 0 && i < 2);
        let k = if i == 0 { 5 + rs as usize } else { 3 + rs as usize };
        let mut h = hot(&unary(c, k, w.inp[i].min(k - 1)));
        h.resize(6, Kv::default());
        if i == 0 && !rs {
            c.same(&h[3], &Kv::default())
        }
        let lv = not(c, &h[0]);
        let (out, inn, rd) = (h[2].clone(), lv.xor(&h[2]), h[3].xor(&h[5]));
        let ((k, pk), (t, cm)) =
            (hi(c, "pk", &[N(&d[0]), N(&d[1])]), hi(c, "cm", &[N(&d[2]), N(&d[3]), N(&n[..1]), A::Z(3), N(&d[4])]));
        let e0 = &c.word(n[1]);
        let mk = hi(c, "mk", &[W(&t[..4]), W(&k[4..]), W(&cm)]).1;
        lec(c, &t[8], MAXV);
        lec(c, e0, ELAST);
        ne(c, &one, &cm, &Z);
        tie(c, &inn, &pk, &t[4..8]);
        tie(c, &ng, &[lv.clone()], &zk(1));
        if i == 0 {
            tie(c, &g.xor(act), &[lv.clone()], &[one.clone()]);
            c.same(&h[4].xor(&h[5]), sp);
            tie(c, sp, &cm, &l[12..16])
        }
        let (x, y) = mem(c, TG, &w.new[i]);
        tie(c, &h[1], &x, &cm);
        let mut s5 = [&hi(c, "st", &[N(&d[5]), W(&iw(&[e0])), W(&y)]).1[..], &[e0.clone()]].concat();
        if rs {
            let (f, r) = reads(c, nr, None, &mk, &w.old[i].g);
            birth(c, &h[3], &cm, &f, &w.old[i].b);
            if i == 0 {
                tie(c, &h[5], &f[..5], &kd)
            }
            s5 = sel(c, &rd, &s5, &r)
        }
        if i == 0 {
            s5 = sel(c, &h[4], &s5, &kd)
        }
        let b = c.flag(vals(&s5[..4]) == vals(&q[4..8]));
        let b = c.mulk(&b, &inn);
        tie(c, &b, &s5[..4], &q[4..8]);
        under(c, &b.xor(&inn), &s5[..4], q, &w.new[i].jn);
        let (x1, m) = (add(c, &s5[4], &one), c.ck(ELAST - 1));
        le(c, &inn, &s5[4], &m);
        let f = [&s5[4], &x1].map(|e| hi(c, "nf", &[W(&mk), W(&iw(&[e]))]).1);
        let (th, al) = hi(c, "sp", &[N(&d[6]), W(&cm)]);
        let ao = hi(c, "ou", &[W(&th[..4]), W(&t[..12])]).1;
        let v = sel(c, &out, &al, &ao);
        let rk = hi(c, "rk", &[W(&v), W(&k[..4])]).1;
        let pad = hi(c, "pad", &[W(&t[..12]), W(&rk)]).1;
        let v = sel(c, &out, &f.concat(), &[&cm[..], &pad].concat());
        tie(c, &out, &tx, &t[12..]);
        let r = root(c, &[&rk[..], &tx].concat(), &dv(&v), &dv(&v[4..]));
        ds.extend(gate(c, &lv, &r));
        let (a, b) = (c.mulk(&inn, &t[8]), c.mulk(&out, &t[8]));
        s = add(c, &s, &a);
        so = add(c, &so, &b)
    }
    let (d, n) = (&d[8..], &n[2..]);
    let (p, r) = hi(c, "fb", &[N(&d[20]), N(&d[21])]);
    let (a, x) = hi(c, "fm", &[N(&fmw(n[6], n[11], n[10])[..3]), A::Z(1), W(&r)]);
    let (fcw, fee, vb) = (hi(c, "fcw", &[W(&x), N(&d[22])]).1, c.word(n[7]), c.word(n[8]));
    let (ch, u) = (sub(c, &a[0], &fee), add(c, &vb, &mx));
    le(c, &one, &fee, &a[1]);
    le(c, &one, &a[1], &a[0]);
    lec(c, &a[0], MAXV);
    lec(c, &u, 2 * MAXV);
    let t = add(c, &u, &a[0]);
    let t = add(c, &t, &so);
    let (nt, z, f) = (gate(c, act, &l[1..3]), Kv::default(), c.ck(255));
    let (s, co, _) = c.alu(&s, &nt[0], &z);
    let h = c.alu(&nt[1], &z, &co).0;
    let h = c.and(&h, &f);
    c.same(&s, &t);
    c.same(&h, &z);
    let (e, y) = hi(c, "cg", &[W(&p[4..]), N(&n[9..10]), A::Z(3)]);
    le(c, &one, &e[4], &a[2]);
    lec(c, &a[2], ELAST);
    let cm = hi(c, "cm", &[W(&y), W(&p[..4]), W(&iw(&[&ch])), W(&tx)]).1;
    ne(c, &one, &cm, &Z);
    ds.extend(hi(c, "fee", &[W(&fcw), W(&iw(&[&fee])), W(&cm), W(&iw(&[&vb])), W(&e[4..]), W(&tx)]).1);
    gate(c, g, &ds)
}
/** k = child root; nr = reads an input */
pub fn release(c: &mut Cx, k: &[Dv], alg: u64, nr: usize, w: &Rl, vf: Vf) -> Dv {
    let u = unary(c, 13, w.md.min(12));
    let (md, one, z, eps, py, ps, fix) =
        (hot(&u), c.ck(1), zk(4), c.cd(&name(ACT, &[])), u[2].xor(&u[6]), not(c, &u[6]), not(c, &u[9]));
    let mut ty = [Kv::default()];
    for (b, t) in md.iter().zip([BUN, BUN, STAMP, 0, AUTHS, ACTS, LIVE, STAMP, BUN, ACTS, AUTHS, RANGE, SEG]) {
        ty[0].acc(&b.scale(t))
    }
    let ((l, h), on) = (hi(c, "hd", &[W(&ty), N(&w.s.h[1..])]), not(c, &md[3]));
    tie(c, &on, &h, &k[0]);
    tie(c, &md[3], &k[0], &z);
    let (avk, m, top, t, pl) = signed(c, alg, &w.s, vf);
    let (wk, rs) = walk(c, CH, &avk, &m, &top, &w.s);
    c.same(&wk, &md[0].xor(&py));
    let o = hi(c, "on", &[W(&avk), W(&m)]).1;
    ne(c, &one, &o, &Z); // the model counts a zero digest as a collision
    tie(c, &wk.xor(&md[4]), &[t], &[one.clone()]);
    let g = c.less(&l[16..20], &o);
    tie(c, &md[0], &[g], &[one.clone()]);
    let (a, ds) = {
        let (y, s) = hi(c, "as", &[W(&avk), W(&m), W(&top), N(&[w.s.p1]), W(&[one.clone()]), A::Z(2)]);
        tie(c, &md[4], &l[12..], &[&eps[..], &s, &o].concat());
        le(c, &md[4], &y[12], &pl);
        let (q, b) = (anchor(c, &w.a), hot(&unary(c, 4, w.lift.min(3))));
        c.same(&b[3], &py.xor(&md[5]));
        tie(c, &md[5], &b[..1], &z[..1]);
        tie(c, &fix, &b[..1], &[one.clone()]);
        tie(c, &b[2], &l[8..12], &q.1);
        under(c, &b[1], &l[8..12], &q.0, &w.a.up);
        (sel(c, &b[0], &q.1, &l[8..12]), pay(c, nr, &py, &md[5], &md[6], &l, &q.0, w))
    };
    let g = md[0].xor(&md[5]);
    let ((lw, nl), (yw, ny), n0) = (list2(c, &w.s.l), list2(c, &w.s.y), not(c, &g));
    tie(c, &g, &nl, &l[12..16]);
    tie(c, &n0, &nl, &eps);
    crate::network::net(c, None, &[lw, rs, ds].concat(), &yw, 9, 1);
    let (x, h) = mem(c, WD, &w.m);
    tie(c, &md[2], &h, &l[12..16]);
    ne(c, &md[2], &x, &Z);
    let y = sel(c, &md[1], &ny, &l[12..16]);
    let h = hi(c, "wd", &[W(&y)]).1;
    ne(c, &one, &h, &Z); // likewise
    let x = sel(c, &md[2], &h, &x);
    let (h, ty) = (one_(c, WD, &[W(&x), A::Z(4 * CH - 4)]).1, iw(&[&c.ck(STAMP)]));
    let v = sel(c, &ps, &[&ty[..], &z, &h, &z, &z].concat(), &[&l[..8], &l[12..]].concat());
    hi(c, "hd", &[W(&v[..8]), W(&a), W(&v[8..])]).1
}
/// native: a tree of depth d on a growing list; an empty subtree is em
#[derive(Clone)]
pub struct Tr {
    t: S,
    pub l: Vec<Vec<Dg>>,
}
impl Tr {
    pub fn of(t: S, d: usize, v: Vec<Dg>) -> Tr {
        let (mut l, e) = (vec![v], empty());
        for h in 0..d {
            let y = l[h].chunks(2).map(|p| hx(t, &[&p[0], p.get(1).unwrap_or(&e)])).collect();
            l.push(y)
        }
        Tr { t, l }
    }
    pub fn push(&mut self, x: Dg) {
        self.l[0].push(x);
        let (mut i, e) = (self.l[0].len() - 1, empty());
        for h in 1..self.l.len() {
            i /= 2;
            let y = hx(self.t, &[&self.l[h - 1][2 * i], self.l[h - 1].get(2 * i + 1).unwrap_or(&e)]);
            self.l[h].truncate(i);
            self.l[h].push(y)
        }
    }
    pub fn root(&self) -> Dg {
        self.l.last().unwrap().first().copied().unwrap_or(empty())
    }
    pub fn path(&self, i: usize) -> Up {
        (0..self.l.len() - 1).map(|h| ((i >> h & 1) as u64, self.l[h].get(i >> h ^ 1).copied().unwrap_or(empty()))).collect()
    }
    pub fn find(&self, x: &Dg) -> Option<Up> {
        self.l[0].iter().position(|y| y == x).map(|i| self.path(i))
    }
}
pub struct File {
    pub z: Vec<Dg>,
    pub t: Tr,
    pub lo: Dg,
    pub e: u64,
    pub fin: Dg,
}
pub fn shut(lo: &Dg, e: u64, r: &Dg, fin: &Dg) -> Dg {
    hx("ep", &[&hx("ez", &[fin, &nw(e), r, lo]), &nw(e + 1)])
}
impl File {
    pub fn new(mut z: Vec<Dg>, lo: Dg, e: u64, fin: Dg) -> File {
        let d = lg(z.len() + 1);
        z.extend([Z, [!0; 4]]);
        z.sort_by_key(le4);
        File { t: Tr::of("yf", d, z.windows(2).map(|p| hx("yl", &[&p[0], &p[1]])).collect()), z, lo, e, fin }
    }
    pub fn hi(&self) -> Dg {
        shut(&self.lo, self.e, &self.t.root(), &self.fin)
    }
    /** the leaf whose first word is the last one not above x */
    pub fn gap(&self, x: &Dg) -> Gap {
        let i = self.z.partition_point(|y| le4(y) <= le4(x)) - 1;
        Gap { z: [self.z[i], self.z[i + 1]], up: self.t.path(i), lo: self.lo, e: self.e, x: *x, fin: self.fin }
    }
}
pub struct Chain {
    pub h: usize,
    pub x: u64,
    pub a: Dg,
    pub hist: Dg,
    pub span: Tr,
    /** height, words, the position before the stamp */
    pub bl: Vec<(usize, Tr, Dg)>,
    pub files: Vec<File>,
    pub seen: std::collections::HashMap<Dg, u64>,
}
pub fn ep(h: usize) -> u64 {
    FIRST + (h >> LGE) as u64
}
impl Chain {
    pub fn new() -> Chain {
        let mut c = Chain {
            h: 0,
            x: FIRST,
            a: Z,
            hist: Z,
            span: Tr::of("ys", DS, vec![]),
            bl: vec![],
            files: vec![],
            seen: Default::default(),
        };
        c.hist = hx("ep", &[&Z, &nw(FIRST)]);
        c.a = c.hist;
        c.seen.insert(c.a, c.x);
        c
    }
    /** the opening of the newest anchor, and the path of an earlier one under it */
    pub fn open(&self, a: &Dg) -> Mem {
        Mem {
            ch: vec![empty(), self.hist, self.span.root()],
            at: self.x as usize,
            kind: (self.a == self.hist) as u64,
            up: self.span.find(a).unwrap_or_default(),
            ..Default::default()
        }
    }
    fn close(&mut self) {
        self.a = hx("zb", &[&self.span.root()]);
        self.seen.insert(self.a, self.x);
    }
    pub fn words(&self, e: u64) -> Vec<Dg> {
        self.bl.iter().filter(|b| ep(b.0) == e).flat_map(|b| b.1.l[0].clone()).collect()
    }
    pub fn tick(&mut self, w: Vec<Dg>) {
        self.block(if w.is_empty() { vec![] } else { vec![w] })
    }
    /** a block of stamps */
    pub fn block(&mut self, s: Vec<Vec<Dg>>) {
        assert!(s.len() <= 254 && s.iter().map(|w| w.len()).sum::<usize>() <= 131_071);
        let x = ep(self.h);
        if x > self.x {
            let f = File::new(self.words(self.x), self.hist, self.x, self.a);
            self.hist = f.hi();
            self.files.push(f);
            self.span = Tr::of("ys", DS, vec![]);
            self.a = self.hist;
            self.seen.insert(self.a, x);
        }
        self.x = x;
        self.h += 1;
        if !s.is_empty() {
            self.span.push(self.a);
            for w in s {
                let (w, p) = (sorted(w), self.a);
                self.a = hx("st", &[&p, &nw(x), &name(TG, &w)]);
                self.span.push(self.a);
                self.bl.push((self.h - 1, Tr::of("yb", 0, w), p))
            }
            self.close()
        }
    }
    /** path in the stamp's list, jn = the stamp state's path; the position before */
    pub fn born(&self, cm: &Dg) -> (Mem, Dg) {
        self.bl
            .iter()
            .find_map(|b| {
                b.1.find(cm).map(|_| {
                    (
                        {
                            let l = &b.1.l[0];
                            Mem {
                                jn: self.span.find(&hx("st", &[&b.2, &nw(ep(b.0)), &name(TG, l)])).unwrap_or_default(),
                                ..find(TG, l, cm)
                            }
                        },
                        b.2,
                    )
                })
            })
            .unwrap()
    }
    pub fn file(&self, e: u64) -> &File {
        &self.files[(e - FIRST) as usize]
    }
    /** anchor age (held 10 blocks after a seam) and fresh words, for the next block: the anchor's epoch, or none */
    pub fn admits(&self, a: &Dg, w: &[Dg]) -> Option<u64> {
        let (y, mut s) = (ep(self.h), std::collections::HashSet::<Dg>::new());
        s.extend(self.words(y));
        s.extend(self.words(y - 1));
        self.seen
            .get(a)
            .copied()
            .filter(|x| y <= x + 1 && (*x < y || self.h % (1 << LGE) >= 10) && w.iter().all(|t| *t != Z && s.insert(*t)))
    }
}
