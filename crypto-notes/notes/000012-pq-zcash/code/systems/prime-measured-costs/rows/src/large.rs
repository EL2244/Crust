//! Large funds steps. Sum: Gather, Gather1, ActSum, AuthJoin, FeeJoin on lists of cc + 1 chunks a side, by network. Walk: AuthWalk of many links, grafted, no list test.
use crate::step::{mk, App};
use crate::{
    auth::{c0, Link},
    gadgets::*,
    network::*,
};
fn ch(c: &mut Cx, l: &[Dg], q: usize) -> (Vec<Kv>, Dv) {
    let mut v = l.get(q * CH..l.len().min(q * CH + CH)).unwrap_or(&[]).concat();
    v.resize(4 * CH, 0);
    hi(c, "ch", &[N(&v)])
}
#[track_caller]
fn le(c: &mut Cx, x: &Kv, y: &Kv) {
    let g = gt(c, x, y);
    c.same(&g, &Kv::default())
}
/** two lists on one mirrored array of cc + 1 chunks, the kind on a wire; dp = depth + 1, 0 for the least */
fn pair(c: &mut Cx, cc: usize, kind: &Kv, l: &[Vec<Dg>; 2], dp: &[u64]) -> ([Dv; 2], Vec<Kv>) {
    let d = lg(cc);
    let t = (cc + 1).saturating_sub(l[1].len().div_ceil(CH).max(1)).clamp(1, cc);
    let (mut w, mut x) = (vec![], vec![]);
    for p in 0..=cc {
        let r = if p < t { ch(c, &l[0], p) } else { ch(c, &l[1], cc - p) };
        w.extend(r.0);
        x.push(r.1)
    }
    let u = [zk(1), unary(c, cc, t - 1)].concat();
    let (mut top, mut rt) = ([vec![x[0].to_vec()], vec![x[cc].to_vec()]], [vec![], vec![]]);
    for h in 0..d {
        let (n, e, mut y) = (cc >> h, c.cd(&em(h)), vec![]);
        for p in 0..=n / 2 {
            let mut g: Vec<(Kv, Vec<Kv>)> = vec![];
            if 2 * p < n {
                g.push((not(c, &u[2 * p + 1 << h]), xor(&x[2 * p + 1], &e)))
            }
            if p > 0 {
                g.push((u[2 * p - 1 << h].clone(), xor(&x[2 * p - 1], &e)))
            }
            let r: Dg = std::array::from_fn(|i| g.iter().fold(e[i].v(), |s, q| s ^ kmul(q.0.v(), q.1[i].v())));
            let at = place(); // the right child of a node
            let (m, o) = hi(c, "nd", &[W(&x[2 * p]), N(&lies_at(at, &r))]);
            let r = xor(&m[4..], &e);
            for q in [0..3, 3..4] {
                let f: Vec<Fv> = g.iter().map(|z| pk3(&z.1[q.clone()])).collect();
                here_at(at, c, |c| c.dot_is(&g.iter().map(|z| z.0.f()).zip(&f).collect::<Vec<_>>(), &pk3(&r[q])))
            }
            if p == 0 {
                top[0].push(o.to_vec());
                rt[0].push(r)
            } else if p == n / 2 {
                top[1].push(o.to_vec());
                rt[1].push(r)
            }
            y.push(o)
        }
        x = y
    }
    (
        [0, 1].map(|s| {
            let du = unary(c, d + 1, if dp[s] > 0 { dp[s] as usize - 1 } else { depth(l[s].len()) }.min(d));
            for h in 0..d {
                tie(c, &du[h], &rt[s][h], &zk(4))
            }
            let h = hot(&du);
            let r = pick(c, &h, &top[s]);
            let k = iw(&[kind, &num(&h)]);
            hi(c, "list", &[W(&k), W(&r)]).1
        }),
        w,
    )
}
#[derive(Clone, Default)]
pub struct Bw {
    pub l: Vec<u64>,
    pub r: Vec<u64>,
    pub b: u64,
    pub m: u64,
    pub i: [Vec<Dg>; 2],
    pub o: [Vec<Dg>; 2],
    pub d: Dg,
    pub cells: Vec<Vec<Dg>>,
}
/// m: 0 Gather (b = 0 selects row 1, Gather1), 2 ActSum, 3 AuthJoin, 4 FeeJoin (cells[0] = pk, rcm, au, [w, fee, vBal, e], [emax, feemax], t); d = depths of L, R, Y, D
pub fn sum_app(cc: usize) -> App {
    mk(move |c, k, w: &Bw| {
        let m = hot(&unary(c, 5, if w.m > 1 { w.m.min(4) as usize } else { (w.b == 0) as usize }));
        let (z, one, mx, ff) = (zk(4), c.ck(1), c.ck(MAXV), c.ck(255));
        let (ga, on) = (m[0].xor(&m[1]), m[0].xor(&m[2]).xor(&m[3]));
        let ty = |t: [u64; 5]| {
            let mut s = Kv::default();
            for i in 0..5 {
                s.acc(&m[i].scale(t[i]))
            }
            [s]
        };
        let mut open = |h: &[u64], t| {
            let mut v = h.to_vec();
            v.resize(24, 0);
            hi(c, "hd", &[W(&ty(t)), N(&v[1..])])
        };
        let ((l, hl), (r, hr)) = (open(&w.l, [STAMP, STAMP, ACTS, BUN, ACTS]), open(&w.r, [STAMP, 0, ACTS, AUTHS, 0]));
        let (kd, eps): (_, Vec<Kv>) = (
            c.ck(ACT).xor(&ga.scale(ACT ^ WD)),
            (0..4)
                .map(|i| {
                    let f = |k| name(k, &[])[i];
                    c.ck(f(ACT)).xor(&ga.scale(f(ACT) ^ f(WD)))
                })
                .collect(),
        );
        let ((x, xw), (y, yw)) = (pair(c, cc, &kd, &w.i, &w.d[..2]), pair(c, cc, &kd, &w.o, &w.d[2..]));
        c.same4(&hl, &k[0]);
        c.same4(&x[0], &dv(&l[12..]));
        tie(c, &on, &[&hr[..], &x[1]].concat(), &[&k[1][..], &r[12..16]].concat());
        tie(c, &on.xor(&one), &[&k[1][..], &x[1]].concat(), &[&z[..], &eps].concat());
        tie(c, &ga.xor(&one), &y[1], &eps);
        tie(c, &m[0].xor(&m[2]), &l[8..12], &r[8..12]);
        let g = c.less(&l[16..20], &r[20..]);
        tie(c, &m[3], &[&r[16..20], &[g]].concat(), &[&z[..], &[one.clone()]].concat());
        let last = gate(c, &m[3], &r[20..]);
        let (lo, co, _) = c.alu(&l[1], &r[1], &z[0]);
        let h = c.alu(&l[2], &r[2], &co).0;
        let h = c.and(&h, &ff);
        let nt = gate(c, &m[2], &[lo, h]);
        let f = |i: usize| *w.cells.first().and_then(|v| v.get(i)).unwrap_or(&Z);
        let (q, a) = hi(c, "fb", &[N(&f(0)), N(&f(1))]);
        let (fm, a) = hi(c, "fm", &[N(&fmw(f(3)[0], f(4)[1], f(4)[0])[..3]), A::Z(1), W(&a)]);
        let fcw = hi(c, "fcw", &[W(&a), N(&f(2))]).1;
        let (e, a) = hi(c, "cg", &[W(&q[4..]), N(&f(3)[3..]), A::Z(3)]);
        let tx = c.digest(&f(5)).to_vec();
        let (fee, vb, m2, em_) = (c.word(f(3)[1]), c.word(f(3)[2]), c.ck(2 * MAXV), c.ck(ELAST));
        let (chg, u) = (sub(c, &fm[0], &fee), add(c, &vb, &mx));
        le(c, &fee, &fm[1]);
        le(c, &fm[1], &fm[0]);
        le(c, &fm[0], &mx);
        le(c, &u, &m2);
        le(c, &e[4], &fm[2]);
        le(c, &fm[2], &em_);
        let cm = hi(c, "cm", &[W(&a), W(&q[..4]), W(&iw(&[&chg])), W(&tx)]).1;
        let t = nz(c, &cm);
        c.samef(&t, one.f());
        let f = hi(c, "fee", &[W(&fcw), W(&iw(&[&fee])), W(&cm), W(&iw(&[&vb])), W(&e[4..]), W(&tx)]).1;
        let f = gate(c, &m[4], &f);
        let (s, (a, co, _)) = (add(c, &u, &fm[0]), c.alu(&l[1], &mx, &z[0]));
        let h = c.alu(&l[2], &z[0], &co).0;
        let h = c.and(&h, &ff);
        tie(c, &m[4], &[a, h], &[s, z[0].clone()]);
        net(c, None, &[&xw[..], &f].concat(), &yw, 7, 2);
        hi(c, "hd", &[W(&ty([STAMP, STAMP, ACTS, BUN, BUN])), W(&nt), A::Z(5), W(&l[8..12]), W(&y[0]), W(&last), A::Z(4)]).1
    })
}
/// q = avk, m, cursor; old: roots of the subtrees of A (none: A = eps); at: the empty one that is filled; dp: heights above the subtrees, old and new
#[derive(Clone, Default)]
pub struct Kw {
    pub h: Hd,
    pub q: [Dg; 3],
    pub p1: u64,
    pub from: u64,
    pub done: u64,
    pub links: Vec<Link>,
    pub old: Vec<Dg>,
    pub at: usize,
    pub dp: [usize; 2],
}
fn h2(c: &mut Cx, b: &Kv, t: [S; 2], a: &[A]) -> Dv {
    let k: Vec<Kv> = (0..4).map(|i| c.ck(cv(t[0])[i]).xor(&b.scale(cv(t[0])[i] ^ cv(t[1])[i]))).collect();
    let (l, mut it) = (c.ck(lf(0, 8)), ins(a).into_iter());
    c.compress(&Kv::default(), &l, &std::array::from_fn(|j| if j < 4 { In::Wire(&k[j]) } else { it.next().unwrap() }), None).1
}
/** the act list over subtrees of height s, at a hidden depth; all right of it is empty */
fn over(c: &mut Cx, s: usize, mut x: Vec<Dv>, at: usize) -> Dv {
    let (u, mut lm) = (unary(c, 9 - s, at.min(8 - s)), vec![x[0].to_vec()]);
    for h in s..8 {
        let e = c.cd(&em(h));
        tie(c, &u[h - s], &x[1], &e);
        x = x.chunks(2).map(|p| hi(c, "nd", &[W(&p[0]), W(&p[1])]).1).collect();
        lm.push(x[0].to_vec())
    }
    let h = hot(&u);
    let (r, mut d) = (pick(c, &h, &lm), Kv::default());
    for j in 0..h.len() {
        d.acc(&h[j].scale((s + j) as u64))
    }
    let k = iw(&[&c.ck(ACT), &d]);
    hi(c, "list", &[W(&k), W(&r)]).1
}
/** 16 << s links a step, 4,096 in all */
pub fn walk_app(s: usize) -> App {
    mk(move |c, k, w: &Kw| {
        let (n, ns, one, ty) = (CH << s, 1 << 8 - s, c.ck(1), [c.ck(AUTHS)]);
        let (l, h) = hi(c, "hd", &[W(&ty), N(&w.h[1..])]);
        c.same4(&h, &k[0]);
        let (q, s0) = hi(c, "as", &[N(&w.q.concat()), N(&[w.p1]), A::Z(3)]);
        let (s1, b) = (hi(c, "aw", &[W(&q[..12])]).1, c.flag(w.from == 1));
        let g = gate(c, &b, &xor(&s0, &s1));
        c.same4(&dv(&xor(&s0, &g)), &dv(&l[16..]));
        let (u, mut cur, mut rt) = (unary(c, n, w.links.len().clamp(1, n) - 1), vec![q[8..12].to_vec()], vec![]);
        for i in 0..n {
            let y = w.links.get(i).cloned().unwrap_or_default();
            let (b, lv) = (c.flag(y.kind == 1), if i == 0 { one.clone() } else { not(c, &u[i - 1]) });
            let au = hi(c, "ak", &[W(&q[..4]), N(&y.beta)]).1;
            let x = h2(c, &b, ["rk", "fcw"], &[N(&y.x), W(&au)]);
            let (t, h) = hi(c, "c", &[N(&y.below), W(&iw(&[&b])), W(&x)]);
            tie(c, &lv, &h, &cur[i]);
            cur.push(t[..4].to_vec());
            rt.push((h2(c, &b, ["au", "af"], &[W(&x), W(&q[4..8])]), lv))
        }
        let mut x: Vec<Dv> = rt
            .chunks(CH)
            .map(|v| {
                let at = place(); // the roots of live links
                let roots: Vec<u64> = v.iter().flat_map(|y| val(&y.0).map(|a| lie_at(at, kmul(a, y.1.v())))).collect();
                let (m, h) = hi(c, "ch", &[N(&roots)]);
                for (y, t) in v.iter().zip(m.chunks(4)) {
                    for j in [0..3, 3..4] {
                        here_at(at, c, |c| c.enforce(y.1.f(), &pk3(&y.0[j.clone()]), &pk3(&t[j])))
                    }
                }
                h
            })
            .collect();
        while x.len() > 1 {
            x = x.chunks(2).map(|p| hi(c, "nd", &[W(&p[0]), W(&p[1])]).1).collect()
        }
        let (e, eps, st) = (c.cd(&em(s)), c.cd(&name(ACT, &[])), c.flag(w.old.is_empty()));
        let o: Vec<Dv> = (0..ns).map(|j| c.digest(w.old.get(j).unwrap_or(&em(s)))).collect();
        let a = over(c, s, o.clone(), w.dp[0]);
        tie(c, &st.xor(&one), &a, &l[12..16]);
        tie(c, &st, &eps, &l[12..16]);
        let h = hot(&unary(c, ns, w.at.min(ns - 1)));
        let y = o
            .iter()
            .zip(&h)
            .map(|(o, h)| {
                tie(c, &st, o, &e);
                tie(c, h, o, &e);
                dv(&xor(o, &gate(c, h, &xor(&e, &x[0]))))
            })
            .collect();
        let y = over(c, s, y, w.dp[1]);
        let (t, b, e) = (pick(c, &hot(&u), &cur[1..]), c.flag(w.done == 1), c.cd(&c0()));
        tie(c, &b, &t, &e);
        let g = nz_unless(c, &b, &xor(&t, &e));
        c.samef(&g, b.xor(&one).f());
        let h = hi(c, "aw", &[W(&q[..8]), W(&t)]).1;
        let h = gate(c, &b.xor(&one), &h);
        hi(c, "hd", &[W(&ty), A::Z(11), W(&y), W(&h), W(&l[20..])]).1
    })
}
