//! Many-child step, no adders: lift of every live child to one target (span = false: equal anchors), then Gather.
use crate::gadgets::*;
/// k slots; a child's list has at most 2^dc chunks; the output 2^dy chunks a slot
#[derive(Clone, Copy)]
pub struct Wp {
    pub k: usize,
    pub dc: usize,
    pub dy: usize,
    pub span: bool,
}
#[derive(Clone, Default)]
pub struct Kid {
    pub h: Hd,
    pub on: bool,
    pub l: Vec<Dg>,
    pub m: Mem,
}
#[derive(Clone, Default)]
pub struct Ww {
    pub kids: Vec<Kid>,
    pub y: Vec<Dg>,
}
fn ch(c: &mut Cx, w: &[Dg]) -> (Vec<Kv>, Dv) {
    let mut v = w.concat();
    v.resize(4 * CH, 0);
    hi(c, "ch", &[N(&v)])
}
/** levels over the leaves: (leftmost, its right sibling) going up are appended */
fn up(c: &mut Cx, mut x: Vec<Dv>, lm: &mut Vec<Vec<Kv>>, rs: &mut Vec<Dv>) -> Dv {
    while x.len() > 1 {
        rs.push(x[1].clone());
        x = x.chunks(2).map(|p| hi(c, "nd", &[W(&p[0]), W(&p[1])]).1).collect();
        lm.push(x[0].to_vec())
    }
    x.pop().unwrap()
}
fn chunks(c: &mut Cx, l: &[Dg], from: usize, n: usize) -> (Vec<Kv>, Dv, Vec<Vec<Kv>>, Vec<Dv>) {
    let (mut w, mut x) = (vec![], vec![]);
    for j in from..from + n {
        let r = ch(c, l.chunks(CH).nth(j).unwrap_or(&[]));
        w.extend(r.0);
        x.push(r.1)
    }
    let (mut lm, mut rs) = (vec![x[0].to_vec()], vec![]);
    let r = up(c, x, &mut lm, &mut rs);
    (w, r, lm, rs)
}
/** the name at the hidden depth; all right of it is empty */
fn named(c: &mut Cx, n: usize, lm: &[Vec<Kv>], rs: &[Dv]) -> Dv {
    let u = unary(c, lm.len(), depth(n).min(lm.len() - 1));
    let r = pick(c, &hot(&u), lm);
    for h in 0..rs.len() {
        let e = c.cd(&em(h));
        tie(c, &u[h], &rs[h], &e)
    }
    let q = iw(&[&c.ck(WD), &num(&hot(&u))]);
    hi(c, "list", &[W(&q), W(&r)]).1
}
pub fn wide(c: &mut Cx, p: Wp, kid: &[Dv], w: &Ww) -> Dv {
    let (d, one) = (Kid::default(), c.ck(1));
    let at = |i: usize| w.kids.get(i).unwrap_or(&d);
    let ya = p.span.then(|| crate::history::anchor(c, &at(0).m));
    let sp: Vec<Kv> =
        if let Some(q) = &ya { [&q.1[..], &q.1].concat() } else { at(0).h[4..16].iter().map(|x| c.word(*x)).collect() };
    let mut o = vec![];
    for i in 0..p.k {
        c.copy(i, |c| {
            let q = at(i);
            let (h, r) = hi(c, "hd", &[N(&q.h)]);
            c.same4(&r, &kid[i]);
            let (on, ty, eps) = (c.flag(q.on), c.ck(STAMP), c.cd(&name(WD, &[])));
            let l: &[Dg] = if q.on { &q.l } else { &[] };
            let (xw, _, lm, rs) = chunks(c, l, 0, 1 << p.dc);
            let nm = named(c, l.len(), &lm, &rs);
            tie(c, &on, &[&nm[..], &[ty]].concat(), &[&h[12..16], &h[..1]].concat());
            tie(c, &on.xor(&one), &nm, &eps);
            if let Some(t) = &ya {
                // any value of b but 0 and 1 would ask for both tests
                let b = c.flag(q.h[8..12] == val(&t.1));
                let g = c.mulk(&on, &b);
                tie(c, &g, &h[8..12], &t.1);
                crate::history::under(c, &g.xor(&on), &h[8..12], &t.0, &q.m.up)
            } else {
                tie(c, &on, &h[8..12], &sp[4..8])
            }
            o.push((h, on, xw, chunks(c, &w.y, i << p.dy, 1 << p.dy)))
        })
    }
    // slot 0 is live; the type and words that follow repeat tests above, or fix words that nothing reads
    if ya.is_some() {
        c.same(&o[0].1, &one)
    } else {
        let t = c.ck(STAMP);
        c.same(&o[0].0[0], &t);
        c.same(&o[0].1, &one);
        for j in 0..12 {
            c.same(&sp[j], &o[0].0[4 + j])
        }
    }
    let (mut lm, mut rs) = (o[0].3 .2.clone(), o[0].3 .3.clone());
    up(c, o.iter().map(|x| x.3 .1.clone()).collect(), &mut lm, &mut rs);
    let y = named(c, w.y.len(), &lm, &rs);
    crate::network::net(
        c,
        None,
        &o.iter().flat_map(|x| x.2.clone()).collect::<Vec<_>>(),
        &o.iter().flat_map(|x| x.3 .0.clone()).collect::<Vec<_>>(),
        7,
        p.k,
    );
    let ty = iw(&[&c.ck(STAMP)]);
    hi(c, "hd", &[W(&ty), A::Z(4), W(&sp[4..8]), W(&y), A::Z(8)]).1
}
