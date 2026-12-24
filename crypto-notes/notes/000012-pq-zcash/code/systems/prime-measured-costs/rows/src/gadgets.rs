//! Plain tagged hash H_t = hash(64 B tag block || words), read to 32 bytes; lists (native side); small gadgets.
pub use crate::base::{
    bytes, ins, val, Dg, Rng,
    A::{self, N, W},
    Z,
};
pub use crate::field::*;
pub use crate::{checks::*, circuit::*};
use std::sync::OnceLock;
pub type S = &'static str;
pub type Up = Vec<(u64, Dg)>;
const TAGS: &str = "idle hd pk cm pad fb mk nf sp ou rk fm fcw dg fee au af ak c c0 msg pol kl kn as aw ch nd list jn s0 sq st ep rl rn wd cg on yb ys yf yl em ez zb hv be prf nid bn bk bt rlt rlh cx zeta z2";
pub fn tagb(t: &str) -> [u64; 8] {
    [u64::from_le_bytes(*b"pq-prime"), 1 + TAGS.split(' ').position(|x| x == t).expect(t) as u64, 0, 0, 0, 0, 0, 1]
}
pub fn cv(t: &str) -> Dg {
    static M: OnceLock<std::collections::HashMap<S, Dg>> = OnceLock::new();
    M.get_or_init(|| TAGS.split(' ').map(|x| (x, crate::hash::compress(&crate::hash::IVW, &tagb(x), 0, 64 | 1 << 32))).collect())
        [t]
}
pub fn lf(i: usize, n: usize) -> u64 {
    if 8 * i + 8 >= n {
        8 * (n - 8 * i) as u64 | 10 << 32
    } else {
        64
    }
}
pub fn hx(t: &str, w: &[&[u64]]) -> Dg {
    let w = w.concat();
    assert!(!w.is_empty() && w.len() <= 120);
    w.chunks(8)
        .enumerate()
        .fold(cv(t), |s, (i, m)| crate::hash::compress(&s, &std::array::from_fn(|j| *m.get(j).unwrap_or(&0)), 0, lf(i, w.len())))
}
/// in circuit: message wires, digest
pub fn hi(c: &mut Cx, t: &str, a: &[A]) -> (Vec<Kv>, Dv) {
    let v = ins(a);
    let (n, mut it, mut o, mut s) = (v.len(), v.into_iter(), vec![], c.cd(&cv(t)));
    assert!(n <= 120);
    for i in 0..n.div_ceil(8) {
        let (l, k) = (c.ck(lf(i, n)), s.clone());
        let r = c.compress(
            &Kv::default(),
            &l,
            &std::array::from_fn(|j| if j < 4 { In::Wire(&k[j]) } else { it.next().unwrap_or(In::Zero) }),
            None,
        );
        o.extend_from_slice(&r.0[4..]);
        s = r.1;
    }
    o.truncate(n);
    (o, s)
}
pub fn nw(a: u64) -> Dg {
    [a, 0, 0, 0]
}
pub fn zk(n: usize) -> Vec<Kv> {
    vec![Kv::default(); n]
}
pub fn dv(w: &[Kv]) -> Dv {
    std::array::from_fn(|i| w[i].clone())
}
pub fn iw(a: &[&Kv]) -> Vec<Kv> {
    (0..4).map(|i| a.get(i).map_or(Kv::default(), |x| (*x).clone())).collect()
}
pub fn vals(w: &[Kv]) -> Vec<u64> {
    w.iter().map(|x| x.v()).collect()
}
pub fn pk3(w: &[Kv]) -> Fv {
    let mut v = w.to_vec();
    v.resize(3, Kv::default());
    Fv::pack(&v)
}
pub fn xor(a: &[Kv], b: &[Kv]) -> Vec<Kv> {
    a.iter().zip(b).map(|(x, y)| x.xor(y)).collect()
}
pub fn not(c: &Cx, b: &Kv) -> Kv {
    b.xor(&c.ck(1))
}
pub fn add(c: &mut Cx, x: &Kv, y: &Kv) -> Kv {
    c.alu(x, y, &Kv::default()).0
}
pub fn sub(c: &mut Cx, x: &Kv, y: &Kv) -> Kv {
    let (f, o) = (c.ck(!0), c.ck(1));
    c.alu(x, &y.xor(&f), &o).0
}
/** bit [x > y] */
pub fn gt(c: &mut Cx, x: &Kv, y: &Kv) -> Kv {
    c.less(&[y.clone()], &[x.clone()])
}
/** g (x + y) = 0 */
#[track_caller]
pub fn tie(c: &mut Cx, g: &Kv, x: &[Kv], y: &[Kv]) {
    tie_at(place(), c, g, x, y)
}
pub fn tie_at(at: Place, c: &mut Cx, g: &Kv, x: &[Kv], y: &[Kv]) {
    for q in xor(x, y).chunks(3) {
        here_at(at, c, |c| c.enforce(g.f(), &pk3(q), &Fv::default()))
    }
}
/** g x, fresh */
#[track_caller]
pub fn gate(c: &mut Cx, g: &Kv, x: &[Kv]) -> Vec<Kv> {
    let at = place();
    let o: Vec<Kv> = x.iter().map(|y| c.word(lie_at(at, kmul(g.v(), y.v())))).collect();
    for (p, q) in x.chunks(3).zip(o.chunks(3)) {
        c.must(g.f(), &pk3(p), &pk3(q))
    }
    o
}
/** u_j = [j >= at], j < n; bits, rising, the last 1 */
#[track_caller]
pub fn unary(c: &mut Cx, n: usize, at: usize) -> Vec<Kv> {
    let mut u = vec![];
    for j in 0..n - 1 {
        u.push(c.word(lie((j >= at) as u64)))
    }
    u.push(c.ck(1));
    for j in 0..n - 1 {
        let y = pk3(&[u[j].clone(), not(c, &u[j + 1])]);
        c.must(u[j].f(), &y, u[j].f())
    }
    u
}
pub fn hot(u: &[Kv]) -> Vec<Kv> {
    (0..u.len()).map(|j| if j == 0 { u[0].clone() } else { u[j].xor(&u[j - 1]) }).collect()
}
pub fn num(h: &[Kv]) -> Kv {
    let mut s = Kv::default();
    for (j, x) in h.iter().enumerate() {
        s.acc(&x.scale(j as u64))
    }
    s
}
/** the item at the hot place, fresh */
#[track_caller]
pub fn pick(c: &mut Cx, h: &[Kv], it: &[Vec<Kv>]) -> Vec<Kv> {
    let j = h.iter().position(|x| x.v() == 1).unwrap_or(0);
    let mut t = vec![];
    for x in &it[j] {
        t.push(c.word(lie(x.v())))
    }
    for q in (0..t.len()).step_by(3) {
        let e = (q + 3).min(t.len());
        let d: Vec<Fv> = it.iter().map(|x| pk3(&xor(&x[q..e], &t[q..e]))).collect();
        for g in h.iter().map(|x| x.f()).zip(&d).collect::<Vec<_>>().chunks(8) {
            c.must_sum(g, &Fv::default())
        }
    }
    t
}
/** a value that can be 1 only if x != 0 */
pub fn nz(c: &mut Cx, x: &[Kv]) -> Fv {
    nz_unless(c, &Kv::default(), x)
}
/** the same, written as 0 if the bit b is set */
pub fn nz_unless(c: &mut Cx, b: &Kv, x: &[Kv]) -> Fv {
    let j = x.iter().position(|y| y.v() != 0 && b.v() == 0);
    let v: Vec<Kv> = (0..x.len()).map(|i| c.word(if Some(i) == j { kinv(x[i].v()) } else { 0 })).collect();
    c.dot(v.iter().zip(x).map(|(a, b)| (a.f(), b.f())), &Fv::default())
}
/// words a chunk; kinds of lists, numbered as in the Lean model: tachygrams, roots, bundle words (3 is the builder variant's list of anchors)
pub const CH: usize = 16;
pub const TG: u64 = 1;
pub const ACT: u64 = 2;
pub const WD: u64 = 4;
pub fn chunk(w: &[Dg]) -> Dg {
    let mut v = w.concat();
    v.resize(4 * CH, 0);
    hx("ch", &[&v])
}
pub fn em(h: usize) -> Dg {
    static T: OnceLock<Vec<Dg>> = OnceLock::new();
    T.get_or_init(|| {
        let mut v = vec![chunk(&[])];
        for i in 0..12 {
            v.push(hx("nd", &[&v[i], &v[i]]))
        }
        v
    })[h]
}
pub fn depth(n: usize) -> usize {
    lg(n.div_ceil(CH).max(1))
}
pub fn levels(l: &[Dg], d: usize) -> Vec<Vec<Dg>> {
    let mut v: Vec<Vec<Dg>> = vec![l.chunks(CH).map(chunk).collect()];
    if l.is_empty() {
        v[0].push(em(0))
    }
    for h in 0..d {
        let y = v[h].chunks(2).map(|p| hx("nd", &[&p[0], p.get(1).unwrap_or(&em(h))])).collect();
        v.push(y)
    }
    v
}
pub fn name(kind: u64, l: &[Dg]) -> Dg {
    let d = depth(l.len());
    hx("list", &[&[kind, d as u64, 0, 0], &levels(l, d)[d][0]])
}
pub fn sorted(mut l: Vec<Dg>) -> Vec<Dg> {
    l.sort_by_key(|x| bytes(x));
    l
}
/** chunk, place, path to the list's root; jn: a path under the span */
#[derive(Clone, Default)]
pub struct Mem {
    pub ch: Vec<Dg>,
    pub at: usize,
    pub up: Up,
    pub kind: u64,
    pub jn: Up,
}
pub fn member(l: &[Dg], d: usize, i: usize) -> Mem {
    let v = levels(l, d);
    let q = i / CH;
    Mem {
        ch: l[q * CH..l.len().min(q * CH + CH)].to_vec(),
        at: i % CH,
        up: (0..d).map(|h| ((q >> h & 1) as u64, *v[h].get(q >> h ^ 1).unwrap_or(&em(h)))).collect(),
        ..Default::default()
    }
}
pub fn find(kind: u64, l: &[Dg], x: &Dg) -> Mem {
    Mem { kind, ..member(l, depth(l.len()), l.iter().position(|y| y == x).unwrap()) }
}
/// header: type, three integers, five words
pub type Hd = [u64; 24];
pub fn hroot(h: &Hd) -> Dg {
    hx("hd", &[h])
}
pub fn hw(h: &Hd, i: usize) -> Dg {
    h[4 + 4 * i..8 + 4 * i].try_into().unwrap()
}
pub fn hd(t: u64, n: [u64; 3], w: [Dg; 5]) -> Hd {
    [&[t][..], &n, &w.concat()].concat().try_into().unwrap()
}
/// header types, numbered as in the Lean model (prime-lean-checks), where 1 to 7 are the seven objects of its builder variant (BuilderHistory)
pub const SEG: u64 = 8;
pub const SECRET: u64 = 9;
pub const CLEAR: u64 = 10;
pub const LIVE: u64 = 11;
pub const SPH: u64 = 12;
pub const OUH: u64 = 13;
pub const ACTS: u64 = 14;
pub const STAMP: u64 = 15;
pub const AUTHS: u64 = 16;
pub const RANGE: u64 = 17;
pub const BUN: u64 = 18;
pub const MAXV: u64 = 2_100_000_000_000_000;
pub const ELAST: u64 = (1 << 20) - 1;
pub const DL: usize = 9;
/** the hash tagged cm, direct and through the gadget, equals the plain BLAKE3 hash at seven lengths */
pub fn selftest() {
    for n in [4, 8, 12, 16, 24, 64, 120] {
        let w: Vec<u64> = (0..n).collect();
        let y = crate::hash::plain(&[&tagb("cm")[..], &w].concat());
        assert!(y == hx("cm", &[&w]) && y == val(&hi(&mut Cx::native(), "cm", &[N(&w)]).1));
    }
}
/// log blocks an epoch, first epoch, depth of a span, depth of a file; files are ordered as little-endian 256-bit integers
pub const LGE: usize = 12;
pub const FIRST: u64 = 1;
pub const DS: usize = 20;
pub const FD: usize = 29;
/** the empty tree */
pub fn empty() -> Dg {
    hx("em", &[&Z])
}
pub fn le4(a: &Dg) -> Dg {
    [a[3], a[2], a[1], a[0]]
}
/** [w, feemax, emax] as hashed */
pub fn fmw(w: u64, f: u64, e: u64) -> Dg {
    [w, f, e, 0]
}
