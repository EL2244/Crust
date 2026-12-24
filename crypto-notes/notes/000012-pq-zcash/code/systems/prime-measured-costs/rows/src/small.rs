//! The one small circuit: every small row on one shared bank of hash calls; a hidden one-hot selector picks the row.
use crate::gadgets::*;
use std::collections::BTreeMap;
/// name, type of the left and right child (0: none)
pub const KINDS: &[(S, u64, u64)] = &[
    ("RangeStart", SEG, 0),
    ("RangeJoin", RANGE, RANGE),
    ("RangeOpen", RANGE, 0),
    ("RangeEmpty", 0, 0),
    ("RangeSub", RANGE, 0),
    ("ClearOpen", 0, 0),
    ("ClearExtend", SEG, 0),
    ("ClearJoin", SEG, SEG),
    ("NoteStart", 0, 0),
    ("Bind", SEG, SECRET),
    ("OldLiveOpen", CLEAR, 0),
    ("LiveExtend", LIVE, CLEAR),
    ("SpendAttach", LIVE, SECRET),
    ("SpendRoot", SPH, 0),
    ("OutputAttach", 0, 0),
    ("OutputRoot", OUH, 0),
    ("ActSum", ACTS, ACTS),
    ("LiftAct", ACTS, 0),
    ("LiftBun", BUN, 0),
    ("LiftStamp", STAMP, 0),
    ("LiftLive", LIVE, 0),
    ("FeeJoin", ACTS, 0),
    ("FeeStart", 0, 0),
    ("AuthWalk", AUTHS, 0),
    ("AuthJoin", BUN, AUTHS),
    ("Close", BUN, 0),
    ("Gather", STAMP, STAMP),
    ("Gather1", STAMP, 0),
    ("IdStamp", STAMP, 0),
    ("IdBun", BUN, 0),
    ("IdAct", ACTS, 0),
    ("IdAuths", AUTHS, 0),
    ("IdRange", RANGE, 0),
    ("JoinClose", BUN, AUTHS),
    ("SpendTwo", LIVE, LIVE),
    ("PayAct", ACTS, 0),
    ("LiftGather", STAMP, STAMP),
    ("PayNew", 0, 0),
    ("PayMix", LIVE, 0),
    ("PaySynced", LIVE, LIVE),
    ("LiveOpen", SECRET, 0),
    ("LiveCross", LIVE, CLEAR),
    ("Shut", LIVE, 0),
    ("Cell", 0, 0),
    ("CellA", ACTS, 0),
    ("CellS", LIVE, 0),
    ("CellSS", LIVE, LIVE),
    ("CellAS", ACTS, LIVE),
];
const CELL: S = "Cell CellA CellS CellSS CellAS";
pub fn kind(n: &str) -> usize {
    KINDS.iter().position(|k| k.0 == n).expect(n)
}
fn ms(n: &str) -> u64 {
    n.split(' ').fold(0, |s, x| s | 1 << kind(x))
}
const _: () = assert!(KINDS.len() < 64);
/// log chunks of a pair of lists; calls in the bank
#[derive(Clone, Copy)]
pub struct Par {
    pub d: usize,
    pub nb: usize,
}
/// y: lists Y, D; x: lists L, R
#[derive(Clone, Default)]
pub struct Wt {
    pub k: usize,
    pub l: Hd,
    pub r: Hd,
    pub d: Vec<Dg>,
    pub n: Vec<u64>,
    pub y: [Vec<Dg>; 2],
    pub x: [Vec<Dg>; 2],
    pub m: Vec<Mem>,
    pub up: Up,
    pub t: Dg,
}
impl Wt {
    fn d(&self, i: usize) -> Dg {
        *self.d.get(i).unwrap_or(&Z)
    }
    fn n(&self, i: usize) -> u64 {
        *self.n.get(i).unwrap_or(&0)
    }
}
#[derive(Clone, Copy, PartialEq)]
enum Key {
    Tag(Dg),
    Prev,
    Free(Dg),
}
struct Use {
    mask: u64,
    key: Key,
    lf: u64,
    path: bool,
}
/// the places of the constraints on the chaining value of a call: after a tag, and from the call before
fn keys() -> [Place; 2] {
    [place(), place()] // chaining values
}
struct M<'a> {
    c: &'a mut Cx,
    p: Par,
    tie: bool,
    act: u64,
    mask: u64,
    pos: usize,
    last: Dg,
    plan: Vec<Vec<Use>>,
    val: Vec<Option<(Dg, [u64; 8], u64)>>,
    wr: Vec<([Kv; 12], Dv, Kv)>,
    s: Vec<Kv>,
    sel: BTreeMap<u64, Kv>,
    eqs: BTreeMap<u64, (Vec<Kv>, Vec<Fv>)>,
    o: Vec<Kv>,
    out: Hd,
    ex: Vec<(u64, Vec<Kv>)>,
    t: Vec<Kv>,
}
impl M<'_> {
    fn on(&self) -> bool {
        self.mask & self.act != 0
    }
    fn at(&mut self, n: &str, pos: usize) {
        (self.mask, self.pos) = (ms(n), pos)
    }
    fn k(&self, v: u64) -> Kv {
        self.c.ck(v)
    }
    #[track_caller]
    fn sel(&mut self, m: u64) -> Kv {
        if !self.tie {
            return self.c.ck((m & self.act != 0) as u64);
        }
        if m.count_ones() == 1 {
            return self.s[m.trailing_zeros() as usize].clone();
        }
        if let Some(x) = self.sel.get(&m) {
            return x.clone();
        }
        let mut f = Kv::default();
        for k in 0..KINDS.len() {
            if m >> k & 1 == 1 {
                f.acc(&self.s[k])
            }
        }
        let w = self.c.word(lie(f.v()));
        self.c.same(&w, &f);
        self.sel.insert(m, w.clone());
        w
    }
    fn me(&mut self) -> Kv {
        self.sel(self.mask)
    }
    #[track_caller]
    fn eq(&mut self, a: &[Kv], b: &[Kv]) {
        self.eq_at(place(), a, b)
    }
    fn eq_at(&mut self, at: Place, a: &[Kv], b: &[Kv]) {
        assert!(a.len() == b.len());
        if self.tie && self.mask > 0 && !gone_at(at) {
            let d = xor(a, b);
            if self.on() && d.iter().any(|x| x.v() != 0) {
                put_off(at)
            }
            self.eqs.entry(self.mask).or_default().0.extend(d)
        }
    }
    #[track_caller]
    fn eq1(&mut self, a: &Kv, b: &Kv) {
        self.eq(&[a.clone()], &[b.clone()])
    }
    #[track_caller]
    fn no(&mut self, a: &Kv) {
        self.eq(&[a.clone()], &zk(1))
    }
    #[track_caller]
    fn eqf(&mut self, a: &Fv, b: &Fv) {
        if self.tie && self.mask > 0 && !gone() {
            if self.on() && a.v != b.v {
                put_off(place())
            }
            self.eqs.entry(self.mask).or_default().1.push(a.add(b))
        }
    }
    #[track_caller]
    fn le(&mut self, x: &Kv, y: &Kv) {
        let g = gt(self.c, x, y);
        self.no(&g)
    }
    #[track_caller]
    fn lec(&mut self, x: &Kv, y: u64) {
        let y = self.k(y);
        self.le(x, &y)
    }
    #[track_caller]
    fn nz(&mut self, x: &[Kv]) {
        let (t, o) = (nz(self.c, x), self.c.cf(F::ONE));
        self.eqf(&t, &o)
    }
    /** rows under a gate that already holds the selector */
    #[track_caller]
    fn tie(&mut self, g: &Kv, a: &[Kv], b: &[Kv]) {
        if self.tie && self.mask > 0 {
            tie(self.c, g, a, b)
        }
    }
    /// one call of the bank; b: side bit of a path step over the previous call's digest. Returns key, message, digest, side bit
    #[track_caller]
    fn call(&mut self, key: Key, lf: u64, v: &[In], b: Option<u64>) -> ([Kv; 12], Dv, Kv) {
        let p = self.pos;
        self.pos += 1;
        assert!(p < self.p.nb, "bank");
        if self.tie {
            let w = self.wr[p].clone();
            for j in 0..8 {
                match v.get(j) {
                    Some(In::New(_)) => (),
                    Some(In::Wire(x)) => self.eq1(&w.0[4 + j], x),
                    _ => self.no(&w.0[4 + j]),
                }
            }
            return w;
        }
        let (mut k, mut m): (Dg, [u64; 8]) = (
            match key {
                Key::Tag(k) | Key::Free(k) => k,
                _ => self.last,
            },
            std::array::from_fn(|j| match v.get(j) {
                Some(In::New(x)) => *x,
                Some(In::Wire(x)) => x.v(),
                _ => 0,
            }),
        );
        if self.on() && !matches!(key, Key::Free(_)) {
            k[0] = lie_at(keys()[(key == Key::Prev) as usize], k[0])
        }
        for j in 0..8 {
            if self.on() && !matches!(v.get(j), Some(In::New(_))) {
                m[j] = lie(m[j])
            }
        }
        self.last = crate::hash::compress(&k, &m, 0, lf);
        assert!(self.plan[p].iter().all(|u| u.mask & self.mask == 0), "two uses");
        self.plan[p].push(Use { mask: self.mask, key, lf, path: b.is_some() });
        if self.on() {
            self.val[p] = Some((k, m, b.unwrap_or(0)))
        }
        (std::array::from_fn(|j| self.k(if j < 4 { k[j] } else { m[j - 4] })), self.c.cd(&self.last), self.k(b.unwrap_or(0)))
    }
    #[track_caller]
    fn h(&mut self, t: S, a: &[A]) -> (Vec<Kv>, Dv) {
        let v = ins(a);
        let (n, mut o, mut s) = (v.len(), vec![], Dv::default());
        assert!(n <= 120);
        for (i, q) in v.chunks(8).enumerate() {
            let r = self.call(if i == 0 { Key::Tag(cv(t)) } else { Key::Prev }, lf(i, n), q, None);
            o.extend_from_slice(&r.0[4..]);
            s = r.1
        }
        o.truncate(n);
        (o, s)
    }
    /** one block under tag t0 or, if the bit is set, t1 */
    #[track_caller]
    fn h2(&mut self, b: &Kv, t0: S, t1: S, a: &[A]) -> (Vec<Kv>, Dv) {
        let k: Vec<Kv> = (0..4).map(|i| self.k(cv(t0)[i]).xor(&b.scale(cv(t0)[i] ^ cv(t1)[i]))).collect();
        let r = self.call(Key::Free(val(&dv(&k))), lf(0, 8), &ins(a), None);
        self.eq(&r.0[..4], &k);
        (r.0[4..].to_vec(), r.1)
    }
    /** n path steps from the previous digest x; all nodes, side bits */
    fn climb(&mut self, t: S, x: &Dv, p: &[(u64, Dg)], n: usize) -> (Vec<Vec<Kv>>, Vec<Kv>) {
        let (mut o, mut b) = (vec![x.to_vec()], vec![]);
        for i in 0..n {
            let (s, y) = p.get(i).copied().unwrap_or_default();
            let m = if s == 1 { [y, self.last] } else { [self.last, y] }.concat();
            let r = self.call(Key::Tag(cv(t)), lf(0, 8), &ins(&[N(&m)]), Some(s));
            o.push(r.1.to_vec());
            b.push(r.2)
        }
        (o, b)
    }
    #[track_caller]
    fn pick(&mut self, at: usize, it: &[Vec<Kv>]) -> (Vec<Kv>, Vec<Kv>) {
        let u = unary(self.c, it.len(), at.min(it.len() - 1));
        (pick(self.c, &hot(&u), it), u)
    }
    fn chunk(&mut self, w: &[Dg]) -> (Vec<Kv>, Dv) {
        let mut v = w.concat();
        v.resize(4 * CH, 0);
        self.h("ch", &[N(&v)])
    }
    /** a word and a chunk digest that holds it */
    fn place(&mut self, w: &Mem) -> (Vec<Kv>, Dv) {
        let (t, h) = self.chunk(&w.ch);
        (self.pick(w.at, &t.chunks(4).map(|x| x.to_vec()).collect::<Vec<_>>()).0, h)
    }
    /** (x, N): x under the name N */
    fn mem(&mut self, w: &Mem, kind: u64) -> (Vec<Kv>, Vec<Kv>) {
        let (x, h) = self.place(w);
        let o = self.climb("nd", &h, &w.up, DL).0;
        let (r, u) = self.pick(w.up.len(), &o);
        let q = iw(&[&self.k(kind), &num(&hot(&u))]);
        (x, self.h("list", &[W(&q), W(&r)]).1.to_vec())
    }
    /// two lists of at most 2^d + 1 chunks in all, the second laid from the right; (names, words, bit: the first list is one chunk)
    fn pair(&mut self, kind: &Kv, l: &[Vec<Dg>; 2]) -> ([Dv; 2], Vec<Kv>, Kv) {
        let (d, on) = (self.p.d, self.on());
        let cc = 1 << d;
        let (t, mut ws, mut x) = (l[0].len().div_ceil(CH).clamp(1, cc), vec![], vec![]);
        for p in 0..=cc {
            let r = self.chunk(if p < t { l[0].chunks(CH).nth(p) } else { l[1].chunks(CH).nth(cc - p) }.unwrap_or(&[]));
            ws.extend(r.0);
            x.push(r.1)
        }
        let (s, u) = (self.me(), unary(self.c, cc, t - 1));
        let b: Vec<Kv> = (0..=cc).map(|p| if p == 0 { Kv::default() } else { self.c.mulk(&s, &u[p - 1]) }).collect();
        let (mut top, mut rt) = ([vec![x[0].to_vec()], vec![x[cc].to_vec()]], [vec![], vec![]]);
        for h in 0..d {
            let (n, e, mut y) = (cc >> h, self.c.cd(&em(h)), vec![]);
            for p in 0..=n / 2 {
                let mut g = vec![];
                if 2 * p < n {
                    g.push((b[2 * p + 1 << h].xor(&s), &x[2 * p + 1]))
                }
                if p > 0 {
                    g.push((b[2 * p - 1 << h].clone(), &x[2 * p - 1]))
                }
                let at = place(); // the right child of a node
                let r = val(g.iter().find(|q| q.0.v() == 1).map_or(&e, |q| q.1));
                let (w, o) = self.h("nd", &[W(&x[2 * p]), N(&if self.tie || !on { r.to_vec() } else { lies_at(at, &r) })]);
                let r = dv(&w[4..]);
                g.push((s.clone(), &r));
                if self.tie {
                    for q in [0..3, 3..4] {
                        let f: Vec<Fv> = g.iter().map(|z| pk3(&xor(z.1, &e)[q.clone()])).collect();
                        here_at(at, self.c, |c| c.dot_is(&g.iter().map(|z| z.0.f()).zip(&f).collect::<Vec<_>>(), &Fv::default()))
                    }
                }
                if p == 0 {
                    rt[0].push(r.clone())
                }
                if p == n / 2 {
                    rt[1].push(r)
                }
                y.push(o)
            }
            x = y;
            top[0].push(x[0].to_vec());
            top[1].push(x[n / 2].to_vec())
        }
        let mut flat = Kv::default();
        let nm = [0, 1].map(|i| {
            let (r, u) = self.pick(if on { depth(l[i].len()) } else { d }, &top[i]);
            if i == 0 {
                flat = u[0].clone()
            }
            for h in 0..d {
                let e = self.c.cd(&em(h));
                self.tie(&u[h], &rt[i][h], &e)
            }
            let q = iw(&[kind, &num(&hot(&u))]);
            self.h("list", &[W(&q), W(&r)]).1
        });
        (nm, ws, flat)
    }
    #[track_caller]
    fn out(&mut self, t: u64, n: &[&Kv], w: [&[Kv]; 5]) {
        let mut v = vec![self.k(t)];
        v.extend(iw(n).into_iter().take(3));
        for x in w {
            let n = v.len() + 4;
            assert!(x.len() <= 4);
            v.extend_from_slice(x);
            v.resize(n, Kv::default())
        }
        self.outv(&v)
    }
    #[track_caller]
    fn outv(&mut self, v: &[Kv]) {
        if self.tie {
            let o = self.o.clone();
            self.eq(&o, v)
        } else if self.on() {
            self.out = vals(v).try_into().unwrap();
            self.out[1] = lie(self.out[1])
        }
    }
    fn extra(&mut self, e: &[Kv]) {
        let mut v = e.to_vec();
        v.resize(20, Kv::default());
        self.ex.push((self.mask, v))
    }
    /** the words that the selected row adds to its lists */
    #[track_caller]
    fn added(&mut self, ex: &[(u64, Vec<Kv>)]) -> Vec<Kv> {
        let mut v = ex.iter().find(|x| x.0 & self.act != 0).map_or(vec![0; 20], |x| vals(&x.1));
        v[0] = lie(v[0]);
        let q: Vec<Kv> = v.into_iter().map(|x| self.c.word(x)).collect();
        for x in ex {
            self.mask = x.0;
            self.eq(&q, &x.1)
        }
        q
    }
    /** (ak, nk), pk, cm, v, mk from d[i..i+4] = ak, nk, rcm, psi; n[j] = v */
    fn note(&mut self, w: &Wt, i: usize, j: usize) -> (Vec<Kv>, Dv, Dv, Kv, Dv) {
        let (q, pk) = self.h("pk", &[N(&w.d(i)), N(&w.d(i + 1))]);
        let (t, cm) = self.h("cm", &[N(&w.d(i + 2)), W(&pk), N(&[w.n(j)]), A::Z(3), N(&w.d(i + 3))]);
        self.lec(&t[8], MAXV);
        self.nz(&cm);
        let mk = self.h("mk", &[W(&t[..4]), W(&q[4..]), W(&cm)]).1;
        (q, pk, cm, t[8].clone(), mk)
    }
    /** nf_e, nf_e+1; dg tests again that they are nonzero */
    fn nfs(&mut self, mk: &[Kv], e: &Kv) -> [Dv; 2] {
        let o = self.k(1);
        let f = add(self.c, e, &o);
        self.lec(e, ELAST - 1);
        [e, &f].map(|x| {
            let h = self.h("nf", &[W(mk), W(&iw(&[x]))]).1;
            self.nz(&h);
            h
        })
    }
    /** d from rk and the pair (ascending, by a bit) */
    fn dg(&mut self, rk: &[Kv], p: &[Kv], q: &[Kv]) -> Dv {
        self.nz(p);
        self.nz(q);
        let b = self.c.flag(bytes(&vals(p)) > bytes(&vals(q)));
        let g = gate(self.c, &b, &xor(p, q));
        let t = self.t.clone();
        self.h("dg", &[W(rk), W(&t), W(&xor(p, &g)), W(&xor(q, &g))]).1
    }
    fn spend(&mut self, th: &Dg, cm: &[Kv], ak: &[Kv], p: &[Kv], q: &[Kv]) -> Dv {
        let al = self.h("sp", &[N(th), W(cm)]).1;
        let rk = self.h("rk", &[W(&al), W(ak)]).1;
        self.dg(&rk, p, q)
    }
    /** d and v of an output from theta, (rcm, pk, v), au; psi = t */
    fn output(&mut self, th: &Dg, n: A, au: &Dg) -> (Dv, Kv) {
        let (t, al) = self.h("ou", &[N(th), n, A::Z(3)]);
        let rk = self.h("rk", &[W(&al), N(au)]).1;
        let ps = self.t.clone();
        let [cm, pad] = [("cm", &ps[..]), ("pad", &rk)].map(|g| self.h(g.0, &[W(&t[4..]), W(g.1)]).1);
        (self.dg(&rk, &cm, &pad), t[12].clone())
    }
    /** f, w, vBal + MAX from d[i..i+3] = pk, rcm, au; n[j..j+6] = w, fee, vBal, e, emax, feemax */
    fn fee(&mut self, w: &Wt, i: usize, j: usize) -> (Dv, Kv, Kv) {
        let (q, r) = self.h("fb", &[N(&w.d(i)), N(&w.d(i + 1))]);
        let (a, x) = self.h("fm", &[N(&fmw(w.n(j), w.n(j + 5), w.n(j + 4))[..3]), A::Z(1), W(&r)]);
        let fcw = self.h("fcw", &[W(&x), N(&w.d(i + 2))]).1;
        let (fee, vb, mx) = (self.c.word(w.n(j + 1)), self.c.word(w.n(j + 2)), self.k(MAXV));
        let (ch, u) = (sub(self.c, &a[0], &fee), add(self.c, &vb, &mx));
        self.le(&fee, &a[1]);
        self.le(&a[1], &a[0]);
        self.le(&a[0], &mx);
        self.lec(&u, 2 * MAXV);
        let (g, y) = self.h("cg", &[W(&q[4..]), N(&[w.n(j + 3)]), A::Z(3)]);
        self.le(&g[4], &a[2]);
        self.lec(&a[2], ELAST);
        let t = self.t.clone();
        let cm = self.h("cm", &[W(&y), W(&q[..4]), W(&iw(&[&ch])), W(&t)]).1;
        self.nz(&cm);
        (self.h("fee", &[W(&fcw), W(&iw(&[&fee])), W(&cm), W(&iw(&[&vb])), W(&g[4..]), W(&t)]).1, a[0].clone(), u)
    }
    /** (lo, hi) + MAX = rhs mod 2^72, rhs below 2^64 */
    #[track_caller]
    fn net(&mut self, lo: &Kv, hi: &Kv, rhs: &Kv) {
        let (mx, z, f) = (self.k(MAXV), Kv::default(), self.k(255));
        let (a, co, _) = self.c.alu(lo, &mx, &z);
        let h = self.c.alu(hi, &z, &co).0;
        let h = self.c.and(&h, &f);
        self.eq(&[a, h], &[rhs.clone(), z])
    }
    /** the node over x and its sibling y, with x on side s; the side bit */
    #[track_caller]
    fn first(&mut self, t: S, x: &[Kv], (s, y): (u64, Dg)) -> (Dv, Kv) {
        let v = if self.tie || !self.on() { vals(x) } else { lies_at(place(), &vals(x)) };
        let (q, h) = self.h(t, &[N(&if s == 1 { [&y[..], &v] } else { [&v[..], &y] }.concat())]);
        let (b, g) = self.side(s, &q);
        self.eq(&xor(&q[..4], &g), x);
        (h, b)
    }
    fn side(&mut self, s: u64, q: &[Kv]) -> (Kv, Vec<Kv>) {
        let b = self.c.flag(s == 1);
        let g = gate(self.c, &b, &xor(&q[..4], &q[4..]));
        (b, g)
    }
    /** the root exactly n levels above x != em; side bits */
    fn above(&mut self, t: S, x: &[Kv], p: &[(u64, Dg)], n: usize) -> (Vec<Kv>, Vec<Kv>) {
        let e = self.c.cd(&empty());
        self.nz(&xor(x, &e));
        let (h, b) = self.first(t, x, p.first().copied().unwrap_or_default());
        let (o, r) = self.climb(t, &h, p.get(1..).unwrap_or(&[]), n - 1);
        (o[n - 1].clone(), [vec![b], r].concat())
    }
    /** the target t: H_zb(T) for the span root T = ch[2], or (kind 1) the free word ch[1]; gives (0, 0, H_zb(T) + t, T), whose third word every path zeroes */
    fn anchor(&mut self, w: &Mem) -> (Vec<Kv>, Dv) {
        let mut v = w.ch.concat();
        v.resize(12, 0);
        let r = self.h("zb", &[N(&v[8..12])]);
        let t = self.c.digest(&if w.kind == 1 { v[4..8].try_into().unwrap() } else { val(&r.1) });
        ([zk(8), xor(&r.1, &t), r.0].concat(), t)
    }
    /** a lies under the span of the target or (same) is the target */
    fn lift(&mut self, a: &[Kv], q: &(Vec<Kv>, Dv), p: &[(u64, Dg)], same: bool) {
        let r = self.above("ys", a, p, DS).0;
        let mut it = vec![[&xor(&r, &q.0[12..])[..], &q.0[8..12]].concat()];
        if same {
            it.push([xor(a, &q.1), zk(4)].concat())
        }
        let n = it.len();
        let t = self.pick((0..n).find(|i| it[*i].iter().all(|x| x.v() == 0)).unwrap_or(0), &it[..n]).0;
        self.eq(&t, &zk(8))
    }
    /** leaf ch = (z, z') of the file of e; (lo, e, root), hi */
    fn look(&mut self, x: &[Kv], absent: bool, lo: A, e: A, w: &Mem) -> (Vec<Kv>, Dv) {
        let mut v = w.ch.concat();
        v.resize(12, 0);
        let (q, h) = self.h("yl", &[N(&v[..8])]);
        let o = self.climb("yf", &h, &w.up, FD).0;
        let (r, one) = (self.pick(w.up.len(), &o).0, self.k(1));
        if absent {
            let g = [self.c.less(&q[..4], x), self.c.less(x, &q[4..])];
            self.eq1(&g[0], &one);
            self.eq1(&g[1], &one)
        } else {
            self.eq(x, &q[..4]);
            self.nz(x)
        }
        let t = {
            let (t, h) = self.h("ez", &[N(&v[8..12]), e, A::Z(3), W(&r), lo]);
            let f = add(self.c, &t[4], &one);
            ([&t[12..], &t[4..12]].concat(), self.h("ep", &[W(&h), W(&iw(&[&f]))]).1)
        };
        self.lec(&t.0[4], ELAST - 1);
        t
    }
    fn one_chunk(&mut self, v: &[&[Kv]]) -> Dv {
        let v = v.concat();
        let h = self.h("ch", &[W(&v), A::Z(4 * CH - v.len())]).1;
        let q = iw(&[&self.k(ACT)]);
        self.h("list", &[W(&q), W(&h)]).1
    }
}
const SUMS: S = "SpendRoot OutputRoot ActSum FeeJoin FeeStart AuthWalk AuthJoin JoinClose Close Gather Gather1 PayAct LiftGather";
pub const LINKS: usize = 5;
pub fn epochs(p: Par) -> usize {
    (p.nb - 1) / 2
}
fn program(m: &mut M, w: &Wt, l: &[Kv], r: &[Kv]) {
    let (lw, rw, e, z, one) =
        (|i: usize| &l[4 + 4 * i..8 + 4 * i], |i: usize| &r[4 + 4 * i..8 + 4 * i], &[][..], Kv::default(), m.k(1));
    let (dm, mm) = (Mem::default(), |i: usize| w.m.get(i));
    let re1 = add(m.c, &r[1], &one);
    m.t = m.c.digest(&w.t).to_vec();
    // lists: mem Y + mem D = mem L + mem R + extra words
    let sw = m.sel(ms("Close Gather Gather1 LiftGather"));
    let kd = m.k(ACT).xor(&sw.scale(ACT ^ WD));
    let eps: Vec<Kv> = (0..4)
        .map(|i| {
            let f = |k| name(k, &[])[i];
            m.k(f(ACT)).xor(&sw.scale(f(ACT) ^ f(WD)))
        })
        .collect();
    m.at(SUMS, 0);
    let ([y, dr], yw, flat) = m.pair(&kd, &w.y);
    let ([nl, nr], xw, ..) = m.pair(&kd, &w.x);
    let t0 = m.pos;
    m.mask &= !ms("Gather Gather1 LiftGather");
    m.eq(&dr, &eps);
    let f = ms("SpendRoot OutputRoot FeeStart Close");
    m.mask = f;
    m.eq(&nl, &eps);
    m.eq1(&flat, &one);
    m.eq(&yw[4..64], &zk(60));
    m.mask = ms(SUMS) & !f;
    m.eq(&nl, lw(2));
    let f = ms("ActSum AuthJoin JoinClose Gather LiftGather");
    m.mask = f;
    m.eq(&nr, rw(2));
    m.extra(e);
    m.mask = ms(SUMS) & !f;
    m.eq(&nr, &eps);
    // ranges and segments
    let (r0, a, ep, b) = (m.c.digest(&w.d(2)), m.c.digest(&w.d(4)), m.c.word(w.n(0)), m.c.flag(w.n(0) == 1));
    m.at("RangeEmpty", 0);
    m.out(RANGE, &[], [e; 5]);
    m.at("RangeSub", 0);
    let (q, x) = m.h("rn", &[N(&w.d(0)), N(&w.d(1))]);
    m.eq(&x, lw(2));
    let g = gate(m.c, &b, &xor(&q[..4], &q[4..]));
    m.out(RANGE, &[], [e, e, &xor(&q[..4], &g), e, e]);
    m.at("RangeStart", 0);
    let x = m.h("rl", &[W(l)]).1;
    m.out(RANGE, &[], [e, e, &x, e, e]);
    m.at("RangeJoin", 0);
    let x = m.h("rn", &[W(lw(2)), W(rw(2))]).1;
    m.out(RANGE, &[], [e, e, &x, e, e]);
    m.at("RangeOpen", 0);
    let (q, x) = m.h("rl", &[N(&(0..6).flat_map(|i| w.d(i)).collect::<Vec<_>>())]);
    let o = m.climb("rn", &x, &w.up, 40).0;
    let x = m.pick(w.up.len(), &o).0;
    m.eq(&x, lw(2));
    let t = m.k(SEG);
    m.eq1(&q[0], &t);
    m.outv(&q);
    let ne = epochs(m.p);
    m.at("ClearJoin", 0);
    m.eq(&[lw(1), &l[2..3]].concat(), &[rw(0), &r[1..2]].concat());
    let mut o = vec![[&m.h("s0", &[W(&r[1..2]), A::Z(3)]).1[..], lw(2)].concat()];
    for i in 0..ne {
        let (q, s) = m.h("sq", &[W(&o[i][..4]), N(&w.d(i))]);
        let t = m.h("sq", &[W(&o[i][4..]), W(&q[4..])]).1;
        o.push([s, t].concat())
    }
    let (t, u) = m.pick(w.d.len(), &o);
    let n = add(m.c, &r[1], &num(&hot(&u)));
    m.eq(&[&t[..4], &[n]].concat(), &[rw(2), &r[2..3]].concat());
    m.out(SEG, &[&l[1], &r[2]], [lw(0), rw(1), &t[4..], e, e]);
    // notes
    m.at("NoteStart", 0);
    let (_, pk, cm, v, mk) = m.note(w, 0, 0);
    m.out(SECRET, &[&z, &v], [&cm, &cm, &pk, &mk, e]);
    m.at("Bind", 0);
    let mut o = vec![[&m.h("s0", &[W(&l[1..2]), A::Z(3)]).1[..], &l[1..2]].concat()];
    for i in 0..ne {
        let f = m.h("nf", &[W(rw(3)), W(&o[i][4..]), A::Z(3)]).1;
        let (s, n) = (m.h("sq", &[W(&o[i][..4]), W(&f)]).1, add(m.c, &o[i][4], &one));
        o.push([&s[..], &[n]].concat())
    }
    let t = pick(m.c, &hot(&u), &o);
    m.eq(&t, &[lw(2), &l[2..3]].concat());
    m.out(CLEAR, &[&l[1], &l[2], &r[1]], [lw(0), lw(1), rw(0), rw(1), e]);
    m.at("LiveOpen", 0);
    let (x, n) = m.mem(mm(0).unwrap_or(&dm), TG);
    m.eq(&x, lw(1));
    let eb = &ep;
    let h = m.h("st", &[N(&w.d(0)), W(&iw(&[eb])), W(&n)]).1;
    m.out(LIVE, &[eb], [e, &h, lw(0), e, e]);
    m.at("LiveExtend", 0);
    m.eq(lw(1), rw(0));
    m.at("LiveCross", 0);
    m.eq1(&r[2], &re1);
    let h = m.h("ep", &[W(lw(1)), W(&r[2..3]), A::Z(3)]).1;
    m.eq(&h, rw(1));
    m.at("LiveExtend LiveCross", 0);
    m.eq(&[&l[1..2], lw(2)].concat(), &[&r[1..2], rw(2)].concat());
    m.out(LIVE, &[&r[2]], [e, rw(1), lw(2), e, e]);
    m.at("SpendAttach", 0);
    m.eq(lw(2), rw(0));
    m.lec(&r[2], MAXV);
    let f = m.nfs(rw(3), &l[1]);
    m.out(SPH, &[&r[2]], [&f[0], lw(1), lw(2), rw(2), &f[1]]);
    // actions, fee
    m.at("SpendRoot", t0);
    let (q, pk) = m.h("pk", &[N(&w.d(0)), N(&w.d(1))]);
    m.eq(&pk, lw(3));
    let d = m.spend(&w.d(2), lw(2), &q[..4], lw(0), lw(4));
    m.extra(&d);
    m.out(ACTS, &[&l[1]], [e, lw(1), &y, e, e]);
    m.at("OutputAttach", 0);
    m.lec(&ep, MAXV);
    m.out(OUH, &[&ep], [&r0, &a, e, e, e]);
    m.at("OutputRoot", t0);
    let d = m.output(&w.d(0), W(&[&l[4..12], &l[1..2]].concat()), &w.d(1)).0;
    m.extra(&d);
    let f = m.k(!0);
    let (lo, co, _) = m.c.alu(&z, &l[1].xor(&f), &one);
    m.out(ACTS, &[&lo, &co.xor(&one).scale(255)], [e, &a, &y, e, e]);
    m.at("ActSum Gather SpendTwo", 0);
    m.eq(lw(1), rw(1));
    m.at("ActSum", t0);
    let (lo, co, _) = m.c.alu(&l[1], &r[1], &z);
    let (h, f) = (m.c.alu(&l[2], &r[2], &co).0, m.k(255));
    let h = m.c.and(&h, &f);
    m.out(ACTS, &[&lo, &h], [e, lw(1), &y, e, e]);
    m.at("FeeJoin FeeStart", t0);
    let (f, fm, u) = m.fee(w, 0, 0);
    m.extra(&f);
    m.at("FeeJoin", 0);
    let s = add(m.c, &u, &fm);
    m.net(&l[1], &l[2], &s);
    m.out(BUN, &[], [e, lw(1), &y, e, e]);
    m.at("FeeStart", 0);
    let mx = m.k(MAXV);
    m.eq(&[fm, u], &[z.clone(), mx.clone()]);
    m.out(BUN, &[], [e, &a, &y, e, e]);
    // approvals: d = avk, m, cursor, then (rest, opening, beta) a link; n = place, from a walk, links, done, kinds
    m.at("AuthWalk", t0);
    let (q, s0) = m.h("as", &[N(&[w.d(0), w.d(1), w.d(2)].concat()), N(&[w.n(0)]), A::Z(3)]);
    let (s1, b) = (m.h("aw", &[W(&q[..12])]).1, m.c.flag(w.n(1) == 1));
    let g = gate(m.c, &b, &xor(&s0, &s1));
    m.eq(&xor(&s0, &g), lw(3));
    let (u, s, mut cur, mut ex) =
        (unary(m.c, LINKS, (w.n(2) as usize).clamp(1, LINKS) - 1), m.me(), vec![q[8..12].to_vec()], vec![]);
    for i in 0..LINKS {
        let (k, lv) = (m.c.flag(w.n(4 + i) == 1), if i == 0 { one.clone() } else { u[i - 1].xor(&one) });
        let au = m.h("ak", &[W(&q[..4]), N(&w.d(5 + 3 * i))]).1;
        let x = m.h2(&k, "rk", "fcw", &[N(&w.d(4 + 3 * i)), W(&au)]).1;
        let (t, h) = m.h("c", &[N(&w.d(3 + 3 * i)), W(&iw(&[&k])), W(&x)]);
        let (rt, g) = (m.h2(&k, "au", "af", &[W(&x), W(&q[4..8])]).1, m.c.mulk(&s, &lv));
        m.tie(&g, &h, &cur[i]);
        cur.push(t[..4].to_vec());
        ex.extend(gate(m.c, &lv, &rt))
    }
    m.extra(&ex);
    let t = pick(m.c, &hot(&u), &cur[1..]);
    let (h, b, c0) = (m.h("aw", &[W(&q[..8]), W(&t)]).1, m.c.flag(w.n(3) == 1), m.c.cd(&hx("c0", &[&Z])));
    let g = m.c.mulk(&s, &b);
    m.tie(&g, &t, &c0);
    let g = nz_unless(m.c, &b, &xor(&t, &c0));
    m.eqf(&g, b.xor(&one).f());
    let h = gate(m.c, &b.xor(&one), &h);
    m.out(AUTHS, &[], [e, e, &y, &h, lw(4)]);
    m.at("AuthJoin JoinClose", 0);
    m.eq(rw(3), &zk(4));
    let g = m.c.less(lw(3), rw(4));
    m.eq1(&g, &one);
    m.at("AuthJoin", 0);
    m.out(BUN, &[], [e, lw(1), &y, rw(4), e]);
    m.at("Close", t0);
    let h = m.h("wd", &[W(lw(2))]).1;
    m.extra(&h);
    m.at("Gather1", 0);
    m.extra(e);
    m.at("Close Gather Gather1 LiftGather", 0);
    m.out(STAMP, &[], [e, lw(1), &y, e, e]);
    m.at("IdStamp IdBun IdAct IdAuths IdRange", 0);
    m.outv(l);
    // fused: lift of the right child, Gather
    m.at("LiftGather", t0);
    let q = m.anchor(mm(0).unwrap_or(&dm));
    m.eq(&q.1, lw(1));
    m.lift(rw(1), &q, &w.up, false);
    // fused: AuthJoin, Close
    m.at("JoinClose", t0);
    let h = m.h("wd", &[W(&y)]).1;
    let h = m.h("ch", &[W(&h), A::Z(60)]).1;
    let q = iw(&[&m.k(WD)]);
    let h = m.h("list", &[W(&q), W(&h)]).1;
    m.out(STAMP, &[], [e, lw(1), &h, e, e]);
    // two outputs (d 4 each: rcm, pk, theta, au) and the fee
    let outs = |m: &mut M, i: usize, j: usize| {
        let (mut ds, mut s) = (vec![], Kv::default());
        for k in 0..2 {
            let (d, v) = m.output(
                &w.d(i + 4 * k + 2),
                N(&[&w.d(i + 4 * k)[..], &w.d(i + 4 * k + 1), &[w.n(j + k)]].concat()),
                &w.d(i + 4 * k + 3),
            );
            m.lec(&v, MAXV);
            ds.extend(d);
            s = if k == 0 { v } else { add(m.c, &s, &v) }
        }
        let (f, fm, u) = m.fee(w, i + 8, j + 2);
        ds.extend(f);
        let u = add(m.c, &u, &fm);
        (ds, add(m.c, &s, &u))
    };
    // fused: two synced notes at one anchor to an Act; then lift, outputs, fee
    m.at("SpendTwo", 0);
    let (mut ds, mut s) = (vec![], z.clone());
    for (i, sp) in [l, r].into_iter().enumerate() {
        let (q, _, cm, v, mk) = m.note(w, 6 * i, 2 * i);
        m.eq(&cm, &sp[12..16]);
        let f = m.nfs(&mk, &sp[1]);
        ds.extend(m.spend(&w.d(6 * i + 5), &cm, &q[..4], &f[0], &f[1]));
        s = add(m.c, &s, &v)
    }
    let h = m.one_chunk(&[&ds]);
    m.out(ACTS, &[&s], [e, lw(1), &h, e, e]);
    m.at("PayAct", t0);
    let to = {
        let q = m.anchor(mm(0).unwrap_or(&dm));
        m.lift(lw(1), &q, &w.up, true);
        q.1.to_vec()
    };
    let (o, t) = outs(m, 0, 0);
    m.net(&l[1], &l[2], &t);
    m.extra(&o);
    m.out(BUN, &[], [e, &to, &y, e, e]);
    {
        let (g, x) = (|i: usize| mm(i).unwrap_or(&dm), m.c.digest(&w.d(0)));
        m.at("ClearOpen ClearExtend", 0);
        let (q, hi) = m.look(&x, true, N(&w.d(1)), N(&[w.n(0)]), g(0));
        let (t1, e1) = (m.pos, add(m.c, &q[4], &one));
        m.at("ClearOpen", t1);
        let s = m.h("s0", &[W(&q[4..8])]).1;
        let s = m.h("sq", &[W(&s), W(&x)]).1;
        m.out(SEG, &[&q[4], &e1], [&q[..4], &hi, &s, e, e]);
        m.at("ClearExtend", t1);
        m.eq(&q[..5], &[lw(1), &l[2..3]].concat());
        let s = m.h("sq", &[W(lw(2)), W(&x)]).1;
        m.out(SEG, &[&l[1], &e1], [lw(0), &hi, &s, e, e]);
        m.at("OldLiveOpen", 0);
        let (hi, e1) = (m.look(lw(3), false, W(lw(0)), W(&l[1..2]), g(0)).1, add(m.c, &l[1], &one));
        m.eq(&[&hi[..], &[e1]].concat(), &[lw(1), &l[2..3]].concat());
        m.out(LIVE, &[&l[2]], [e, lw(1), lw(2), e, e]);
        m.at("LiftAct LiftBun LiftStamp LiftLive PayNew PayMix PaySynced", 0);
        m.mask |= ms(CELL);
        let q = m.anchor(g(0));
        m.at("Shut", 0);
        let h = m.h("ez", &[W(lw(1)), W(&l[1..2]), A::Z(3), N(&w.d(0)), N(&w.d(1))]).1;
        m.out(LIVE, &[&l[1]], [e, &h, lw(2), e, e]);
        m.at("LiftAct LiftBun LiftStamp LiftLive", 2);
        m.lift(lw(1), &q, &w.up, false);
        m.outv(&[&l[..8], &q.1, &l[12..]].concat());
        // fused: two notes in, each new (born under the anchor) or a child Live lifted to it; two out; fee. d 6 an input: ak, nk, rcm, psi, position before, theta; n 2 an input: v, epoch of birth; m[0] the anchor, m[1 + i] the paths
        let (all, mut ds, mut s, mut at) = ("PayNew PayMix PaySynced", vec![], mx.clone(), 1);
        for (i, (sp, new, old)) in [(l, "PayNew", "PayMix PaySynced"), (r, "PayNew PayMix", "PaySynced")].into_iter().enumerate()
        {
            m.at(all, at);
            let (k, _, cm, v, mk) = m.note(w, 6 * i, 2 * i);
            let e0 = m.c.word(w.n(2 * i + 1));
            let ee = m.c.word(if ms(new) & m.act == 0 { sp[1].v() } else { e0.v() });
            let f = m.nfs(&mk, &ee);
            ds.extend(m.spend(&w.d(6 * i + 5), &cm, &k[..4], &f[0], &f[1]));
            s = add(m.c, &s, &v);
            at = m.pos;
            m.at(old, at);
            m.eq(&[&cm[..], &[ee.clone()]].concat(), &[&sp[12..16], &sp[1..2]].concat());
            m.lift(&sp[8..12], &q, &g(1 + i).up, true);
            m.at(new, at);
            {
                let (x, n) = m.mem(g(3 + i), TG);
                m.eq(&[&x[..], &[ee]].concat(), &[&cm[..], &[e0.clone()]].concat());
                let h = m.h("st", &[N(&w.d(6 * i + 4)), W(&iw(&[&e0])), W(&n)]).1;
                m.lift(&h, &q, &g(1 + i).up, false);
                at = m.pos
            }
        }
        m.at(all, at);
        let (o, t) = outs(m, 12, 4);
        m.eq1(&s, &t);
        let h = m.one_chunk(&[&ds, &o]);
        m.out(BUN, &[], [e, &q.1, &h, e, e]);
        // fused cell: four slots, n[8 + i] = 0 idle, 1 spend, 2 output (slot 0 live; a child Live feeds slot 0 or 1); their roots go before the 12 words x[0] of a child Act. d, n as the release's slots; m[1 + i] = list path, jn = path under T
        m.at(CELL, 1);
        {
            let (me, ac, mut ds, mut si, mut so) = (m.me(), m.sel(ms("CellA CellAS")), vec![], Kv::default(), Kv::default());
            for i in 0..4 {
                let (kl, kr) = (m.sel(if i == 0 { ms("CellS CellSS") } else { 0 }), m.sel([ms("CellAS"), ms("CellSS"), 0, 0][i]));
                let (h, j) = (hot(&unary(m.c, 3, if m.on() { w.n(8 + i).min(2) as usize } else { 0 })), 7 * i);
                let (inn, out, kd) = (m.c.mulk(&me, &h[1]), m.c.mulk(&me, &h[2]), kl.xor(&kr));
                if i == 0 {
                    m.no(&h[0])
                }
                let ((k, pk), (t, cm)) = (
                    m.h("pk", &[N(&w.d(j)), N(&w.d(j + 1))]),
                    m.h("cm", &[N(&w.d(j + 2)), N(&w.d(j + 3)), N(&[w.n(2 * i)]), A::Z(3), N(&w.d(j + 4))]),
                );
                let u = iw(&[&m.c.word(w.n(2 * i + 1))]);
                let mk = m.h("mk", &[W(&t[..4]), W(&k[4..]), W(&cm)]).1;
                m.lec(&t[8], MAXV);
                m.lec(&u[0], ELAST);
                m.nz(&cm);
                m.tie(&inn, &pk, &t[4..8]);
                let (x, y) = m.mem(g(1 + i), TG);
                let mut s5 = [&m.h("st", &[N(&w.d(j + 5)), W(&u), W(&y)]).1[..], &u[..1]].concat();
                m.tie(&inn.xor(&kd), &x, &cm);
                if i < 2 {
                    m.tie(&kd, &[inn.clone()], &[one.clone()]);
                    for (b, c) in [(&kl, l), (&kr, r)].into_iter().skip(i) {
                        m.tie(b, &cm, &c[12..16]);
                        let y = gate(m.c, b, &xor(&s5, &[&c[8..12], &c[1..2]].concat()));
                        s5 = xor(&s5, &y)
                    }
                }
                let y = gate(m.c, &inn, &xor(&s5[..4], &q.1));
                m.lift(&xor(&y, &q.1), &q, &g(1 + i).jn, true);
                let f = m.nfs(&mk, &s5[4]);
                let (th, al) = m.h("sp", &[N(&w.d(j + 6)), W(&cm)]);
                let ao = m.h("ou", &[W(&th[..4]), W(&t[..12])]).1;
                let y = gate(m.c, &out, &xor(&al, &ao));
                let rk = m.h("rk", &[W(&xor(&al, &y)), W(&k[..4])]).1;
                let pad = m.h("pad", &[W(&t[..12]), W(&rk)]).1;
                let v = f.concat();
                let y = gate(m.c, &out, &xor(&v, &[&cm[..], &pad].concat()));
                let (v, y) = (xor(&v, &y), m.t.clone());
                m.tie(&out, &y, &t[12..]);
                let y = m.dg(&rk, &v[..4], &v[4..]);
                ds.extend(gate(m.c, &inn.xor(&out), &y));
                let (a, b) = (m.c.mulk(&inn, &t[8]), m.c.mulk(&out, &t[8]));
                si = add(m.c, &si, &a);
                so = add(m.c, &so, &b)
            }
            let y = gate(m.c, &ac, &xor(lw(1), &q.1));
            m.lift(&xor(&y, &q.1), &q, &w.up, true);
            let mut v = w.x[0].concat();
            v.resize(48, 0);
            let (t, h) = m.h("ch", &[N(&v), A::Z(16)]);
            let k = iw(&[&m.k(ACT)]);
            let h = m.h("list", &[W(&k), W(&h)]).1;
            let (en, nt) = (m.c.cd(&name(ACT, &[])), gate(m.c, &ac, &l[1..3]));
            m.tie(&ac, &h, lw(2));
            m.tie(&me.xor(&ac), &h, &en);
            let (h, ones, ff, e0) = (m.one_chunk(&[&ds, &t[..48]]), m.k(!0), m.k(255), Kv::default());
            let (lo, c1, _) = m.c.alu(&nt[0], &si, &e0);
            let (lo, c2, _) = m.c.alu(&lo, &so.xor(&ones), &one);
            let y = m.c.alu(&nt[1], &ff, &c1).0;
            let y = m.c.alu(&y, &e0, &c2).0;
            let y = m.c.and(&y, &ff);
            m.out(ACTS, &[&lo, &y], [e, &q.1, &h, e, e])
        }
    }
    // the added words and lists L, R are switched onto lists Y, D and five zeros
    let ex = std::mem::take(&mut m.ex);
    assert!(
        ex.iter().fold(0, |s, x| {
            assert!(s & x.0 == 0);
            s | x.0
        }) == ms(SUMS)
    );
    if !m.tie {
        return;
    }
    let q = m.added(&ex);
    let g = m.sel(ms(SUMS));
    crate::network::net(m.c, Some(g), &[&xw[..], &q].concat(), &yw, 9, 1);
    // ranges of the new header
    let o = m.o.clone();
    m.at("ClearJoin Bind LiveOpen LiveExtend LiveCross", 0);
    m.lec(&o[1], ELAST);
    m.at("ClearJoin Bind", 0);
    m.lec(&o[2], ELAST);
}
fn new<'a>(c: &'a mut Cx, p: Par, w: &Wt, tie: bool) -> M<'a> {
    M {
        c,
        p,
        tie,
        act: 1 << w.k,
        mask: 0,
        pos: 0,
        last: Z,
        plan: (0..p.nb).map(|_| vec![]).collect(),
        val: vec![None; p.nb],
        wr: vec![],
        s: vec![],
        sel: Default::default(),
        eqs: Default::default(),
        o: vec![],
        out: [0; 24],
        ex: vec![],
        t: vec![],
    }
}
/** the header that the row gives, and the calls each row uses */
pub fn eval(p: Par, w: &Wt) -> (Hd, Vec<usize>) {
    let mut n = Cx::native();
    let (l, r) = (w.l.map(|x| n.ck(x)), w.r.map(|x| n.ck(x)));
    let mut a = new(&mut n, p, w, false);
    program(&mut a, w, &l, &r);
    (a.out, (0..KINDS.len()).map(|k| a.plan.iter().flatten().filter(|u| u.mask >> k & 1 == 1).count()).collect())
}
/** kid: both roots */
pub fn small(c: &mut Cx, p: Par, kid: &[Dv], w: &Wt) -> Dv {
    let mut n = Cx::native();
    let (l, r) = (w.l.map(|x| n.ck(x)), w.r.map(|x| n.ck(x)));
    let mut a = new(&mut n, p, w, false);
    program(&mut a, w, &l, &r);
    let (plan, vl, out) = (a.plan, a.val, a.out);
    rewind();
    let u = unary(c, KINDS.len(), w.k);
    let ((l, hl), (r, hr), (o, ho)) = (hi(c, "hd", &[N(&w.l)]), hi(c, "hd", &[N(&w.r)]), hi(c, "hd", &[N(&out)]));
    let mut m = new(c, p, w, true);
    (m.s, m.o) = (hot(&u), o);
    let all = (1u64 << KINDS.len()) - 1;
    for (i, (h, x)) in [(&hl, &l), (&hr, &r)].into_iter().enumerate() {
        let (mut t, ty) = (Kv::default(), |k: usize| [KINDS[k].1, KINDS[k].2][i]);
        m.mask = 0;
        for k in 0..KINDS.len() {
            if ty(k) > 0 {
                m.mask |= 1 << k;
                t.acc(&m.s[k].scale(ty(k)))
            }
        }
        m.eq(&[&h[..], &x[..1]].concat(), &[&kid[i][..], &[t]].concat());
        m.mask = all & !m.mask;
        m.eq(&kid[i], &zk(4))
    }
    for (q, us) in plan.iter().enumerate() {
        let (id, l0) = (cv("idle"), lf(0, 8));
        let or = |f: &dyn Fn(&Use) -> bool| us.iter().filter(|u| f(u)).fold(0, |s, u| s | u.mask);
        let (mp, mf, mu) = (or(&|u| u.key == Key::Prev), or(&|u| matches!(u.key, Key::Free(_))), or(&|u| u.path));
        let (mut k, mut f) = (m.c.cd(&id), m.k(l0));
        let (mut ks, mut fs): (BTreeMap<Dg, u64>, BTreeMap<u64, u64>) = Default::default();
        for u in us {
            if let Key::Tag(t) = u.key {
                *ks.entry(t).or_default() |= u.mask
            }
            if u.lf != l0 {
                *fs.entry(u.lf).or_default() |= u.mask
            }
        }
        for (t, s) in ks {
            let s = m.sel(s);
            for i in 0..4 {
                k[i].acc(&s.scale(t[i] ^ id[i]))
            }
        }
        for (t, s) in fs {
            f.acc(&m.sel(s).scale(t ^ l0))
        }
        let v = vl[q].unwrap_or((id, [0; 8], 0));
        let (b, pv) =
            (if mu > 0 { m.c.flag(v.2 == 1) } else { Kv::default() }, m.wr.last().map_or(Dv::default(), |x| x.1.clone()));
        let e = (mu > 0).then(|| (&pv, m.sel(mu).scale(12).xor(&b.scale(60))));
        let y = m.c.compress(
            &Kv::default(),
            &f,
            &std::array::from_fn(|j| {
                if j >= 4 {
                    In::New(v.1[j - 4])
                } else if mp | mf == 0 {
                    In::Wire(&k[j])
                } else {
                    In::New(v.0[j])
                }
            }),
            e,
        );
        if mp | mf > 0 {
            m.mask = all & !(mp | mf);
            m.eq_at(keys()[0], &y.0[..4], &k)
        }
        if mp > 0 {
            m.mask = mp;
            m.eq_at(keys()[1], &y.0[..4], &pv)
        }
        m.wr.push((y.0, y.1, b))
    }
    program(&mut m, w, &l, &r);
    // selectors are one-hot: eight equations of disjoint rows share a dot row
    let mut g: Vec<(u64, Kv, Vec<Fv>)> = std::mem::take(&mut m.eqs)
        .into_iter()
        .map(|(k, (a, mut b))| {
            b.extend(a.chunks(3).map(pk3));
            (k, m.sel(k), b)
        })
        .collect();
    while !g.is_empty() {
        g.sort_by_key(|x| (std::cmp::Reverse(x.2.len()), x.0));
        let (mut s, mut row) = (0, vec![]);
        for i in 0..g.len() {
            if g[i].0 & s == 0 && row.len() < 8 {
                s |= g[i].0;
                row.push(i)
            }
        }
        let n = row.iter().map(|i| g[*i].2.len()).min().unwrap();
        for _ in 0..n {
            let v: Vec<Fv> = row.iter().map(|i| g[*i].2.pop().unwrap()).collect();
            m.c.must_sum(&row.iter().zip(&v).map(|(i, x)| (g[*i].1.f(), x)).collect::<Vec<_>>(), &Fv::default())
        }
        g.retain(|x| !x.2.is_empty())
    }
    ho
}
