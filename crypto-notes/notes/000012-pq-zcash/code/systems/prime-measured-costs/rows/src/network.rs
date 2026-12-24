//! Net: an arbitrary-size Waksman network on 4-limb words, laid from both ends to the middle. A switch permutes two words, so both sides agree as multisets. No hash call, no coin.
use crate::gadgets::*;
/// a word and the length of its linear form
#[derive(Clone, Default)]
pub struct Wd(pub Dv, pub usize);
pub fn wds(v: &[Kv]) -> Vec<Wd> {
    v.chunks(4).map(|x| Wd(dv(x), 1)).collect()
}
/// g: gate of the middle (None: always); lim: longest form kept; k: copies that take the sub-networks (1: none)
pub struct Net {
    pub g: Option<Kv>,
    pub lim: usize,
    pub k: usize,
    q: Vec<(Kv, Kv, Kv)>,
    sub: Vec<(Vec<Wd>, Vec<Wd>, Vec<usize>)>,
}
/** input i goes to output p[i]: equal ranks */
pub fn matching(a: &[Wd], b: &[Wd]) -> Vec<usize> {
    let r = |v: &[Wd]| {
        let k: Vec<Dg> = v.iter().map(|x| val(&x.0)).collect();
        let mut i: Vec<usize> = (0..v.len()).collect();
        i.sort_by_key(|i| k[*i]);
        i
    };
    let mut p = vec![0; a.len()];
    for (i, j) in r(a).into_iter().zip(r(b)) {
        p[i] = j
    }
    p
}
/** 1: the lower half */
fn colour(p: &[usize]) -> Vec<u8> {
    let n = p.len();
    let (mut iv, mut c) = (vec![0; n], vec![2u8; n]);
    for i in 0..n {
        iv[p[i]] = i
    }
    for s in std::iter::once(if n % 2 == 1 { n - 1 } else { iv[n - 1] }).chain(0..n) {
        let mut i = s;
        while c[i] == 2 {
            c[i] = 1;
            if p[i] ^ 1 == n {
                break;
            }
            let j = iv[p[i] ^ 1];
            c[j] = 0;
            i = j ^ 1
        }
    }
    c
}
impl Net {
    pub fn new(g: Option<Kv>, lim: usize, k: usize) -> Net {
        Net { g, lim, k, q: vec![], sub: vec![] }
    }
    /** s x = y in K, three to a dot row */
    fn one(&mut self, c: &mut Cx, s: &Kv, x: Kv, y: Kv) {
        self.q.push((s.clone(), x, y));
        if self.q.len() == 3 {
            self.flush(c)
        }
    }
    fn flush(&mut self, c: &mut Cx) {
        if self.q.is_empty() {
            return;
        }
        let q = std::mem::take(&mut self.q);
        let x: Vec<Fv> = q.iter().zip([F::ONE, F::Y, F::Y2]).map(|(e, u)| e.1.f().scale(u)).collect();
        c.dot_is(
            &q.iter().zip(&x).map(|(e, x)| (e.0.f(), x)).collect::<Vec<_>>(),
            &pk3(&q.iter().map(|e| e.2.clone()).collect::<Vec<_>>()),
        )
    }
    /** (upper, lower) = (a, b), crossed or not; the f-th is fresh: f = x + s (a + b), x the shorter form; w hands out words */
    fn sw(
        &mut self,
        c: &mut Cx,
        a: &Wd,
        b: &Wd,
        s: Kv,
        f: usize,
        w: &mut dyn FnMut(&mut Cx, usize, u64) -> Kv,
        lim: usize,
    ) -> [Wd; 2] {
        let (x, d, sv) = (&[a, b][(b.1 < a.1) as usize].0, xor(&a.0, &b.0), s.v());
        let t: Dv = std::array::from_fn(|i| w(c, f, x[i].v() ^ kmul(sv, d[i].v())));
        let e = xor(x, &t);
        c.enforce(s.f(), &pk3(&d[..3]), &pk3(&e[..3]));
        self.one(c, &s, d[3].clone(), e[3].clone());
        self.one(c, &s, s.clone(), s.clone());
        let mut u = Wd(dv(&xor(&d, &t)), a.1 + b.1 + 1);
        if u.1 > lim {
            u = fresh(c, &u, 1 - f, w)
        }
        if f == 0 {
            [Wd(t, 1), u]
        } else {
            [u, Wd(t, 1)]
        }
    }
    fn same(&mut self, c: &mut Cx, a: &[Kv], b: &[Kv]) {
        for (x, y) in a.iter().zip(b) {
            match self.g.clone() {
                None => c.eqk(x, y),
                Some(g) => self.one(c, &g, x.xor(y), Kv::default()),
            }
        }
    }
    /** lv: levels still laid outside the copies; at: index among them */
    fn go(&mut self, c: &mut Cx, a: &[Wd], b: &[Wd], p: &[usize], lv: usize, at: usize) {
        let n = a.len();
        if n == 0 {
            return;
        }
        if n == 1 {
            return self.same(c, &a[0].0, &b[0].0);
        }
        if n == 2 {
            let sv = (p[0] == 1 && self.g.as_ref().is_none_or(|g| g.v() == 1)) as u64;
            let (s, d, e) = (c.word(sv), xor(&a[0].0, &a[1].0), xor(&a[0].0, &b[0].0));
            let (u, v) = (s.clone(), s.clone());
            match self.g.clone() {
                None => {
                    c.enforce(s.f(), &pk3(&d[..3]), &pk3(&e[..3]));
                    c.dot_is(&[(s.f(), &pk3(&[d[3].clone(), u]))], &pk3(&[e[3].clone(), v]));
                    self.same(c, &d, &xor(&b[0].0, &b[1].0))
                }
                Some(g) => {
                    let (y, z) = (xor(&d, &xor(&b[0].0, &b[1].0)), Kv::default());
                    c.dot_is(&[(s.f(), &pk3(&d[..3])), (g.f(), &pk3(&e[..3]))], &Fv::default());
                    c.dot_is(
                        &[(s.f(), &pk3(&[d[3].clone(), u])), (g.f(), &pk3(&[e[3].clone(), z.clone(), y[3].clone()]))],
                        &pk3(&[z, v]),
                    );
                    c.dot_is(&[(g.f(), &pk3(&y[..3]))], &Fv::default())
                }
            }
            return;
        }
        let (col, h, span) = (colour(p), n / 2, 1usize << lv >> 1);
        let mut co = vec![0; n];
        let (mut q, mut s): ([Vec<usize>; 2], [[Vec<Wd>; 2]; 2]) = ([vec![0; h], vec![0; n - h]], Default::default());
        for i in 0..n {
            co[p[i]] = col[i];
            q[col[i] as usize][i / 2] = p[i] / 2
        }
        // outside the copies: words come from the copies below, in turn; at the last such level both outputs are fresh
        for (e, (v, cl)) in [(a, &col), (b, &co)].into_iter().enumerate() {
            let w = |c: &mut Cx, i: usize, f: usize, x: u64| {
                if lv == 0 {
                    c.word(x)
                } else {
                    c.copy((2 * at + f) * span + i / 2 % span, |c| c.word(x))
                }
            };
            let m = h - (e == 1 && n % 2 == 0 && lv == 0) as usize;
            let bs: Vec<Kv> = (0..m)
                .map(|i| {
                    let x = (i % 2 ^ cl[2 * i] as usize != (v[2 * i + 1].1 < v[2 * i].1) as usize) as u64;
                    w(c, i, i % 2, x)
                })
                .collect();
            for (i, b) in bs.into_iter().enumerate() {
                let [x, y] = self.sw(
                    c,
                    &v[2 * i],
                    &v[2 * i + 1],
                    b,
                    i % 2,
                    &mut |c, f, x| w(c, i, f, x),
                    if lv == 1 { 0 } else { self.lim },
                );
                s[e][0].push(x);
                s[e][1].push(y)
            }
            if m < h {
                s[e][0].push(v[n - 2].clone())
            }
            if 2 * m < n {
                s[e][1].push(v[n - 1].clone())
            }
        }
        let [[a0, a1], [b0, b1]] = s;
        let [q0, q1] = q;
        for (f, (x, y, z)) in [(a0, b0, q0), (a1, b1, q1)].into_iter().enumerate() {
            if lv == 1 {
                self.sub.push((x, y, z))
            } else {
                self.go(c, &x, &y, &z, lv.saturating_sub(1), 2 * at + f)
            }
        }
    }
    pub fn run(&mut self, c: &mut Cx, a: &[Wd], b: &[Wd], p: &[usize]) {
        let lv = lg(self.k);
        assert!(a.len() == b.len() && (lv == 0 || a.len() % (2 * self.k) == 0));
        self.go(c, a, b, p, lv, 0);
        self.flush(c);
        for (i, (x, y, z)) in std::mem::take(&mut self.sub).into_iter().enumerate() {
            c.copy(i, |c| {
                self.go(c, &x, &y, &z, 0, 0);
                self.flush(c)
            })
        }
    }
}
fn fresh(c: &mut Cx, u: &Wd, f: usize, w: &mut dyn FnMut(&mut Cx, usize, u64) -> Kv) -> Wd {
    Wd(
        std::array::from_fn(|i| {
            let y = w(c, f, u.0[i].v());
            c.eqk(&y, &u.0[i]);
            y
        }),
        1,
    )
}
/** the words of a are those of b, zero words apart (the shorter side is filled with zeros) */
#[track_caller]
pub fn net(c: &mut Cx, g: Option<Kv>, a: &[Kv], b: &[Kv], lim: usize, k: usize) {
    let (mut a, mut b) = (wds(a), wds(b));
    if g.as_ref().is_none_or(|g| g.v() == 1) {
        entered(|| a.iter().map(|x| val(&x.0)).filter(|x| *x != Z).collect())
    }
    let n = a.len().max(b.len()).next_multiple_of(if k > 1 { 2 * k } else { 1 });
    let z = Wd(Dv::default(), (k > 1) as usize);
    a.resize(n, z.clone());
    b.resize(n, z);
    let p = if g.as_ref().is_none_or(|g| g.v() == 1) { matching(&a, &b) } else { (0..n).collect() };
    here(c, |c| Net::new(g, lim, k).run(c, &a, &b, &p))
}
