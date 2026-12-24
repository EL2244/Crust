//! The linear part of the view and the masks' share of the zerocheck, computed message by message.
use crate::gf::*;

pub const H: usize = 13;
pub const N: usize = H + 5;
pub const ETA: usize = H - 4;
pub const U: usize = 1 << H;
pub const SLOTS: usize = 256;
pub const TA: usize = 73;
pub const TB: usize = 75;
pub const LO: usize = 126;
pub const Z: usize = 127;
#[derive(Clone, Copy)]
pub struct Shape {
    pub word: usize,
    pub f: usize,
    pub g: usize,
    pub t: usize,
    pub delta: usize,
}
/// Entries of r, tau, rs and z are numbered from 1, as on the page: entry 0 is unused.
pub struct Challenges {
    pub r: Vec<F>,
    pub tau: Vec<F>,
    pub rs: Vec<F>,
    pub z: Vec<F>,
    pub r2: Vec<F>,
    pub lambda: F,
    pub batch: Vec<F>,
    pub y: W,
    pub gamma: W,
    pub rho: Vec<W>,
    pub queries: Vec<F>,
}
pub fn draw(s: &Shape, cantor: &[F], g: &mut Rng) -> Challenges {
    let q: std::collections::BTreeSet<usize> = (0..s.t).map(|_| g.next() as usize % (1 << s.delta)).collect();
    Challenges {
        r: g.fs(N + 1),
        tau: g.fs(N + 1),
        rs: g.fs(8 + H),
        z: g.fs(11),
        r2: g.fs(7),
        lambda: g.f(),
        batch: g.fs(7),
        y: W(g.f(), g.f()),
        gamma: W(g.f(), g.f()),
        rho: (0..(SLOTS / s.word).trailing_zeros()).map(|_| W(g.f(), g.f())).collect(),
        queries: q
            .iter()
            .map(|&x| (0..s.delta).fold(0, |a, i| if x >> i & 1 == 1 { a ^ cantor[i] } else { a }))
            .collect(),
    }
}
/// v_0 = 1 and v_i^2 + v_i = v_(i-1).
pub fn cantor(n: usize) -> Vec<F> {
    let map = Bits::new(&[(0..128).map(|i| square(1 << i, 1) ^ 1 << i).collect()]);
    let mut v = vec![1];
    for i in 1..n {
        v.push(weigh(&(0..128).map(|j| 1 << j).collect::<Vec<F>>(), &map.solve(&[v[i - 1]]).unwrap()))
    }
    v
}
/// The weights X_j(x) for j below 2^k.
pub fn novel(x: F, k: usize) -> Vec<F> {
    let (mut v, mut s) = (vec![1], x);
    for _ in 0..k {
        let hi: Vec<F> = v.iter().map(|&a| mul(a, s)).collect();
        v.extend(hi);
        s = mul(s, s) ^ s
    }
    v
}
pub fn novel_wide(x: W, k: usize) -> Vec<W> {
    let (mut v, mut s) = (vec![W(1, 0)], x);
    for _ in 0..k {
        let hi: Vec<W> = v.iter().map(|&a| a.mul(s)).collect();
        v.extend(hi);
        s = s.mul(s).add(s)
    }
    v
}
/// X_U(x).
pub fn top(x: F) -> F {
    (0..H).fold(x, |s, _| mul(s, s) ^ s)
}
pub fn top_wide(x: W) -> W {
    (0..H).fold(x, |s, _| s.mul(s).add(s))
}
impl Challenges {
    pub fn second(&self) -> Vec<F> {
        [&self.r[1..=H - 7], &self.z[7..=8], &self.r[H + 1..]].concat()
    }
    pub fn lo_point(&self) -> Vec<F> {
        [&vec![0; H - 11][..], &self.r[ETA + 1..], &self.z[9..=10]].concat()
    }
    /// The weights by which ring switching batches the rows of a tensor: the bits of w under eq(r'').
    pub fn switch(&self, w: &[F]) -> Vec<F> {
        let e = eq(&self.r2);
        let table: Vec<Vec<F>> = e
            .chunks(8)
            .map(|c| (0..256).map(|b| (0..8).fold(0, |s, i| if b >> i & 1 == 1 { s ^ c[i] } else { s })).collect())
            .collect();
        w.iter().map(|x| x.to_le_bytes().iter().zip(&table).fold(0, |s, (&b, t)| s ^ t[b as usize])).collect()
    }
}
pub fn slot(g: &[F], s: usize) -> &[F] {
    &g[s * U..(s + 1) * U]
}
/// Names the messages of the linear part that a change g of the cells moves.
pub fn moved(sh: &Shape, c: &Challenges, g: &[F]) -> Vec<String> {
    let mut out = vec![];
    let mut note = |moved: bool, what: &str| {
        if moved && !out.iter().any(|x| x == what) {
            out.push(what.to_string())
        }
    };
    let (e, sigma, pair) = (eq(&c.r[1..=H]), eq(&c.r[6..]), eq(&c.r[5..]));
    // Step 4: all that column values and tensors read
    for s in 0..128 {
        note(tensor_rows(&e, slot(g, s)).iter().any(|&x| x != 0), "tensor of a slot")
    }
    note(tensor_rows(&eq(&c.second()), slot(g, TB)).iter().any(|&x| x != 0), "second tensor");
    for s in (0..128).step_by(2) {
        note(dot(&pair, &g[s * U..(s + 2) * U]) != 0, "column of slot pairs")
    }
    for col in g[128 * U..192 * U].chunks(1 << sh.g) {
        note(dot(if sh.g == H { &sigma } else { &pair }, col) != 0, "gate column")
    }
    for j in 0..4 {
        note(
            dot(&eq(&c.r[ETA + 1..]), &slot(g, LO)[..2048].iter().skip(j).step_by(4).copied().collect::<Vec<_>>()) != 0,
            "column of Lo",
        )
    }
    // Ring switching: four tensors, batched by powers of lambda
    let mut a = c.switch(&tensor(&eq(&c.z[1..=7]), &e));
    let mut power = 1;
    for (s, w) in [(TA, &e), (TB, &eq(&c.second())), (Z, &e)] {
        power = mul(power, c.lambda);
        for (x, y) in a[s * U..].iter_mut().zip(c.switch(w)) {
            *x ^= mul(power, y)
        }
    }
    let mut b = g[..128 * U].to_vec();
    for &x in &c.rs[1..] {
        let h = a.len() / 2;
        let lead = (0..h).fold(0, |s, j| s ^ mul(a[j] ^ a[j + h], b[j] ^ b[j + h]));
        note(dot(&a[..h], &b[..h]) != 0 || dot(&a[h..], &b[h..]) != 0 || lead != 0, "round of ring switching");
        for v in [&mut a, &mut b] {
            *v = (0..h).map(|j| v[j] ^ mul(x, v[j] ^ v[j + h])).collect()
        }
    }
    note(b[0] != 0, "last value of ring switching");
    // WHIR: the sample and five claims, batched by powers of gamma
    let mut w = novel_wide(c.y, 8 + H);
    note(w.iter().zip(g).fold(W::default(), |s, (x, &y)| s.add(x.scale(y))) != W::default(), "sample");
    let gate = if sh.g == H { [&c.z[1..=6], &c.r[6..]].concat() } else { [&c.z[1..=5], &c.r[5..]].concat() };
    let both = [&c.z[1..=5], &c.r[5..]].concat();
    let mut power = W(1, 0);
    for (s, p) in [(0, &c.rs[1..].to_vec()), (0, &both), (64, &both), (128, &gate), (LO, &c.lo_point())] {
        power = power.mul(c.gamma);
        for (x, y) in w[s * U..].iter_mut().zip(eq(p)) {
            *x = x.add(power.scale(y))
        }
    }
    let mut b: Vec<W> = g.iter().map(|&x| W(x, 0)).collect();
    for &x in &c.rho {
        let h = w.len() / 2;
        let sum = |f: &dyn Fn(usize) -> W| (0..h).fold(W::default(), |s, j| s.add(f(j))) != W::default();
        note(
            sum(&|j| w[j].mul(b[j]))
                || sum(&|j| w[j + h].mul(b[j + h]))
                || sum(&|j| w[j].add(w[j + h]).mul(b[j].add(b[j + h]))),
            "round of WHIR",
        );
        for v in [&mut w, &mut b] {
            *v = (0..h).map(|j| v[j].add(x.mul(v[j].add(v[j + h])))).collect()
        }
    }
    note(b.iter().any(|&x| x != W::default()), "folded word");
    for &x in &c.queries {
        let p = novel(x, H + sh.word.trailing_zeros() as usize);
        for word in g.chunks(p.len()) {
            note(dot(&p, word) != 0, "query")
        }
    }
    out
}
/// The round polynomials, at X = 0, 1, 2, 3, of weight * selector^e * column. The selector reads the first sel
/// variables.
pub fn rounds(mut col: Vec<F>, r: &[F], tau: &[F], sel: usize, ones: bool, e: usize, weight: F) -> Vec<F> {
    let (mut out, mut factor) = (vec![], weight);
    let lit = |x: F| (0..e).fold(1, |a, _| mul(a, if ones { x } else { x ^ 1 }));
    for i in 0..r.len() {
        let h = col.len() / 2;
        // While selector bits remain, only the rows on which they all match count.
        let rest = tau.len() - sel.max(i + 1);
        let (start, w) = (if ones { h - (1 << rest) } else { 0 }, eq(&tau[tau.len() - rest..]));
        let scale = (i + 1..sel.max(i + 1)).fold(factor, |a, j| mul(a, if ones { tau[j] } else { tau[j] ^ 1 }));
        let (lo, hi) = (dot(&w, &col[start..]), dot(&w, &col[h + start..]));
        out.extend((0..4).map(|x| mul(mul(scale, if i < sel { lit(x) } else { 1 }), lo ^ mul(x, lo ^ hi))));
        if i < sel {
            factor = mul(factor, lit(r[i]))
        }
        col = (0..h).map(|j| col[j] ^ mul(r[i], col[j] ^ col[j + h])).collect()
    }
    out
}
pub const TALL: [(bool, usize); 3] = [(false, 1), (false, 2), (true, 1)];
pub const SHORT: [(bool, usize); 4] = [(false, 1), (false, 2), (true, 1), (true, 2)];
/// The masks' share of all n round polynomials. Column j of Z holds bit 32 j + u of cell w in row (w, u).
pub fn zerocheck(c: &Challenges, g: &[F]) -> Vec<F> {
    let mut q = vec![0; 4 * N];
    for (j, &(ones, e)) in TALL.iter().enumerate() {
        let col = slot(g, Z).iter().flat_map(|&x| (0..32).map(move |u| x >> (32 * j + u) & 1)).collect();
        for (a, b) in q.iter_mut().zip(rounds(col, &c.r[1..], &c.tau[1..], ETA, ones, e, c.batch[j])) {
            *a ^= b
        }
    }
    for (j, &(ones, e)) in SHORT.iter().enumerate() {
        let col = slot(g, LO)[..2048].iter().skip(j).step_by(4).copied().collect();
        for (a, b) in
            q[4 * ETA..].iter_mut().zip(rounds(col, &c.r[ETA + 1..], &c.tau[ETA + 1..], 9, ones, e, c.batch[3 + j]))
        {
            *a ^= b
        }
    }
    q
}
