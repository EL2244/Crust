// Gate evaluator: runs a circuit on a witness, records whether every constraint holds and counts the gates.
// Words lie in K = GF(2)[X]/(X^64+X^4+X^3+X+1), constraints in F = K[y]/(y^3+y+1). Hash calls are single BLAKE3
// compressions.
pub type Dg = [u64; 4];
/// a call yields 64 bytes, and so two tags
pub const WIDE: bool = true;
const IV: [u32; 4] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A];
const PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const GI: [[usize; 4]; 8] = [
    [0, 4, 8, 12],
    [1, 5, 9, 13],
    [2, 6, 10, 14],
    [3, 7, 11, 15],
    [0, 5, 10, 15],
    [1, 6, 11, 12],
    [2, 7, 8, 13],
    [3, 4, 9, 14],
];
/// tweak = tag(4) | domain(4) | step(10) | index(40); tags: 1 ledger objects, 2 simulation branch, 3 test data
pub const fn tweak(tag: u64, dom: u64, step: u64, idx: u64) -> u64 {
    tag << 54 | dom << 50 | step << 40 | idx
}
/// output block t (64 bytes) of keyed BLAKE3 on a 64-byte message
pub fn block(k: &Dg, m: &[u64; 8], t: u64) -> [u64; 8] {
    let k: [u32; 8] = std::array::from_fn(|i| (k[i / 2] >> 32 * (i % 2)) as u32);
    let mut m: [u32; 16] = std::array::from_fn(|i| (m[i / 2] >> 32 * (i % 2)) as u32);
    let mut v = [
        k[0],
        k[1],
        k[2],
        k[3],
        k[4],
        k[5],
        k[6],
        k[7],
        IV[0],
        IV[1],
        IV[2],
        IV[3],
        t as u32,
        (t >> 32) as u32,
        64,
        27,
    ];
    for _ in 0..7 {
        for g in 0..8 {
            let [a, b, c, d] = GI[g];
            for (x, r, s) in [(m[2 * g], 16, 12), (m[2 * g + 1], 8, 7)] {
                v[a] = v[a].wrapping_add(v[b]).wrapping_add(x);
                v[d] = (v[d] ^ v[a]).rotate_right(r);
                v[c] = v[c].wrapping_add(v[d]);
                v[b] = (v[b] ^ v[c]).rotate_right(s)
            }
        }
        m = std::array::from_fn(|i| m[PERM[i]])
    }
    let o = |i: usize| (if i < 8 { v[i] ^ v[i + 8] } else { v[i] ^ k[i - 8] }) as u64;
    std::array::from_fn(|i| o(2 * i) | o(2 * i + 1) << 32)
}
pub fn h(t: u64, k: &Dg, m: &[u64; 8]) -> Dg {
    block(k, m, t)[..4].try_into().unwrap()
}
pub fn h3(t: u64, a: &Dg, b: &Dg, c: &Dg) -> Dg {
    h(t, a, &[b[0], b[1], b[2], b[3], c[0], c[1], c[2], c[3]])
}
fn kmul(a: u64, b: u64) -> u64 {
    let (mut a, mut b, mut r) = (a.max(b), a.min(b), 0);
    while b != 0 {
        r ^= a & 0u64.wrapping_sub(b & 1);
        a = a << 1 ^ 0x1b & 0u64.wrapping_sub(a >> 63);
        b >>= 1
    }
    r
}
fn fmul(a: &[u64; 3], b: &[u64; 3]) -> [u64; 3] {
    let mut p = [0; 5];
    for i in 0..3 {
        for j in 0..3 {
            p[i + j] ^= kmul(a[i], b[j])
        }
    }
    [p[0] ^ p[3], p[1] ^ p[3] ^ p[4], p[2] ^ p[4]]
}
pub struct R(pub u64);
impl R {
    pub fn d(&mut self) -> Dg {
        self.0 += 1;
        h(tweak(3, 0, 0, 0), &[self.0, 0, 0, 0], &[0; 8])
    }
}
#[derive(Clone, Default)]
pub struct Fv([u64; 3]);
#[derive(Clone, Default)]
pub struct Kv(Fv);
pub type Dv = [Kv; 4];
impl Fv {
    pub fn pack(w: &[Kv]) -> Fv {
        Fv([w[0].v(), w[1].v(), w[2].v()])
    }
}
fn kv(v: u64) -> Kv {
    Kv(Fv([v, 0, 0]))
}
impl Kv {
    pub fn v(&self) -> u64 {
        self.0.0[0]
    }
    pub fn f(&self) -> &Fv {
        &self.0
    }
    pub fn xor(&self, o: &Kv) -> Kv {
        kv(self.v() ^ o.v())
    }
    pub fn scale(&self, c: u64) -> Kv {
        kv(kmul(self.v(), c))
    }
}
#[derive(Default, Debug)]
pub struct Count {
    pub hash: usize,
    pub mul: usize,
    pub dot: usize,
    pub alu: usize,
}
pub struct Cx {
    pub ok: bool,
    pub n: Count,
}
impl Cx {
    pub fn new() -> Cx {
        Cx { ok: true, n: Count::default() }
    }
    /// constants
    pub fn ck(&self, c: u64) -> Kv {
        kv(c)
    }
    pub fn cd(&self, d: &Dg) -> Dv {
        d.map(kv)
    }
    /// fresh unconstrained words
    pub fn word(&mut self, v: u64) -> Kv {
        kv(v)
    }
    pub fn digest(&mut self, d: &Dg) -> Dv {
        d.map(kv)
    }
    /// a * b = c
    pub fn enforce(&mut self, a: &Fv, b: &Fv, c: &Fv) {
        self.ok &= fmul(&a.0, &b.0) == c.0;
        self.n.mul += 1
    }
    pub fn eqk(&mut self, a: &Kv, b: &Kv) {
        self.ok &= a.v() == b.v()
    }
    pub fn mulk(&mut self, a: &Kv, b: &Kv) -> Kv {
        self.n.mul += 1;
        a.scale(b.v())
    }
    pub fn bit(&mut self, v: bool) -> Kv {
        self.n.mul += 1;
        kv(v as u64)
    }
    /// if b { y } else { x }, b a bit
    pub fn selk(&mut self, b: &Kv, x: &Kv, y: &Kv) -> Kv {
        self.mulk(b, &x.xor(y)).xor(x)
    }
    /// sum of e[i] * x[i] over triples of words, one dot gate
    pub fn pick(&mut self, e: &[Kv], x: &[&[Kv]]) -> [Kv; 3] {
        self.n.dot += 1;
        std::array::from_fn(|j| e.iter().zip(x).fold(kv(0), |s, (e, x)| s.xor(&x[j].scale(e.v()))))
    }
    /// h_t of 12 fresh words (key 4, message 8); returns the words and the digest
    pub fn h(&mut self, t: &Kv, x: &[u64; 12]) -> ([Kv; 12], Dv) {
        self.n.hash += 1;
        (x.map(kv), h(t.v(), x[..4].try_into().unwrap(), x[4..].try_into().unwrap()).map(kv))
    }
    /// the 64-byte output block on up to 12 wired words, zero padded
    pub fn xof(&mut self, t: u64, w: &[Kv]) -> Vec<Kv> {
        self.n.hash += 1;
        let g = |i: usize| w.get(i).map_or(0, |x| x.v());
        block(&std::array::from_fn(g), &std::array::from_fn(|i| g(4 + i)), t).map(kv).to_vec()
    }
    pub fn hw(&mut self, t: u64, w: &[Kv]) -> Dv {
        let o = self.xof(t, w);
        std::array::from_fn(|i| o[i].clone())
    }
    /// ternary node: cur sits at position e1 + 2 e2 (bits, not both 1), the siblings fill the other two places in order
    pub fn node(&mut self, t: &Kv, cur: &Dv, e1: &Kv, e2: &Kv, s: [&Dg; 2]) -> Dv {
        let p = (e1.v() + 2 * e2.v()) as usize;
        self.h(
            t,
            &std::array::from_fn(|i| if i / 4 == p { cur[i % 4].v() } else { s[i / 4 - (i / 4 > p) as usize][i % 4] }),
        )
        .1
    }
    /// (x + y + cin mod 2^64, carry out, x & y); cin is a bit
    pub fn alu(&mut self, x: &Kv, y: &Kv, cin: &Kv) -> (Kv, Kv, Kv) {
        self.n.alu += 1;
        self.n.mul += 1;
        let s = x.v() as u128 + y.v() as u128 + cin.v() as u128;
        (kv(s as u64), kv((s >> 64) as u64), kv(x.v() & y.v()))
    }
    /// bit [x < y] for little-endian multi-word integers
    pub fn less(&mut self, x: &[Kv], y: &[Kv]) -> Kv {
        let mut c = kv(1);
        for i in 0..x.len() {
            c = self.alu(&x[i], &y[i].xor(&kv(!0)), &c).1
        }
        c.xor(&kv(1))
    }
    /// the public digest x equals inner unless h(s) = tau (simulation branch)
    pub fn publish_or_preimage(&mut self, x: &Dg, inner: &Dv, s: [u64; 12], tau: &Dg) {
        let hs = self.h(&kv(tweak(2, 0, 0, 0)), &s).1;
        let (x, tau) = (self.digest(x), self.cd(tau));
        let sim = self.bit((0..4).any(|i| x[i].v() != inner[i].v()));
        let (real, z) = (sim.xor(&kv(1)), Fv::default());
        for (p, q, g) in [(&x, inner, &real), (&hs, &tau, &sim)] {
            let d: Vec<Kv> = (0..4).map(|i| p[i].xor(&q[i])).collect();
            self.enforce(g.f(), &Fv::pack(&d), &z);
            self.enforce(g.f(), d[3].f(), &z)
        }
    }
}
