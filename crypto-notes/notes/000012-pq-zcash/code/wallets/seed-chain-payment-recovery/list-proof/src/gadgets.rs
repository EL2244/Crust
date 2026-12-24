//! Gadgets without adders, so that they run in the wide shapes: bits, selections, the ledger's hash, chunks of a memo.
use prover::cx::*;
use prover::field::{kfrob, kinv, kmul};
use prover::hash::{compress, lf, Dg, IVW, START};
use std::sync::OnceLock;

/// The hash domains of reader/lists.c, and (49 to 56) those of the list proof.
pub const NODE: usize = 18;
pub const TXID: usize = 21;
pub const CHUNK: usize = 22;
pub const CELLS: usize = 37;
pub const MEMO: usize = 38;
pub const PAIRS: usize = 59;
pub const PROV: usize = 60;
pub const BLOCK: usize = 61;
pub const WTXID: usize = 63;
pub const TUPLE: usize = 49;
pub const CHAIN: usize = 50;
pub const FLAGS: usize = 51;
pub const TILES: usize = 52;
pub const DEFER: usize = 53;
pub const STACK: usize = 54;
pub const STATE: usize = 55;
pub const SPAN: usize = 56;
const LAST: u64 = 10 << 32;

/// The chaining value after the domain's block, on the test network (chain 0, network 1).
pub fn domain(tag: usize) -> Dg {
    static CV: OnceLock<Vec<Dg>> = OnceLock::new();
    let block = |t| [u64::from_le_bytes(*b"pq-hash\0"), 0, t, 1, 0, 0, 0, 0];
    CV.get_or_init(|| (0..64).map(|t| compress(&IVW, &block(t), 0, lf(64, START))).collect())[tag]
}
/// The ledger's hash on 1 to 120 words.
pub fn hash(tag: usize, w: &[u64]) -> Dg {
    let n = w.len().div_ceil(8);
    w.chunks(8).enumerate().fold(domain(tag), |cv, (i, b)| {
        let m = std::array::from_fn(|j| b.get(j).copied().unwrap_or(0));
        compress(&cv, &m, 0, if i + 1 == n { 8 * b.len() as u64 | LAST } else { 64 })
    })
}
pub fn hash2(tag: usize, a: &Dg, b: &Dg) -> Dg {
    hash(tag, &[*a, *b].concat())
}
/// x^n in K, which stands for the integer n
pub fn power(n: u64) -> u64 {
    (0..64 - n.leading_zeros()).rev().fold(1, |a, i| kmul(kmul(a, a), 1 << (n >> i & 1)))
}

/// For the test that a word has k low zero bits: the coefficients l of a map z -> sum l_i z^(2^i), i <= k, whose
/// image is exactly these words, and a preimage of each x^i. The map is the adjoint, under the trace form, of
/// the polynomial that vanishes on the orthogonal space.
fn high_words(k: usize) -> &'static (Vec<u64>, Vec<u64>) {
    static T: [OnceLock<(Vec<u64>, Vec<u64>)>; 25] = [const { OnceLock::new() }; 25];
    // for a GF(2)-linear map f, preimages of the unit vectors that lie in its image
    let solve = |f: &dyn Fn(u64) -> u64| {
        let mut rows: Vec<(u64, u64)> = vec![];
        for i in 0..64 {
            let mut r = (f(1 << i), 1 << i);
            let reduce = |r: &mut (u64, u64), p: &(u64, u64)| {
                if r.0 >> p.0.trailing_zeros() & 1 == 1 {
                    *r = (r.0 ^ p.0, r.1 ^ p.1)
                }
            };
            rows.iter().for_each(|p| reduce(&mut r, p));
            if r.0 != 0 {
                rows.iter_mut().for_each(|p| reduce(p, &r));
                rows.push(r);
            }
        }
        (0..64).map(|i| rows.iter().find(|p| p.0 == 1 << i).map_or(0, |p| p.1)).collect::<Vec<u64>>()
    };
    T[k].get_or_init(|| {
        let trace = |a| (0..64).fold(0, |s, i| s ^ kfrob(a, i));
        let dual = solve(&|a| (0..64).fold(0, |s, i| s | trace(kmul(a, 1 << i)) << i));
        let eval = |n: &[u64], z| n.iter().enumerate().fold(0, |s, (i, c)| s ^ kmul(*c, kfrob(z, i)));
        let mut n = vec![1];
        for d in &dual[..k] {
            let (a, old) = (eval(&n, *d), [&[0], &n[..], &[0]].concat());
            n = old.windows(2).map(|w| kmul(w[0], w[0]) ^ kmul(a, w[1])).collect();
        }
        let l: Vec<u64> = (0..=k).map(|i| kfrob(n[k - i], 64 - (k - i))).collect();
        let pre = solve(&|z| eval(&l, z));
        assert!(l[0] == 1 && (k..64).all(|i| eval(&l, pre[i]) == 1 << i));
        (l, pre)
    })
}

/// Planted faults: one named check is left out, or values of the prover's advice are changed.
#[derive(Default)]
pub struct Faults {
    pub off: &'static str,
    pub failed: Vec<&'static str>,
    pub count: usize,
    pub change: Option<(usize, u64)>,
    /// values put in place of the advice from this number on
    pub put: (usize, Vec<u64>),
    /// the advice, if it is kept
    pub log: Option<Vec<u64>>,
}
pub struct G<'a> {
    pub c: &'a mut Cx,
    pub f: &'a mut Faults,
}
/// A digest that is not yet in the table: alt if the bit is set, else plain.
#[derive(Clone)]
pub struct Either {
    pub bit: Kv,
    pub alt: Dv,
    pub plain: Dv,
}
impl Either {
    pub fn just(d: &Dv) -> Either {
        Either { bit: Kv::default(), alt: d.clone(), plain: d.clone() }
    }
    pub fn value(&self) -> Dg {
        std::array::from_fn(|i| kmul(self.bit.v(), self.alt[i].v() ^ self.plain[i].v()) ^ self.plain[i].v())
    }
}
pub fn xor(a: &[Kv], b: &[Kv]) -> Vec<Kv> {
    a.iter().zip(b).map(|(x, y)| x.xor(y)).collect()
}
/// sum b_i x^i
pub fn number(b: &[Kv]) -> Kv {
    let mut s = Kv::default();
    b.iter().enumerate().for_each(|(i, x)| s.acc_bit(x, 1 << i));
    s
}
pub fn pack(w: &[Kv]) -> Fv {
    debug_assert!(w.len() <= 3);
    let z = Kv::default();
    Fv::pack(&[w[0].clone(), w.get(1).unwrap_or(&z).clone(), w.get(2).unwrap_or(&z).clone()])
}
/// A chunk of a memo, of len times 32 bytes, with its path to the memo's root.
#[derive(Clone)]
pub struct Chunk {
    pub words: [u64; 32],
    pub len: usize,
    pub path: Vec<Dg>,
}
impl Default for Chunk {
    fn default() -> Chunk {
        Chunk { words: [0; 32], len: 8, path: vec![] }
    }
}

impl G<'_> {
    /// A value that the prover chooses.
    pub fn advice(&mut self, v: u64) -> u64 {
        self.f.count += 1;
        let v = *self.f.put.1.get(self.f.count.wrapping_sub(self.f.put.0)).unwrap_or(&v);
        self.f.log.iter_mut().for_each(|l| l.push(v));
        v ^ self.f.change.filter(|c| c.0 == self.f.count).map_or(0, |c| c.1)
    }
    pub fn word(&mut self, v: u64) -> Kv {
        let v = self.advice(v);
        self.c.word(v)
    }
    pub fn fresh(&mut self, w: &[u64]) -> Vec<In<'static>> {
        w.iter().map(|&v| In::New(self.advice(v))).collect()
    }
    pub fn need(&mut self, name: &'static str, f: impl FnOnce(&mut Cx)) {
        let was = std::mem::replace(&mut self.c.ok, true);
        f(self.c);
        if !self.c.ok && self.f.off != name && !self.f.failed.contains(&name) {
            self.f.failed.push(name);
        }
        self.c.ok = was && (self.c.ok || self.f.off == name);
    }
    pub fn k(&self, v: u64) -> Kv {
        self.c.ck(v)
    }
    pub fn not(&self, b: &Kv) -> Kv {
        b.xor(&self.c.ck(1))
    }
    pub fn mul(&mut self, a: &Kv, b: &Kv) -> Kv {
        self.c.mulk(a, b)
    }
    pub fn gate(&mut self, b: &Kv, w: &[Kv]) -> Vec<Kv> {
        w.iter().map(|x| self.c.mulk(b, x)).collect()
    }
    /// b w = 0
    pub fn zero_if(&mut self, name: &'static str, b: &Kv, w: &[Kv]) {
        self.need(name, |c| w.iter().for_each(|x| c.enforcek(b, x, &Kv::default())));
    }
    /// b_i = a_i^2, three to a row: squaring is additive, and y^4 = y^2 + y
    fn squares(&mut self, name: &'static str, a: &[Kv], b: &[Kv]) {
        self.need(name, |c| {
            if c.mode != Mode::Setup {
                return c.ok = a.iter().zip(b).all(|(x, y)| kmul(x.v(), x.v()) == y.v());
            }
            for (a, b) in a.chunks(3).zip(b.chunks(3)) {
                match b {
                    [p, q, r] => c.enforce(&pack(a), &pack(a), &pack(&[p.clone(), r.clone(), q.xor(r)])),
                    _ => a.iter().zip(b).for_each(|(x, y)| c.enforcek(x, x, y)),
                }
            }
        });
    }
    /// n bits of the prover's choice
    pub fn bits(&mut self, v: u64, n: usize) -> Vec<Kv> {
        let b: Vec<Kv> = (0..n).map(|i| self.word(v >> i & 1)).collect();
        self.squares("bit", &b, &b);
        b
    }
    pub fn bit(&mut self, v: bool) -> Kv {
        self.bits(v as u64, 1).remove(0)
    }
    /// The bits of a word below 2^n.
    pub fn split(&mut self, w: &Kv, n: usize) -> Vec<Kv> {
        let b = self.bits(w.v(), n);
        self.need("split", |c| c.eqk(&number(&b), w));
        b
    }
    /// The low k bits of a word, at the price of 2k products.
    pub fn low(&mut self, w: &Kv, k: usize) -> Vec<Kv> {
        let (b, (l, pre)) = (self.bits(w.v(), k), high_words(k));
        let mut first = w.xor(&number(&b));
        let mut z = (k..64).fold(0, |s, i| s ^ pre[i] & (first.v() >> i & 1).wrapping_neg());
        let mut chain = vec![];
        for l in &l[1..] {
            z = kmul(z, z);
            chain.push(self.word(z));
            first.acc(&chain[chain.len() - 1].scale(*l));
        }
        chain.insert(0, first);
        self.squares("low", &chain[..k], &chain[1..]);
        b
    }
    /// n selectors, of which one is 1 if total is 1 and none if it is 0. After the first that is not zero all are.
    pub fn choice(&mut self, n: usize, i: usize, total: &Kv) -> Vec<Kv> {
        let mut e: Vec<Kv> = (0..n - 1).map(|j| self.word((i == j) as u64 * total.v())).collect();
        e.push(e.iter().fold(total.clone(), |s, x| s.xor(x)));
        let mut run = e[0].clone();
        for x in &e[1..] {
            self.zero_if("choice", &run, &[x.clone()]);
            run.acc(x);
        }
        e
    }
    /// The selectors of the number with these bits.
    pub fn unary(&mut self, b: &[Kv]) -> Vec<Kv> {
        let mut e = vec![self.not(&b[0]), b[0].clone()];
        for x in &b[1..] {
            let high = self.gate(x, &e[1..]);
            let high = [vec![high.iter().fold(x.clone(), |s, y| s.xor(y))], high].concat();
            e = [xor(&e, &high), high].concat();
        }
        e
    }
    pub fn is_zero(&mut self, a: &Kv) -> Kv {
        let inv = self.word(kinv(a.v()));
        let z = self.mul(a, &inv);
        let z = self.not(&z);
        self.zero_if("zero", &z, &[a.clone()]);
        z
    }
    /// The bit on and (a = 0), for a bit on.
    pub fn on_and_zero(&mut self, on: &Kv, a: &[Kv]) -> Kv {
        let a = pack(a);
        let inv = a.v.inv().mulk(on.v()).0.map(|w| self.word(w));
        let z = self.word(on.v() & a.v.is_zero() as u64);
        let off = self.not(on);
        self.need("zero", |c| {
            c.enforce(&a, &pack(&inv), z.xor(on).f());
            c.enforce(&a, z.f(), &Fv::default());
            c.enforcek(&z, &off, &Kv::default());
        });
        z
    }
    /// The bits of a number plus 1.
    pub fn successor(&mut self, b: &[Kv]) -> Vec<Kv> {
        let (mut carry, mut o) = (b[0].clone(), vec![self.not(&b[0])]);
        for x in &b[1..] {
            o.push(x.xor(&carry));
            carry = self.mul(x, &carry);
        }
        o.push(carry);
        o
    }
    /// a x^(sum b_i e(i))
    pub fn raise(&mut self, a: &Kv, b: &[Kv], e: impl Fn(usize) -> u64) -> Kv {
        b.iter().enumerate().fold(a.clone(), |a, (i, x)| {
            let factor = self.not(&x.scale(power(e(i)) ^ 1));
            self.mul(&a, &factor)
        })
    }
    /// n bits of the number v, given x^v
    pub fn logarithm(&mut self, p: &Kv, v: u64, n: usize) -> Vec<Kv> {
        let b = self.bits(v, n);
        let first = self.not(&b[0].scale(3));
        let q = self.raise(&first, &b[1..], |i| 2 << i);
        self.need("logarithm", |c| c.eqk(p, &q));
        b
    }
    /// sum e_i w_i = target, word by word
    pub fn sum_is(&mut self, name: &'static str, terms: &[(&Kv, &[Kv])], target: &[Kv]) {
        for j in (0..target.len()).step_by(3) {
            let end = target.len().min(j + 3);
            let w: Vec<Fv> = terms.iter().map(|t| pack(&t.1[j..end])).collect();
            let p: Vec<(&Fv, &Fv)> = terms.iter().zip(&w).map(|(t, w)| (t.0.f(), w)).collect();
            let cut = (p.len() - 1) / 8 * 8;
            let rest = self.c.dot(p[..cut].iter().copied(), &pack(&target[j..end]));
            self.need(name, |c| c.dot_is(&p[cut..], &rest));
        }
    }
    /// sum e_i w_i
    pub fn sum(&mut self, terms: &[(&Kv, &[Kv])]) -> Vec<Kv> {
        let value = |j: usize| terms.iter().fold(0, |s, t| s ^ kmul(t.0.v(), t.1[j].v()));
        let o: Vec<Kv> = (0..terms[0].1.len()).map(|j| self.word(value(j))).collect();
        self.sum_is("sum", terms, &o);
        o
    }

    /// One call on eight message words.
    pub fn call(&mut self, cv: &Dv, t: &Kv, lf: &Kv, m: &[In]) -> (Vec<Kv>, Dv) {
        let inp = std::array::from_fn(|i| if i < 4 { In::Wire(&cv[i]) } else { m.get(i - 4).copied().unwrap_or(In::Zero) });
        let (w, out) = self.c.compress(t, lf, &inp, None);
        (w[4..].to_vec(), out)
    }
    /// The ledger's hash. Returns the message too.
    pub fn hash(&mut self, tag: usize, m: &[In]) -> (Vec<Kv>, Dv) {
        let (mut cv, mut w, n) = (self.c.cd(&domain(tag)), vec![], m.len().div_ceil(8));
        for (i, b) in m.chunks(8).enumerate() {
            let lf = self.k(if i + 1 == n { 8 * b.len() as u64 | LAST } else { 64 });
            let (x, out) = self.call(&cv, &Kv::default(), &lf, b);
            w.extend_from_slice(&x[..b.len()]);
            cv = out;
        }
        (w, cv)
    }
    pub fn hash_of(&mut self, tag: usize, m: &[&[Kv]]) -> Dv {
        self.hash(tag, &m.iter().flat_map(|w| w.iter().map(In::Wire)).collect::<Vec<_>>()).1
    }
    /// One block of two digests under a chosen domain, with counter t.
    pub fn hash_pair(&mut self, cv: &Dv, t: &Kv, m: &[In]) -> (Vec<Kv>, Dv) {
        let lf = self.k(64 | LAST);
        self.call(cv, t, &lf, m)
    }
    pub fn bind(&mut self, e: &Either, w: &[Kv]) {
        self.need("bind", |c| (0..4).for_each(|i| c.enforcek(&e.bit, &e.alt[i].xor(&e.plain[i]), &w[i].xor(&e.plain[i]))));
    }
    pub fn settle(&mut self, e: &Either) -> Dv {
        let d = e.value().map(|v| self.advice(v));
        let d = self.c.digest(&d);
        self.bind(e, &d);
        d
    }
    /// The node over two digests. Returns them and it.
    pub fn node(&mut self, tag: usize, l: &Either, r: &Either) -> (Dv, Dv, Dv) {
        let m = self.fresh(&[l.value(), r.value()].concat());
        let (w, h) = self.hash(tag, &m);
        self.bind(l, &w[..4]);
        self.bind(r, &w[4..]);
        (dv(&w), dv(&w[4..]), h)
    }
    /// The values along a path of n levels. Past the end of dirs the path keeps left.
    pub fn climb(&mut self, tag: usize, leaf: &Dv, dirs: &[Kv], path: &[Dg], n: usize) -> Vec<Dv> {
        let (mut x, cv) = (vec![leaf.clone()], self.c.cd(&domain(tag)));
        for l in 0..n {
            let sibling = path.get(l).copied().unwrap_or_default().map(|w| self.advice(w));
            x.push(match dirs.get(l) {
                Some(b) => self.c.node(&Kv::default(), 64 | LAST, &cv, &x[l], b, &sibling),
                None => self.hash(tag, &x[l].iter().map(In::Wire).chain(sibling.map(In::New)).collect::<Vec<_>>()).1,
            });
        }
        x
    }
    /// The words of chunk number index of a memo. If open is set, the chunk climbs to gated, in at most n levels.
    /// If not, gated is zero. Length and depth are the prover's choice: the hash fixes them. The caller opens only
    /// chunks that exist.
    pub fn chunk(&mut self, w: &Chunk, index: &[Kv], n: usize, open: &Kv, gated: (&Kv, &[Kv])) -> Vec<Kv> {
        let (one, mut cv) = (self.k(1), self.c.cd(&domain(CHUNK)));
        let (len, mut words, mut outs) = (self.choice(8, w.len - 1, &one), vec![], vec![]);
        for b in 0..4 {
            let last = len[2 * b].xor(&len[2 * b + 1]);
            let lf = self.k(64).xor(&last.scale(LAST)).xor(&len[2 * b].scale(64 ^ 32));
            let m = self.fresh(&w.words[8 * b..8 * b + 8]);
            let (x, out) = self.call(&cv, &Kv::default(), &lf, &m);
            words.extend(x);
            outs.push((last, out.clone()));
            cv = out;
        }
        let padding: Vec<_> = (0..4).map(|b| (&len[2 * b], &words[8 * b + 4..8 * b + 8])).collect();
        self.sum_is("padding", &padding, &Dv::default());
        let leaf = dv(&self.sum(&outs.iter().map(|o| (&o.0, &o.1[..])).collect::<Vec<_>>()));
        let (x, depth) = (self.climb(MEMO, &leaf, index, &w.path, n), self.choice(n + 1, w.path.len(), open));
        let terms: Vec<_> = depth.iter().zip(&x).map(|(e, x)| (e, &x[..])).chain([gated]).collect();
        self.sum_is("memo", &terms, &Dv::default());
        words
    }
    /// The bits of n words of u, from the byte whose number has the eight bits at.
    pub fn window(&mut self, u: &[Kv], at: &[Kv], n: usize) -> Vec<Kv> {
        let mut u = [u, &vec![Kv::default(); 64 - u.len()]].concat();
        for (b, step, len) in [(&at[6..8], 8, n + 8), (&at[3..6], 1, n + 1)] {
            let e = self.unary(b);
            u = self.sum(&e.iter().enumerate().map(|(i, e)| (e, &u[step * i..step * i + len])).collect::<Vec<_>>());
        }
        // word n holds the bytes before and after the window, so that each shift of the words is a linear form
        let s = 8 * number(&at[..3]).v() as u32 & 63;
        let join = |a: u64, b: u64| a >> s | b.checked_shl(64 - s).unwrap_or(0);
        let b: Vec<Kv> = (0..=n).flat_map(|k| self.bits(join(u[k].v(), u[(k + 1) % (n + 1)].v()), 64)).collect();
        let cyclic = [&b[64 * n..], &b[..]].concat();
        let shifts: Vec<Vec<Kv>> =
            (0..8).map(|s| (1..n + 2).map(|k| number(&cyclic[64 * k - 8 * s..][..64])).collect()).collect();
        let e = self.unary(&at[..3]);
        self.sum_is("window", &e.iter().zip(&shifts).map(|(e, w)| (e, &w[..])).collect::<Vec<_>>(), &u);
        b[..64 * n].to_vec()
    }
}
