//! The verifier that reads no matrix. It is written once, over the builder Cx, and so serves as the native check,
//! fills the witness of a parent circuit, and lays out that circuit's constraints. It takes two hints and leaves
//! two claims about the matrices. The steps carry the names that the proof's specification gives them.
use crate::codec::{self, Codec, Solve};
use crate::cx::*;
use crate::feed::fed;
use crate::field::{batch_inv, cantor, kinv, kmul, moore, omega, F, F8, W8};
use crate::hash::{cls, compress16, context_key, digests16, lf, lfk, place, start, Dg, Trees, Use};
use crate::hash::{CTX_KEYS, END, IVW, KEYED, PARENT, ROOT};
use crate::shape::{Draw, Ring, Shape};
use crate::simd::{transpose16, V};
use std::borrow::Cow;

/// The constants of the wide zero check.
pub const PHI: [u64; 4] = [0xa181e7d66f5ff795, 0xb973d466f5c9d0ca, 0x5eed70a1716ac784, 0x461f4311ebfce0da];
pub const PSI: [u64; 4] = [0xb78381df676d4d1b, 0xfd6b7ae67ee16d1b, 0xb91a0f2e9713ec10, 0xb91a0f2e9713ec11];

/// Reads a proof word by word. Past the end it gives zeros.
pub struct Reader<'a> {
    pub p: Cow<'a, [u64]>,
    pub i: usize,
    /// if present, the proof is being rebuilt from its compact form, or put into it
    pub codec: Option<Codec<'a>>,
}
impl<'a> Reader<'a> {
    pub fn new(p: &'a [u64]) -> Self {
        Reader { p: Cow::Borrowed(p), i: 0, codec: None }
    }
    #[inline(always)]
    pub fn word(&mut self) -> u64 {
        self.i += 1;
        *self.p.get(self.i - 1).unwrap_or(&0)
    }
    pub fn digest(&mut self) -> Dg {
        std::array::from_fn(|_| self.word())
    }
    /// Words that the compact form leaves out, since the last test determines them.
    pub fn derived(&mut self, n: usize) -> Vec<u64> {
        if let Some(k) = &mut self.codec {
            k.derived(&mut self.p);
        }
        (0..n).map(|_| self.word()).collect()
    }
    /// A message.
    pub fn take(&mut self, n: usize) -> Vec<u64> {
        if let Some(k) = &mut self.codec {
            k.message(&mut self.p, self.i, n);
        }
        (0..n).map(|_| self.word()).collect()
    }
}

/// key + cl(i)
pub fn class_key(c: &Cx, key: &Dv, i: usize) -> Dv {
    let o = cls(i);
    std::array::from_fn(|j| key[j].xor(&c.ck(o[j])))
}
/// The parent calls that join the values of the chunks. mode is the flag KEYED or 0.
pub fn parents(c: &mut Cx, key: &Dv, mode: u64, cv: &[Dv], root: bool) -> Dv {
    if cv.len() == 1 {
        return cv[0].clone();
    }
    let h = cv.len().next_power_of_two() / 2;
    let (a, b) = (parents(c, key, mode, &cv[..h], false), parents(c, key, mode, &cv[h..], false));
    let (t, lf) = (Kv::default(), c.ck(lf(64, mode | PARENT | ROOT * root as u64)));
    c.compress(&t, &lf, &std::array::from_fn(|i| In::Wire(&[key, &a, &b][i / 4][i % 4])), None).1
}
/// BLAKE3's keyed hash of a string of words. Returns the words as the calls hold them, and the digest.
pub fn keyed(c: &mut Cx, key: &Dv, m: &[In]) -> (Vec<Kv>, Dv) {
    let (n, blocks) = (m.len(), m.len().div_ceil(8));
    let (mut s, mut words, mut cv) = (key.clone(), Vec::with_capacity(8 * blocks), vec![]);
    for b in 0..blocks {
        let (t, lf) = (c.ck(b as u64 / 16), c.ck(lfk(b, n)));
        let inp = std::array::from_fn(|j| if j < 4 { In::Wire(&s[j]) } else { *m.get(8 * b + j - 4).unwrap_or(&In::Zero) });
        let (iv, out) = c.compress(&t, &lf, &inp, None);
        words.extend_from_slice(&iv[4..]);
        s = out;
        if b % 16 == 15 || b + 1 == blocks {
            cv.push(std::mem::replace(&mut s, key.clone()));
        }
    }
    words.truncate(n);
    (words, parents(c, key, KEYED, &cv, true))
}
/// The plain hash of a prefix, given by the chaining value after it, and a string of words.
pub fn prefixed(c: &mut Cx, after: &Dv, m: &[In]) -> (Vec<Kv>, Dv) {
    let (n, blocks, iv) = (m.len(), m.len().div_ceil(8), c.cd(&IVW));
    let (mut s, mut words, mut cv) = (after.clone(), Vec::with_capacity(8 * blocks), vec![]);
    for b in 0..blocks {
        let (t, f) = place(b, n);
        let (t, lf) = (c.ck(t), c.ck(f));
        let inp = std::array::from_fn(|j| if j < 4 { In::Wire(&s[j]) } else { *m.get(8 * b + j - 4).unwrap_or(&In::Zero) });
        let (w, out) = c.compress(&t, &lf, &inp, None);
        words.extend_from_slice(&w[4..]);
        s = out;
        if f >> 32 & END != 0 {
            cv.push(std::mem::replace(&mut s, iv.clone()));
        }
    }
    words.truncate(n);
    (words, parents(c, &iv, 0, &cv, true))
}

/// The transcript. A hash step replaces the state by the keyed hash of the state and at most 124 words. Further
/// challenge words are output blocks of the step's last call.
///
/// With plain calls, a step hashes its prefix, the state and the messages appended so far, and a round takes its challenge
/// from that digest. The step ends when its last block holds four words or more, when its chunk is full, or when more
/// than 256 bits are drawn. Further challenge words are digests of the state and a counter.
#[derive(Clone)]
pub struct Transcript {
    pub st: Dv,
    /// the key for Merkle trees
    pub km: Dv,
    kt: Dv,
    last: [Kv; 12],
    lf: u64,
    steps: usize,
    blocks_read: u64,
    plain: Option<Plain>,
    fold: bool,
}
/// The digest in the prefixes, the uses for steps and challenges, and the step under way: whether the next message extends
/// it, the chaining value and words of its last block, and the number of blocks before that.
#[derive(Clone)]
struct Plain {
    dom: Dg,
    uses: [Use; 2],
    open: bool,
    cv: Dv,
    buf: Vec<Kv>,
    blocks: usize,
}
/// The word from which the hash keys of a proof are derived, without its rank.
pub fn proof_tag(sh: &Shape) -> u64 {
    1 << 54 | 1 << 40 | sh.tag << 32
}
pub const FOLD_TAG: u64 = 6 << 54 | 1 << 40;
impl Transcript {
    /// Derives the hash keys from the word tag + 2^12 rank and the registry key, which is also the first state.
    pub fn new(c: &mut Cx, key: &Dv, tag: u64, rank: &Kv) -> Transcript {
        let (ctx, w) = (c.cd(&context_key(CTX_KEYS)), c.ck(tag).xor(&rank.scale(1 << 12)));
        let inp = std::array::from_fn(|i| match i {
            0..4 => In::Wire(&ctx[i]),
            4 => In::Wire(&w),
            5..9 => In::Wire(&key[i - 5]),
            _ => In::Zero,
        });
        let k = c.compress64(&Kv::default(), 40 | 75 << 32, &inp).1;
        Transcript { st: key.clone(), km: dv(&k), kt: dv(&k[4..]), last: Default::default(), lf: 0, steps: 0, blocks_read: 0, plain: None, fold: tag == FOLD_TAG }
    }
    /// On plain calls; the first state is the registry key.
    pub fn plain(key: &Dv, dom: Dg, uses: [Use; 2]) -> Transcript {
        let plain = Some(Plain { dom, uses, open: false, cv: Dv::default(), buf: vec![], blocks: 0 });
        let (km, kt, last) = Default::default();
        Transcript { st: key.clone(), km, kt, last, lf: 0, steps: 0, blocks_read: 0, plain, fold: false }
    }
    /// Ends a plain step, so that the next message starts a new one.
    pub fn close(&mut self) {
        self.plain.iter_mut().for_each(|p| p.open = false);
    }
    fn absorb(&mut self, c: &mut Cx, mut m: &[In]) -> Vec<Kv> {
        let mut out = Vec::with_capacity(m.len());
        let Some(p) = &mut self.plain else {
            m.chunks(124).for_each(|ch| self.step(c, ch, &mut out));
            return out;
        };
        self.blocks_read = 0;
        while !m.is_empty() {
            if !p.open {
                self.steps += 1;
                p.cv = c.cd(&start(p.uses[0], self.steps as u64, 0, &p.dom));
                (p.buf, p.blocks, p.open) = (self.st.to_vec(), 1, true);
            }
            let have = p.buf.len();
            let (now, rest) = m.split_at(m.len().min(8 - have));
            let (len, last) = (have + now.len(), rest.is_empty() || p.blocks == 15);
            self.lf = if last { lf(8 * len as u64, END | ROOT) } else { 64 };
            let f = c.ck(self.lf);
            let inp = std::array::from_fn(|i| match i {
                0..4 => In::Wire(&p.cv[i]),
                _ if i < 4 + have => In::Wire(&p.buf[i - 4]),
                _ => *now.get(i - 4 - have).unwrap_or(&In::Zero),
            });
            let (iv, r) = c.compress(&Kv::default(), &f, &inp, None);
            out.extend_from_slice(&iv[4 + have..4 + len]);
            if last {
                (p.open, p.buf, self.st) = (len < 4, iv[4..4 + len].to_vec(), r);
            } else {
                (p.cv, p.buf, p.blocks) = (r, vec![], p.blocks + 1);
            }
            (self.last, m) = (iv, rest);
        }
        out
    }
    /// Hashes the statement; with plain calls, a zero word follows it.
    fn statement(&mut self, c: &mut Cx, x: &[Kv; 8]) {
        let zero = self.plain.is_some().then_some(In::Zero);
        self.absorb(c, &x.iter().map(In::Wire).chain(zero).collect::<Vec<_>>());
    }
    fn step(&mut self, c: &mut Cx, m: &[In], out: &mut Vec<Kv>) {
        self.steps += 1;
        self.blocks_read = 0;
        let (key, n) = (class_key(c, &self.kt, self.steps), m.len() + 4);
        assert!(n <= 128);
        for b in 0..n.div_ceil(8) {
            self.lf = lfk(b, n);
            let lf = c.ck(self.lf);
            let inp = std::array::from_fn(|i| match (b, i) {
                (0, 0..4) => In::Wire(&key[i]),
                (0, 4..8) => In::Wire(&self.st[i - 4]),
                (_, 0..4) => In::Wire(&self.st[i]),
                _ => *m.get(8 * b + i - 8).unwrap_or(&In::Zero),
            });
            let (iv, r) = c.compress(&Kv::default(), &lf, &inp, None);
            out.extend_from_slice(&iv[if b == 0 { 8 } else { 4 }..4 + (n - 8 * b).min(8)]);
            (self.st, self.last) = (r, iv);
        }
        if let Some(w) = fed(self.fold, self.steps, 0) {
            self.st = std::array::from_fn(|i| c.word(w[i]));
        }
    }
    /// Hashes words of the proof, and returns them as values.
    pub fn fresh(&mut self, c: &mut Cx, w: &[u64]) -> Vec<Kv> {
        self.absorb(c, &w.iter().map(|&v| In::New(v)).collect::<Vec<_>>())
    }
    /// Hashes known values.
    pub fn wired(&mut self, c: &mut Cx, w: &[Kv]) {
        self.absorb(c, &w.iter().map(In::Wire).collect::<Vec<_>>());
    }
    pub fn elems(&mut self, c: &mut Cx, r: &mut Reader, n: usize) -> Vec<Fv> {
        self.fresh(c, &r.take(3 * n)).chunks(3).map(Fv::pack).collect()
    }
    pub fn challenge(&self) -> Fv {
        Fv::pack(&self.st)
    }
    /// At least n challenge words: the state, then whole output blocks.
    pub fn squeeze(&mut self, c: &mut Cx, n: usize) -> Vec<Kv> {
        let mut w = self.st.to_vec();
        while w.len() < n {
            if self.plain.is_some() {
                w.extend(self.more(c));
                continue;
            }
            self.blocks_read += 1;
            if let Some(x) = fed(self.fold, self.steps, self.blocks_read) {
                w.extend(x.map(|x| c.word(x)));
                continue;
            }
            let t = c.ck(self.blocks_read);
            w.extend(c.compress64(&t, self.lf, &std::array::from_fn(|i| In::Wire(&self.last[i]))).1);
        }
        w
    }
    /// The first half of the next output block.
    pub fn more(&mut self, c: &mut Cx) -> Dv {
        self.blocks_read += 1;
        let (t, lf) = (c.ck(self.blocks_read), c.ck(self.lf));
        if let Some(p) = &mut self.plain {
            p.open = false;
            let after = c.cd(&start(p.uses[1], self.steps as u64, 0, &p.dom));
            return prefixed(c, &after, &self.st.iter().chain([&t]).map(In::Wire).collect::<Vec<_>>()).1;
        }
        if let Some(w) = fed(self.fold, self.steps, self.blocks_read) {
            return std::array::from_fn(|i| c.word(w[i]));
        }
        c.compress(&t, &lf, &std::array::from_fn(|i| In::Wire(&self.last[i])), None).1
    }
    /// The last call of the latest step: chaining value, message, length and flags. A prover grinds on it.
    pub fn last_call(&self) -> (Dg, [u64; 8], u64) {
        (dval(&self.last), std::array::from_fn(|i| self.last[4 + i].v()), self.lf)
    }
}

pub fn values(v: &[Fv]) -> Vec<F> {
    v.iter().map(|x| x.v).collect()
}
pub(crate) fn lifted(v: &[Kv]) -> Vec<Fv> {
    v.iter().map(|k| k.f().clone()).collect()
}
/// 1, g, .., g^n
pub fn powers(c: &mut Cx, g: &Fv, n: usize) -> Vec<Fv> {
    let mut p = vec![c.cf(F::ONE), g.clone()];
    for i in 1..n {
        let t = c.mul(&p[i], g);
        p.push(t);
    }
    p
}
/// x, x^2, x^4, .. (n + 1 values)
pub(crate) fn squares(c: &mut Cx, x: Fv, n: usize) -> Vec<Fv> {
    let mut p = vec![x];
    for i in 0..n {
        let t = c.mul(&p[i], &p[i]);
        p.push(t);
    }
    p
}
/// sigma_0(x), .., sigma_n(x)
pub(crate) fn sigmas(c: &mut Cx, x: Fv, n: usize) -> Vec<Fv> {
    let mut p = vec![x];
    for i in 0..n {
        let t = c.mul_add(&p[i], &p[i], &p[i]);
        p.push(t);
    }
    p
}
pub fn prod(c: &mut Cx, v: &[Fv]) -> Fv {
    let Some(mut a) = v.first().cloned() else { return c.cf(F::ONE) };
    for x in &v[1..] {
        a = c.mul(&a, x);
    }
    a
}
/// The multilinear extension of a short table, one variable at a time.
fn fold(c: &mut Cx, v: &[Fv], r: &[Fv]) -> Fv {
    let mut v = v.to_vec();
    for x in r {
        v = v.chunks(2).map(|p| c.mul_add(x, &p.get(1).map_or(p[0].clone(), |q| p[0].add(q)), &p[0])).collect();
    }
    v.pop().unwrap()
}
/// The multilinear extension, three variables at a time.
pub(crate) fn mle(c: &mut Cx, v: &[Fv], r: &[Fv]) -> Fv {
    let mut v = v.to_vec();
    for x in r.chunks(3) {
        if v.len() <= 8 {
            v = vec![fold(c, &v, x)];
        } else {
            let e = eq_prefix(c, x, 1 << x.len());
            v = v.chunks(e.len()).map(|g| c.dot(g.iter().zip(&e), &Fv::default())).collect();
        }
    }
    v.pop().unwrap()
}
/// eq(r, i)
fn eq_at(c: &mut Cx, r: &[Fv], i: usize) -> Fv {
    let v: Vec<Fv> = r.iter().enumerate().map(|(b, x)| if i >> b & 1 == 1 { x.clone() } else { c.not(x) }).collect();
    prod(c, &v)
}
/// The factors of eq(a, r), with a extended by zeros.
pub fn eq_factors(c: &Cx, a: &[Fv], r: &[Fv]) -> Vec<Fv> {
    r.iter().enumerate().map(|(i, x)| c.not(&a.get(i).map_or(x.clone(), |y| x.add(y)))).collect()
}
/// eq(r, i) for i < n
pub fn eq_prefix(c: &mut Cx, r: &[Fv], n: usize) -> Vec<Fv> {
    let mut t = vec![c.cf(F::ONE)];
    for (b, x) in r.iter().enumerate().rev() {
        let mut u = Vec::with_capacity(2 * t.len());
        for e in &t {
            let p = if b + 1 == r.len() { x.clone() } else { c.mul(e, x) };
            u.push(e.add(&p));
            u.push(p);
        }
        u.truncate(n.div_ceil(1 << b));
        t = u;
    }
    t
}
pub(crate) fn horner(c: &mut Cx, v: &[Fv], g: &Fv) -> Fv {
    let mut a = v.last().unwrap().clone();
    for x in v[..v.len() - 1].iter().rev() {
        a = c.mul_add(&a, g, x);
    }
    a
}
/// Tables of the products over subsets of s, three variables to a table.
pub(crate) fn tensors<T: Clone>(c: &mut Cx, s: &[T], one: T, mul: fn(&mut Cx, &T, &T) -> T) -> Vec<Vec<T>> {
    let table = |g: &[T]| {
        let mut t = vec![one.clone()];
        for x in g {
            for i in 0..t.len() {
                let p = if i == 0 { x.clone() } else { mul(c, &t[i], x) };
                t.push(p);
            }
        }
        t
    };
    s.chunks(3).map(table).collect()
}
/// The sum of v_p times the product that p selects.
pub(crate) fn tensor_fold(c: &mut Cx, v: &[Fv], tb: &[Vec<Fv>]) -> Fv {
    let mut v = v.to_vec();
    for t in tb {
        v = v.chunks(t.len()).map(|g| c.dot(g[1..].iter().zip(&t[1..]), &g[0])).collect();
    }
    assert!(v.len() == 1);
    v.pop().unwrap()
}
/// a / b_i for all i
pub fn quotients(c: &mut Cx, a: &Fv, b: &[Fv]) -> Vec<Fv> {
    b.iter().zip(batch_inv(&values(b))).map(|(d, i)| c.div_by(a, d, a.v * i)).collect()
}
/// (1 + r) / r, which rules out r = 0
pub(crate) fn odds(c: &mut Cx, r: &[Fv]) -> Vec<Fv> {
    let f = |(x, i): (&Fv, F)| {
        let n = c.not(x);
        c.div_by(&n, x, n.v * i)
    };
    r.iter().zip(batch_inv(&values(r))).map(f).collect()
}
/// A sum round, at the challenge plus a pad.
pub fn sum_round(c: &mut Cx, tr: &mut Transcript, rd: &mut Reader, t: &mut Fv, pad: &Fv) -> Fv {
    sum_round_cut(c, tr, rd, t, pad, false)
}
/// The same, keeping only the low eight bits of word 2 if short is set.
pub fn sum_round_cut(c: &mut Cx, tr: &mut Transcript, rd: &mut Reader, t: &mut Fv, pad: &Fv, short: bool) -> Fv {
    let m = tr.elems(c, rd, 2);
    let mut r = tr.challenge().add(pad);
    if short {
        let (mut w, low) = (r.unpack(), c.ck(255));
        w[2] = c.and(&w[2], &low);
        r = Fv::pack(&w);
    }
    let u = c.mul_add(&r, &m[1], &t.add(&m[1]));
    *t = c.mul_add(&r, &u, &m[0]);
    r
}
pub(crate) fn sum_rounds(c: &mut Cx, tr: &mut Transcript, rd: &mut Reader, t: &mut Fv, n: usize) -> Vec<Fv> {
    (0..n).map(|_| sum_round(c, tr, rd, t, &Fv::default())).collect()
}
/// A round of a row fold. If gf > 0, its message ends in a nonce and gf bits of the state are ground.
fn fold_round(c: &mut Cx, tr: &mut Transcript, rd: &mut Reader, t: &mut Fv, gf: usize) -> Fv {
    if gf == 0 {
        return sum_round(c, tr, rd, t, &Fv::default());
    }
    let m = tr.fresh(c, &rd.take(7));
    c.bits(&tr.st[0], gf as u32, 64);
    c.stage("grinding");
    let (r, h0, h2) = (Fv::pack(&tr.st[1..]), Fv::pack(&m), Fv::pack(&m[3..]));
    let u = c.mul_add(&r, &h2, &t.add(&h2));
    *t = c.mul_add(&r, &u, &h0);
    r
}
/// An eq round at r. Returns the challenge and the factors of the two elements sent.
fn eq_round(c: &mut Cx, tr: &mut Transcript, rd: &mut Reader, t: &mut Fv, r: &Fv) -> [Fv; 3] {
    let m = tr.elems(c, rd, 2);
    let x = tr.challenge();
    let (w1, w2) = (r.add(&x), c.mul_add(&x, &x, r));
    *t = c.dot([(&w1, &m[0]), (&w2, &m[1])], t);
    [x, w1, w2]
}

/// The constants r_e = x^(2^e) / (1 + x^(2^e)).
pub fn fixed_r(e: usize) -> u64 {
    static C: std::sync::OnceLock<[u64; 6]> = std::sync::OnceLock::new();
    C.get_or_init(|| std::array::from_fn(|e| kmul(1 << (1 << e), kinv(1 ^ 1 << (1 << e)))))[e]
}
/// 1 / eq(r_3..r_5, i)
pub fn dot_weight(i: usize) -> u64 {
    static C: std::sync::OnceLock<[u64; 8]> = std::sync::OnceLock::new();
    C.get_or_init(|| std::array::from_fn(|i| kinv((0..3).fold(1, |s, b| kmul(s, fixed_r(3 + b) ^ (!i >> b & 1) as u64)))))[i]
}
/// Places in the mask row G: the word (24, 168), and the pads of N1.
pub const PAD_STAR: usize = 96;
pub const PAD_SKIP: usize = 128;
/// The place of pad number i after those of N1: 97 to 127, then 191 on.
pub fn pad_place(i: usize) -> usize {
    if i < 31 {
        97 + i
    } else {
        160 + i
    }
}
/// In the larger zone, masks and pads lie 256 places further on.
pub fn pad_shift(sh: &Shape) -> usize {
    (sh.zb() << sh.lo()).saturating_sub(256)
}
/// The first of the eight blocks that mask L2.
pub fn mask_block(sh: &Shape) -> usize {
    (64 + pad_shift(sh)) >> sh.lo()
}
/// How the weights of the pads build up: a new pad with its factor, or a sum round that scales all so far.
enum Pad {
    Add(Fv),
    Scale(Fv),
}

/// y_j = sum_i (x^i)^(2^-j) s_i
fn moore_mul(s: &[F]) -> Vec<F> {
    let s = F8::pack(s);
    let row = |m: &[u64; 64]| {
        let mut w = W8::zero();
        for (s, m) in s.iter().zip(m.chunks_exact(8)) {
            w.fmak(*s, unsafe { V::load(m.as_ptr()) });
        }
        w.sum()
    };
    moore().iter().map(row).collect()
}

/// What the front hands on.
struct Front {
    t: Fv,
    /// powers of alpha; 1, eta, eta^2, times eta'
    ap: Vec<Fv>,
    mu: Vec<Fv>,
    /// the challenges y
    y: Vec<Fv>,
    /// narrow: z and sigma_6(z)
    z: Fv,
    s6: Fv,
    /// wide: the row point of claim 1, the challenges of the block bits e, and L_delta(z)
    gates: Vec<Fv>,
    blocks: Vec<Fv>,
    lagrange: Vec<Fv>,
    /// with a product lane: the point xq on gates and equations
    xq: Vec<Fv>,
}

/// An eq round of degree n at r.
fn high_round(c: &mut Cx, tr: &mut Transcript, rd: &mut Reader, t: &mut Fv, r: &Fv, n: usize) -> Fv {
    let m = tr.elems(c, rd, n);
    let x = tr.challenge();
    let w: Vec<Fv> = powers(c, &x, n)[1..].iter().map(|y| y.add(r)).collect();
    *t = c.dot(w.iter().zip(&m), t);
    x
}
/// X1 to X3, for 2^e equations. Returns the lane's claim, the challenges x' that remain, and xq so far.
fn product_front(c: &mut Cx, e: usize, ng: usize, tr: &mut Transcript, rd: &mut Reader) -> (Fv, Vec<Fv>, Vec<Fv>) {
    let (rho, mut t) = (squares(c, tr.challenge(), e - 1), Fv::default());
    let x1: Vec<Fv> = rho.iter().map(|r| high_round(c, tr, rd, &mut t, r, 5)).collect();
    let v = tr.elems(c, rd, 10);
    let g = squares(c, tr.challenge(), 4);
    let (a, b) = (prod(c, &[0, 2, 4, 6].map(|i| v[i].clone())), prod(c, &[1, 3, 5, 7].map(|i| v[i].clone())));
    t = c.dot([(&a, &v[8]), (&b, &v[9])], &t);
    let (a, b) = (fold(c, &v[..8], &g[..3]), fold(c, &v[8..], &g[..1]));
    let mut t = c.dot([(&g[3], &a.add(&b)), (&g[4], &t)], &a);
    let ex = e.saturating_sub(ng);
    let xq = g[..4].iter().chain(&x1[..ex]).map(|r| high_round(c, tr, rd, &mut t, r, 8)).collect();
    (t, x1[ex..].to_vec(), xq)
}

/// N0 to N4
fn narrow_front(c: &mut Cx, sh: &Shape, tr: &mut Transcript, rd: &mut Reader, pads: &mut Vec<Pad>) -> Front {
    let ring = sh.ring.filter(|g| g.lane());
    let (lane, shared, mut xq) = ring.map_or_else(Default::default, |g| product_front(c, g.e + g.kc, sh.nb + 2, tr, rd));
    let n = sh.nb + 2 - shared.len();
    let ps = squares(c, tr.challenge(), n);
    let mu = powers(c, &ps[n], 2 + ring.is_some() as usize);
    let r: Vec<Fv> = (0..6).map(|e| c.cf(F::k(fixed_r(e)))).chain(shared.iter().chain(&ps[..n]).cloned()).collect();
    let quotient = tr.elems(c, rd, 63);
    let z = tr.challenge();
    let zp = squares(c, z.clone(), 6);
    let s6 = zp[6].add(&zp[4]).add(&zp[2]).add(&zp[0]);
    c.div(&mu[0], &s6);
    c.stage("N1");
    let t = horner(c, &quotient, &z);
    let mut t = c.mul(&t, &s6);
    if ring.is_some() {
        t = c.mul_add(&mu[3], &lane, &t);
    }
    let mut y = vec![];
    for r in &r {
        if (6..6 + shared.len()).contains(&y.len()) {
            y.push(high_round(c, tr, rd, &mut t, r, 8));
            xq.push(y[y.len() - 1].clone());
            continue;
        }
        let [x, w1, w2] = eq_round(c, tr, rd, &mut t, r);
        y.push(x);
        pads.extend([Pad::Add(w1), Pad::Add(w2)]);
    }
    let mut l1 = Fv::default();
    if sh.zk {
        let m = tr.elems(c, rd, 2);
        l1 = tr.challenge();
        let u = c.mul_add(&l1, &m[1], &m[0]);
        t = c.mul_add(&l1, &u, &t);
        pads.extend([Pad::Add(l1.clone()), Pad::Add(c.mul(&l1, &l1))]);
    }
    let slots = 9 * ring.is_some() as usize;
    let v = tr.elems(c, rd, 6 + slots);
    let ap = powers(c, &tr.challenge(), 8 + slots);
    if slots > 0 {
        let f: Vec<Fv> = (0..4).map(|j| c.mul_add(&v[6 + 2 * j], &v[7 + 2 * j], &v[14])).collect();
        let f = prod(c, &f);
        t = c.dot(v[6..].iter().zip(&ap[9..]).chain([(&f, &mu[3])]), &t);
    }
    for (l, a) in [(0, 1), (1, 3), (2, 6)] {
        let u = if l == 0 { v[1].add(&ap[a]) } else { c.mul_add(&mu[l], &v[2 * l + 1], &ap[a]) };
        t = c.dot([(&v[2 * l], &u), (&v[2 * l + 1], &ap[a + 1])], &t);
        if sh.zk {
            pads.extend([Pad::Add(c.mul(&l1, &ap[a])), Pad::Add(c.mul(&l1, &ap[a + 1]))]);
        }
    }
    Front { t, ap, mu, y, z, s6, gates: vec![], blocks: vec![], lagrange: vec![], xq }
}

/// (x^s)^(2^j)
fn frob_x(s: u32, j: usize) -> u64 {
    (0..j).fold(1 << s, |a, _| kmul(a, a))
}
/// W0 to W5
fn wide_front(c: &mut Cx, sh: &Shape, tr: &mut Transcript, rd: &mut Reader) -> Front {
    let (lt, zero) = (sh.nb - 11, Fv::default());
    let theta = squares(c, tr.challenge(), 19);
    let rho = Fv::pack(&tr.more(c));
    let kappa = [tr.more(c), tr.more(c)].concat();
    let ps = squares(c, rho, sh.nb + 2);
    let mu = powers(c, &ps[sh.nb + 2], 2);
    let r: Vec<Fv> = (3..6).map(|e| c.cf(F::k(fixed_r(e)))).chain(ps[..sh.nb + 2].iter().cloned()).collect();
    let mut glue = zero.clone();
    let y: Vec<Fv> = r.iter().map(|r| eq_round(c, tr, rd, &mut glue, r)[0].clone()).collect();
    // W2, W3
    let mut v = tr.elems(c, rd, 7);
    let mut s = zero.clone();
    for e in &v {
        s.acc(e);
        s = c.mul(&s, &s);
    }
    v.push(s);
    let g = powers(c, &tr.challenge(), 7);
    let h255 = c.dot(v[1..].iter().zip(&g[1..]), &v[0]);
    let mut h = tr.elems(c, rd, 765);
    h.insert(255, h255);
    let s = sigmas(c, tr.challenge(), 9);
    c.div(&mu[0], &s[8]);
    c.stage("W3");
    for x in s.chunks(3) {
        let e = tensors(c, x, mu[0].clone(), Cx::mul).concat();
        h = h.chunks(e.len()).map(|q| c.dot(q[1..].iter().zip(&e[1..]), &q[0])).collect();
    }
    let den: Vec<Fv> = (0..256).map(|d| s[0].add(&c.cf(F::k(omega(d))))).collect();
    let lagrange = quotients(c, &s[8], &den);
    // W4
    let (mut t, mut x) = (h.pop().unwrap(), vec![]);
    for _ in 0..lt + 15 {
        let m = tr.elems(c, rd, 3);
        let r = tr.challenge();
        let u = c.mul_add(&r, &m[2], &m[1]);
        let u = c.mul_add(&r, &u, &t.add(&m[1]).add(&m[2]));
        t = c.mul_add(&r, &u, &m[0]);
        x.push(r);
    }
    // the weight Omega_gamma at these challenges
    let gq: Vec<Fv> = x[lt + 1..].iter().rev().cloned().collect();
    let blocks: Vec<Fv> = x[lt..lt + 1].iter().chain(&x[..lt]).cloned().collect();
    let pt: Vec<Fv> = gq[6..7].iter().chain(&blocks[..1]).chain(&gq[10..]).chain(&blocks[1..]).map(|x| c.not(x)).collect();
    let mut kq = vec![];
    for k in &kappa {
        let mut p = vec![k.clone()];
        for i in 0..lt + 12 {
            let u = c.mulk(&p[i], &p[i]);
            p.push(u);
        }
        kq.push(p);
    }
    let steps = eq_prefix(c, &gq[7..10], 6);
    let mut weight = zero.clone();
    for j in (0..8).rev() {
        let (u, tau) = (eq_prefix(c, &theta[j..j + 3], 8), eq_prefix(c, &theta[j + 3..j + 5], 4));
        let mut f = vec![];
        for b in 0..8 {
            let v: Vec<Fv> = pt.iter().zip(&kq[b][j..]).map(|(x, k)| x.add(k.f())).chain([u[b].clone()]).collect();
            f.push(prod(c, &v));
        }
        let q: Vec<Fv> = (0..6).map(|b| f[b].add(&f[6]).add(&f[7].scalek(frob_x(5 - b as u32, j)))).collect();
        let mut v = vec![c.dot(steps.iter().zip(&q), &zero), mle(c, &lagrange, &theta[j + 5..j + 13])];
        v.extend((0..6).map(|i| c.not(&gq[i].scalek(1 ^ frob_x(1 << i, j)))));
        let v = prod(c, &v);
        let psi = (0..4).fold(zero.clone(), |a, i| a.add(&tau[i].scalek(PSI[i])));
        weight = c.dot([(&v, &psi), (&weight, &g[1])], &zero);
    }
    // W5
    let v = tr.elems(c, rd, 7);
    let u = c.mul_add(&v[0], &v[1], &v[2]);
    c.enforce(&weight, &u, &t);
    c.stage("W5");
    let ap = powers(c, &tr.challenge(), 9);
    let mu = vec![ap[9].clone(), c.mul(&mu[1], &ap[9]), c.mul(&mu[2], &ap[9])];
    let mut t = c.dot([(&v[0], &ap[1]), (&v[1], &ap[2]), (&glue, &mu[0])], &v[2]);
    for l in [1, 2] {
        let u = c.mul_add(&mu[l], &v[2 * l + 2], &ap[3 * l]);
        t = c.dot([(&v[2 * l + 1], &u), (&v[2 * l + 2], &ap[3 * l + 1])], &t);
    }
    let (y, gates) = ([&y[..3], &y].concat(), [&gq[6..], &gq[..6]].concat());
    Front { t, ap, mu, y, z: zero.clone(), s6: zero, gates, blocks, lagrange, xq: vec![] }
}
/// The ring-switched weight of a wide front at the end point o. It takes the 2^63-th roots of o as advice, and
/// squares them back.
fn wide_ring(c: &mut Cx, f: &Front, ell: &[Fv], coins: &[Fv; 2], o: &[Fv]) -> Fv {
    let mut r: Vec<Fv> = o.iter().map(|x| c.elem(x.v.frob(129))).collect();
    let u: Vec<Fv> = ell.iter().chain(&f.blocks).map(|x| c.not(x)).collect();
    let mut a = Fv::default();
    for j in (0..64).rev() {
        for (x, y) in r.iter_mut().zip(o) {
            if j == 0 {
                c.enforce(x, x, y);
                *x = y.clone();
            } else if j < 63 {
                *x = c.mul(x, x);
            }
        }
        let mut e: Vec<Fv> = u.iter().zip(r[..9].iter().chain(&r[19..])).map(|(x, y)| x.add(y)).collect();
        let phi = |i: usize| c.cf(F::k(PHI[i])).add(&r[10].scalek(PHI[i] ^ PHI[i + 1]));
        let (p0, p2) = (phi(0), phi(2));
        e.push(c.mul_add(&r[11], &p0.add(&p2), &p0));
        e.push(mle(c, &f.lagrange, &[&r[9..10], &r[12..19]].concat()));
        let e = prod(c, &e);
        a = c.dot([(&e, &coins[j / 32]), (&a, &a)], &Fv::default());
    }
    a
}

/// The hash calls of a test's openings, computed sixteen at a time before the gadget code asks for them.
fn look_ahead(c: &mut Cx, rd: &Reader, sh: &Shape, level: usize, width: usize, xs: &[u64], trees: &Trees) {
    let (d, t) = (sh.lv[level].height(), xs.len());
    let leaf = (width + trees.index()).div_ceil(8);
    if leaf > 15 + trees.keyed() as usize {
        return; // more than one chunk
    }
    let n = leaf + d - 1;
    let mut keys: Vec<[Dg; 2]> = (0..d).map(|h| trees.node(level, h, None)).collect();
    let mut a = std::mem::take(&mut c.ahead);
    a.clear();
    a.resize(t.next_multiple_of(16) * n, Ahead::default());
    let mut side = vec![0; a.len()]; // which four input words take the previous digest
    for (j, &x) in xs.iter().enumerate() {
        let mut rd = Reader { i: rd.i + j * (width + 4 * sh.lv[level].digests().1), ..Reader::new(&rd.p) };
        let p = &mut a[j * n..(j + 1) * n];
        keys[d - 1] = trees.node(level, d - 1, Some(j));
        let key = |h: usize| &keys[h][(x >> h & 1) as usize];
        p[0].x[..4].copy_from_slice(key(0));
        for s in 0..width {
            p[s / 8].x[4 + s % 8] = rd.word();
        }
        if trees.index() == 1 {
            p[width / 8].x[4 + width % 8] = (level as u64) << 40 | x;
        }
        for s in 0..leaf {
            p[s].lf = trees.leaf_lf(s, width);
        }
        for u in 0..d - 1 {
            let (q, e) = (&mut p[leaf + u], (x >> u & 1) as usize);
            q.lf = trees.node_lf();
            q.x[..4].copy_from_slice(key(u + 1));
            q.x[8 - 4 * e..12 - 4 * e].copy_from_slice(&rd.digest());
            side[j * n + leaf + u] = 1 + e;
        }
    }
    for g in (0..t).step_by(16) {
        for s in 0..n {
            let load = |o: usize| {
                let mut v: [V; 16] = std::array::from_fn(|l| unsafe { V::load(a[(g + l) * n + s].x[o..o + 8].as_ptr()) });
                transpose16(&mut v);
                v
            };
            let (k, m) = (load(0), load(4));
            let out = digests16(&compress16(&std::array::from_fn(|i| k[i]), &m, V::zero(), V::zero(), a[g * n + s].lf));
            for l in 0..16 {
                let i = (g + l) * n + s;
                a[i].out = out[l];
                if s + 1 < n {
                    a[i + 1].x[4 * side[i + 1]..][..4].copy_from_slice(&out[l]);
                }
            }
        }
    }
    a.truncate(t * n);
    (c.ahead, c.ahead_at) = (a, 0);
}

/// A test: reads the grinding and index bits, opens the columns, and checks them against the root. f is called on
/// each column with sigma_s(omega) for s < m. Returns its results and, if asked, gamma. solve serves the codec.
pub(crate) fn test<T>(
    c: &mut Cx,
    tr: &mut Transcript,
    rd: &mut Reader,
    sh: &Shape,
    level: usize,
    m: usize,
    root: &[Kv],
    gamma: bool,
    solve: Option<Solve>,
    mut f: impl FnMut(&mut Cx, Vec<Kv>, Vec<Kv>) -> T,
) -> (Vec<T>, Fv) {
    let (lv, width) = (&sh.lv[level], sh.leaf(level));
    let (d, t, n, free) = (lv.height(), lv.t, lv.coins(), lv.free());
    let w = tr.squeeze(c, n + 3 * gamma as usize);
    let xs = lv.points(&w.iter().map(|k| k.v()).collect::<Vec<_>>());
    let mut bits = Vec::with_capacity(64 * n);
    if lv.draw == Draw::Tree {
        assert!(c.mode == Mode::Native, "no circuit verifies a single tree");
        c.need(w[0].v().trailing_zeros() >= lv.g as u32);
        bits.extend(xs.iter().flat_map(|x| (0..d).map(move |i| x >> i & 1)).map(|b| c.ck(b)));
    } else {
        for i in 0..n {
            bits.extend(c.bits(&w[i], if i == 0 { lv.g as u32 } else { 0 }, 64));
        }
    }
    c.stage("grinding");
    let keys: Vec<Dv> = (0..d).map(|i| class_key(c, &tr.km, i)).collect();
    let trees = tr.plain.as_ref().map_or(Trees::Keyed(dval(&tr.km)).bare(sh.compact), |p| Trees::Plain(p.dom));
    let keyed_calls = trees.keyed();
    assert!(keyed_calls || lv.draw == Draw::Strata);
    // the first chaining value of the root's hash, and that of its later chunks and parents
    let (mut chain, top) = match trees {
        Trees::Plain(dom) => (c.cd(&start(Use::Root, level as u64, 0, &dom)), c.cd(&IVW)),
        _ => (class_key(c, &tr.km, 31), class_key(c, &tr.km, 31)),
    };
    let mut starts: Vec<[Dg; 2]> = (0..d).map(|h| trees.node(level, h, None)).collect();
    if let Some(k) = &mut rd.codec {
        assert!(keyed_calls, "the compact form is for keyed calls");
        k.openings(&mut rd.p, rd.i, sh, level, &dval(&tr.km), &xs, solve);
    }
    // with groups, the nodes under the root are sent once
    let mut tops = vec![];
    if let Draw::Groups(_) = lv.draw {
        let r;
        (tops, r) = keyed(c, &top, &(0..8 * lv.s).map(|_| In::New(rd.word())).collect::<Vec<_>>());
        c.eqd(&r, root);
    }
    if c.mode != Mode::Setup {
        look_ahead(c, rd, sh, level, width, &xs, &trees);
    }
    let (mut out, mut chunks) = (Vec::with_capacity(t), vec![]);
    let (zero, basis) = (Kv::default(), cantor());
    for j in 0..t {
        let (b, base) = (&bits[j * free..(j + 1) * free], (lv.group(j) as u64) << free);
        let mut index = c.ck((level as u64) << 40 | base);
        for i in 0..free * trees.index() {
            index.acc_bit(&b[i], 1 << i);
        }
        let mut column: Vec<In> = (0..width).map(|_| In::New(rd.word())).collect();
        starts[d - 1] = trees.node(level, d - 1, Some(j));
        // a plain call starts from the value that the side bit selects
        let key = |c: &Cx, h: usize| -> Dv {
            let k = &starts[h];
            if keyed_calls { keys[h].clone() } else { std::array::from_fn(|i| c.ck(k[0][i]).xor(&b[h].scale(k[0][i] ^ k[1][i]))) }
        };
        let first = key(c, 0);
        let (mut column, mut cur) = if keyed_calls {
            column.extend([In::Wire(&index)].into_iter().take(trees.index()));
            keyed(c, &first, &column)
        } else {
            prefixed(c, &first, &column)
        };
        column.truncate(width);
        for h in 1..d {
            let k = key(c, h);
            cur = c.node(&zero, trees.node_lf(), &k, &cur, &b[h - 1], &rd.digest());
        }
        match lv.draw {
            Draw::Strata => {
                // the top pair is message block j of the root's hash
                let (counter, flags) = if keyed_calls { (j as u64 / 16, lfk(j, 8 * t)) } else { place(j, 8 * t) };
                let counter = c.ck(counter);
                chain = c.node(&counter, flags, &chain, &cur, &b[d - 1], &rd.digest());
                if flags >> 32 & END != 0 {
                    chunks.push(std::mem::replace(&mut chain, top.clone()));
                }
            }
            Draw::Groups(e) => select(c, &tops[lv.group(j) << (e + 3)..][..8 << e], &b[d - 1..], &cur),
            Draw::Tree => {
                let r = c.node(&zero, lfk(0, 8), &top, &cur, &b[d - 1], &rd.digest());
                c.eqd(&r, root);
            }
        }
        let sigma = |s: usize| {
            if c.mode != Mode::Setup {
                return c.ck(omega(xs[j] >> s));
            }
            let mut k = c.ck(omega(base >> s));
            for i in s..free {
                k.acc_bit(&b[i], basis[i - s]);
            }
            k
        };
        let points = (0..m).map(sigma).collect();
        out.push(f(c, column, points));
    }
    if lv.draw == Draw::Strata {
        let r = parents(c, &top, KEYED * keyed_calls as u64, &chunks, true);
        c.eqd(&r, root);
    }
    c.stage("root");
    (out, if gamma { Fv::pack(&w[n..n + 3]) } else { Fv::default() })
}
/// The digest among tops that at most three bits select is cur. The sum over eq(b, i) is written by monomials in b.
fn select(c: &mut Cx, tops: &[Kv], b: &[Kv], cur: &Dv) {
    let mut v = tops.to_vec();
    for s in 0..b.len() {
        for i in (0..v.len()).filter(|i| i / 4 >> s & 1 == 1) {
            v[i] = v[i].xor(&v[i - (4 << s)]);
        }
    }
    let one = c.ck(1);
    let mono = tensors(c, b, one, Cx::mulk).concat();
    assert!(4 * mono.len() == v.len());
    let parts: [fn(&[Kv]) -> Fv; 2] = [|d| Fv::pack(d), |d| d[3].f().clone()];
    for part in parts {
        let p: Vec<Fv> = v.chunks(4).map(part).collect();
        c.dot_is(&mono[1..].iter().map(|m| m.f()).zip(&p[1..]).collect::<Vec<_>>(), &p[0].add(&part(cur)));
    }
}

/// The rows of the matrix that gives the coordinates of an element in the basis 1, z, z^2 over K.
pub fn coordinates(z: F) -> [[u64; 3]; 3] {
    let (a, b) = (z.0, (z * z).0);
    let d = kinv(kmul(a[1], b[2]) ^ kmul(a[2], b[1]));
    let (r1, r2) = ([0, kmul(b[2], d), kmul(b[1], d)], [0, kmul(a[2], d), kmul(a[1], d)]);
    [[1, kmul(a[0], r1[1]) ^ kmul(b[0], r2[1]), kmul(a[0], r1[2]) ^ kmul(b[0], r2[2])], r1, r2]
}

/// What the openings leave for the last check.
#[derive(Default)]
struct Opened {
    /// the challenges that bind position bits
    o: Vec<Fv>,
    /// for each upper level: its points, the powers of gamma, and the number of challenges before it
    levels: Vec<(Vec<Vec<Fv>>, Vec<Fv>, usize)>,
    h: Vec<Fv>,
    seeds: Vec<Kv>,
    g: Vec<Kv>,
    g2: Vec<Kv>,
    /// the challenges of P3
    rows: Vec<Fv>,
    high: Vec<Fv>,
    /// columns and points of the last test, and the powers of its gamma
    last: Vec<(Vec<Kv>, Vec<Kv>)>,
    gamma: Vec<Fv>,
}

/// Folds a column. It holds words at level 0 (but for the mask row) and after step H, and elements otherwise.
pub(crate) fn folded(c: &mut Cx, sh: &Shape, l: usize, comb: &[Fv], x: &[Kv]) -> Fv {
    let plain = if l == 0 { x.len() - 3 * sh.zk as usize } else { x.len() * sh.row.is_some() as usize };
    let x: Vec<Fv> = x[..plain].iter().map(|k| k.f().clone()).chain(x[plain..].chunks(3).map(Fv::pack)).collect();
    c.dot(comb.iter().zip(&x), &Fv::default())
}

/// O_0 to the sum rounds of P3. comb holds the weights that fold a column of level 0.
fn openings(
    c: &mut Cx,
    sh: &Shape,
    tr: &mut Transcript,
    rd: &mut Reader,
    t: &mut Fv,
    mut root: Vec<Kv>,
    mut comb: Vec<Fv>,
) -> Opened {
    let (last, zero, one) = (sh.lv.len() - 1, Fv::default(), c.cf(F::ONE));
    let mut o = Opened::default();
    let column = |c: &mut Cx, l: usize, comb: &[Fv], x: Vec<Kv>, p: Vec<Kv>| (folded(c, sh, l, comb, &x), lifted(&p));
    for l in 0..last {
        let next = tr.fresh(c, &rd.take(4));
        let (mut vs, mut points) = (vec![], vec![]);
        if let Some(pin) = sh.pinned(l + 1) {
            o.seeds = tr.squeeze(c, 2 * pin.rho);
            o.g = tr.fresh(c, &rd.take(sh.k1() + 1));
            o.g.pop();
        } else {
            points.push(sigmas(c, tr.challenge(), sh.m(l) - 1));
            vs.push(Fv::pack(&tr.fresh(c, &rd.take(4))));
        }
        let (a, gamma) = test(c, tr, rd, sh, l, sh.m(l), &root, true, None, |c, x, p| column(c, l, &comb, x, p));
        for (v, p) in a {
            vs.push(v);
            points.push(p);
        }
        let g = powers(c, &gamma, vs.len());
        *t = c.dot(vs.iter().zip(&g[1..]), t);
        o.levels.push((points, g, o.o.len()));
        let r: Vec<Fv> = (0..sh.lv[l + 1].k).map(|_| fold_round(c, tr, rd, t, sh.gf)).collect();
        comb = eq_prefix(c, &r, 1 << r.len());
        o.o.extend(r);
        root = next;
    }
    let Some(pin) = sh.pin else {
        // P: the last row is sent in the clear
        let m = sh.m(last);
        o.h = tr.fresh(c, &rd.take(3 * sh.nfin + 1)).chunks_exact(3).map(Fv::pack).collect();
        let solve = |xs: &[u64], cols: &mut [Vec<u64>]| codec::clear(&values(&comb), &values(&o.h), m, xs, cols);
        let dropped = (sh.width(last) - 3..sh.width(last), &solve as _);
        let (a, gamma) = test(c, tr, rd, sh, last, m, &root, true, Some(dropped), |c, x, p| column(c, last, &comb, x, p));
        let (vs, points): (Vec<Fv>, _) = a.into_iter().unzip();
        let g = powers(c, &gamma, vs.len());
        *t = c.dot(vs.iter().zip(&g[1..]), t);
        o.levels.push((points, g, o.o.len()));
        o.high = sum_rounds(c, tr, rd, t, m);
        o.o.extend_from_slice(&o.high);
        return o;
    };
    // P1
    let (mm, mp) = (pin.mm, sh.mp());
    let r = sum_rounds(c, tr, rd, t, mm);
    let rest: Vec<Fv> = r.iter().map(|x| c.not(x)).collect();
    o.o.extend(r);
    o.h = tr.elems(c, rd, sh.nfin >> mm);
    let z = tr.st.clone();
    let u = c.word(kinv(z[2].v()));
    c.enforcek(&z[2], &u, &c.ck(1));
    let ze = sigmas(c, Fv::pack(&z), mp - mm - 1);
    o.g2 = tr.fresh(c, &rd.take(sh.k2() + 1));
    o.g2.pop();
    let tb = tensors(c, &ze, one.clone(), Cx::mul);
    let tops: Vec<Fv> = o.g2.iter().skip((1 << mm) - 1).step_by(1 << mm).map(|k| k.f().clone()).collect();
    let (a, b, u) = (tensor_fold(c, &tops, &tb), tensor_fold(c, &o.h, &tb), prod(c, &rest));
    c.enforce(&a, &u, &b);
    let inv = quotients(c, &one, &rest);
    c.stage("P1");
    let (z1, z2, basis) = (ze[0].clone(), ze[1].add(&ze[0]), coordinates(ze[0].v));
    // P2
    let solve = |xs: &[u64], cols: &mut [Vec<u64>]| {
        let words = |v: &[Kv]| v.iter().map(|k| k.v()).collect::<Vec<_>>();
        let tie = codec::Tie { comb: values(&comb), inv: values(&inv), basis };
        codec::pinned(&tie, &words(&o.seeds[..2 * pin.rho]), &words(&o.g), &words(&o.g2), mp, xs, cols)
    };
    let (a, gamma) = test(c, tr, rd, sh, last, mp, &root, true, Some((0..2, &solve)), |c, x, p| {
        let v = c.dot(comb.iter().zip(&x.chunks(3).map(Fv::pack).collect::<Vec<_>>()), &zero);
        let u: Vec<Fv> = inv.iter().zip(&p).map(|(a, b)| a.add(b.f())).collect();
        let u = prod(c, &u);
        let w = (u.v * v.v).0;
        let e = basis.map(|r| c.word(kmul(r[0], w[0]) ^ kmul(r[1], w[1]) ^ kmul(r[2], w[2])));
        c.dot_is(&[(&u, &v), (e[1].f(), &z1), (e[2].f(), &z2)], e[0].f());
        let y = c.mulk(&p[mm], &e[2]).xor(&e[1]);
        let y = c.mulk(&p[mm], &y).xor(&e[0]);
        (Fv::pack(&[Kv::default(), y, Kv::default()]), (x, p))
    });
    let (vs, cols): (Vec<Fv>, _) = a.into_iter().unzip();
    o.last = cols;
    o.gamma = powers(c, &gamma, vs.len());
    *t = c.dot(vs.iter().zip(&o.gamma[1..]), t);
    // P3
    o.rows = sum_rounds(c, tr, rd, t, sh.width(last).next_power_of_two().trailing_zeros() as usize);
    o.high = sum_rounds(c, tr, rd, t, mp - mm);
    o.o.extend_from_slice(&o.high[..sh.m(last) - mm]);
    o
}

/// The last check of P3. wt is the front's weight at the end point.
fn closing(c: &mut Cx, sh: &Shape, o: &Opened, mut wt: Fv, t: &Fv) -> F {
    let zero = Fv::default();
    let k = odds(c, &o.o);
    let mut acc = zero.clone();
    for (l, (points, g, at)) in o.levels.iter().enumerate() {
        let mut e = vec![];
        for s in points {
            let f: Vec<Fv> = s.iter().zip(&k[*at..]).map(|(a, b)| a.add(b)).collect();
            e.push(prod(c, &f));
        }
        acc = c.dot(e.iter().zip(&g[1..]), &acc);
        for r in &o.o[*at..o.levels.get(l + 1).map_or(o.o.len(), |q| q.2)] {
            acc = c.mul(&acc, r);
        }
    }
    wt.acc(&acc);
    let h = mle(c, &o.h, &o.high);
    let Some(pin) = sh.pin else {
        c.enforce(&h, &wt, t);
        return h.v * wt.v + t.v;
    };
    let (mm, mu, last) = (pin.mm, 1 << pin.mm, sh.lv.len() - 1);
    for r in &o.high[sh.m(last) - mm..] {
        wt = c.mul_add(&wt, r, &wt);
    }
    let (ki, ka) = (odds(c, &o.rows), odds(c, &o.high));
    let n = sh.k1().max(sh.k2());
    let (ei, ea) = (eq_prefix(c, &o.rows, sh.width(last)), eq_prefix(c, &o.high, n.div_ceil(mu)));
    let mut cp = vec![];
    for s in o.seeds.chunks(2).take(pin.rho) {
        let (mut u, mut a) = (s[0].f().clone(), s[1].clone());
        for (b, k) in ki.iter().enumerate() {
            if b > 0 {
                a = c.mulk(&a, &a);
            }
            u = c.mul(&u, &k.add(a.f()));
        }
        cp.push(u);
    }
    let word = |v: &[Kv], i: usize| v.get(i).cloned().unwrap_or_default();
    let gp: Vec<Fv> = (0..n).map(|i| Fv::pack(&[word(&o.g, i), word(&o.g2, i), Kv::default()])).collect();
    let [cp, gp] = [cp, gp].map(|v| (0..mu).map(|i| c.dot(v.iter().skip(i).step_by(mu).zip(&ea), &zero)).collect::<Vec<_>>());
    let mut e = vec![];
    for ((x, s), g) in o.last.iter().zip(&o.gamma[1..]) {
        let one = c.ck(1);
        let tb: Vec<Vec<Fv>> = tensors(c, &s[..mm], one, Cx::mulk).iter().map(|x| lifted(x)).collect();
        let (u, a, b) = (c.dot(lifted(x).iter().zip(&ei), &zero), tensor_fold(c, &cp, &tb), tensor_fold(c, &gp, &tb));
        let f: Vec<Fv> = s[mm..].iter().zip(&ka).map(|(a, b)| b.add(a.f())).chain([g.clone()]).collect();
        e.push((c.mul_add(&u, &a, &b), prod(c, &f)));
    }
    let (e, pa, pi) = (c.dot(e.iter().map(|x| (&x.0, &x.1)), &zero), prod(c, &o.high), prod(c, &o.rows));
    let u = c.dot([(&e, &pa), (&h, &wt)], &zero);
    c.enforce(&u, &pi, t);
    u.v * pi.v + t.v
}

/// Whoever knows the matrices supplies the two hints.
pub trait Hints {
    /// v1. The row weights are L_i(z) eq(rows, j) for a narrow shape, and eq(rows, .) for a wide one.
    fn bits(&mut self, wide: bool, rows: &[F], z: F, alpha: F, ell: &[F], s: &[F]) -> F;
    /// v2. cols holds the eight word bits, then the block bits.
    fn glue(&mut self, coef: &[F], rows: &[F], cols: &[F]) -> F;
    /// v3 or v4, on the table of a region.
    fn ring(&mut self, _claim: RingClaim) -> F {
        F::ZERO
    }
}
/// A claim on the table of a region. Its weights are the product of tables on the row lane and on the column lane, eq at a point
/// on the rest of the row index, eq at a point on (word, block), and coefficients of the three bit matrices and the product lane.
#[derive(Clone, Debug, PartialEq)]
pub struct RingClaim {
    pub table: usize,
    pub lanes: [Vec<F>; 2],
    pub rows: Vec<F>,
    pub cols: Vec<F>,
    pub coef: [F; 4],
}
/// The two claims on a region's table, inside a circuit. Both share s', ell and the point on blocks; v3 also z and alpha.
pub struct RingClaims {
    pub rows3: Vec<Fv>,
    pub lane4: Vec<Fv>,
    pub rows4: Vec<Fv>,
    pub blocks: Vec<Fv>,
    pub v: [[Kv; 3]; 2],
}
/// Without a product lane: takes the hint v3, and returns the weighted sum of v1 and v3.
fn plain_hints(c: &mut Cx, g: Ring, f: &Front, rs: &[Fv], ell: &[Fv], s: &[Fv], v1: &Fv, h: &mut dyn Hints) -> (Fv, RingClaims) {
    let (y, zero, one) = (&f.y, Fv::default(), F::ONE);
    let (rows3, blocks) = (y[..8 + g.s].to_vec(), rs[..g.s].to_vec());
    let (lanes, coef) = ([crate::field::lagrange(f.z.v, 6), values(s)], [f.ap[1].v, f.ap[2].v, one, F::ZERO]);
    let v3 = h.ring(RingClaim { table: g.table, lanes, rows: values(&rows3), cols: values(&[ell, &blocks].concat()), coef });
    let v3 = v3.0.map(|w| c.word(w));
    let (mut all, mut below) = (c.cf(one), [zero.clone(), zero.clone()]);
    for b in 0..g.s {
        let (p1, e) = (c.mul(&y[8 + b], &rs[b]), c.not(&y[8 + b].add(&rs[b])));
        let p0 = e.add(&p1);
        for (l, n) in below.iter_mut().zip([g.base, g.end]) {
            *l = if n >> b & 1 == 1 { c.dot([(&p0, &all), (&p1, &*l)], &zero) } else { c.mul(&p0, l) };
        }
        all = c.mul(&all, &e);
    }
    let u = c.mul_add(v1, &all.add(&below[0]).add(&below[1]), &Fv::pack(&v3));
    let e = eq_factors(c, &y[8 + g.s..], &rs[g.s..]);
    let e = prod(c, &e);
    (c.mul(&u, &e), RingClaims { rows3, lane4: vec![], rows4: vec![], blocks, v: [v3, Default::default()] })
}
/// Takes the hints v3 and v4, and returns the weighted sum of v1, v3 and v4 (G.8 (a), with copies).
fn ring_hints(c: &mut Cx, g: Ring, f: &Front, rs: &[Fv], ell: &[Fv], s: &[Fv], v1: &Fv, h: &mut dyn Hints) -> (Fv, RingClaims) {
    let (y, ap, xq, zero, top) = (&f.y, &f.ap, &f.xq, Fv::default(), g.kc + g.s);
    let mut k4: Vec<Fv> = [1, 2, 4, 8].iter().map(|b| c.not(&ap[*b])).collect();
    let p: Vec<Fv> = [1, 2, 4, 8].iter().zip(&k4).map(|(b, n)| c.div(&ap[*b], n)).collect(); // this rejects alpha = 1
    let (rows3, rows4) = ([&y[..8], &y[8 + g.kc..8 + top]].concat(), [&p, &xq[..4], &xq[10 + g.kc..]].concat());
    let (cols, one) = (values(&[ell, &rs[g.kc..top]].concat()), F::ONE);
    let claim = |lane, rows: &[Fv], coef| RingClaim {
        table: g.table,
        lanes: [lane, values(s)],
        rows: values(rows),
        cols: cols.clone(),
        coef,
    };
    let v3 = h.ring(claim(crate::field::lagrange(f.z.v, 6), &rows3, [ap[1].v, ap[2].v, one, F::ZERO]));
    let v4 = h.ring(claim(crate::field::eq_table(&values(&xq[4..10]), one), &rows4, [F::ZERO, F::ZERO, F::ZERO, one]));
    let v = [v3, v4].map(|v| v.0.map(|w| c.word(w)));
    // all: the sum of eq(y, u) eq(rs, u) over all blocks u; below[i]: over those under the region's start and end
    let (mut all, mut below, mut k3) = (c.cf(one), [zero.clone(), zero.clone()], vec![Fv::pack(&v[0])]);
    for b in 0..rs.len() {
        let e = c.not(&y[8 + b].add(&rs[b]));
        if b < g.kc {
            k3.push(e.clone());
            k4.push(c.not(&xq[10 + b].add(&rs[b])));
        } else {
            let p1 = c.mul(&y[8 + b], &rs[b]);
            let p0 = e.add(&p1);
            for (l, n) in below.iter_mut().zip([g.base, g.end]) {
                *l = if n >> (b - g.kc) & 1 == 1 { c.dot([(&p0, &all), (&p1, &*l)], &zero) } else { c.mul(&p0, l) };
            }
            if b >= top {
                k3.push(p0);
                k4.push(c.not(&rs[b]));
            }
        }
        all = c.mul(&all, &e);
    }
    let (k3, k4) = (prod(c, &k3), prod(c, &k4));
    let k4 = c.mul(&k4, &ap[9]);
    let t = c.dot([(v1, &all.add(&below[0]).add(&below[1])), (&k4, &Fv::pack(&v[1]))], &k3);
    (t, RingClaims { rows3, lane4: xq[4..10].to_vec(), rows4, blocks: rs[g.kc..top].to_vec(), v })
}
/// Hints given as values.
pub struct Given(pub F, pub F);
impl Hints for Given {
    fn bits(&mut self, _: bool, _: &[F], _: F, _: F, _: &[F], _: &[F]) -> F {
        self.0
    }
    fn glue(&mut self, _: &[F], _: &[F], _: &[F]) -> F {
        self.1
    }
}

/// The two matrix claims that the verifier leaves, and its last state.
pub struct Claims {
    /// claim 1: row point (with z and sigma_6(z) if narrow), alpha and alpha^2, the sums s', the point ell
    pub rows1: Vec<Fv>,
    pub z: Fv,
    pub s6: Fv,
    pub alpha: [Fv; 2],
    pub s: Vec<Fv>,
    pub ell: Vec<Fv>,
    pub v1: [Kv; 3],
    /// claim 2: row point, coefficients of the matrices, column point (word bits first)
    pub rows2: Vec<Fv>,
    pub coef: Vec<Fv>,
    pub cols: Vec<Fv>,
    pub v2: [Kv; 3],
    /// claims 3 and 4, if the shape has a region
    pub ring: Option<RingClaims>,
    pub state: Dv,
    /// words of the proof that were read, and hash steps made
    pub read: usize,
    pub steps: usize,
    /// by how much the last check fails, for tests of provers that lie in a hint
    pub gap: F,
}

/// Verifies a proof of the statement x = (1, digest, id, rank, 0) under a registry key, up to the two claims.
pub fn verify(c: &mut Cx, sh: &Shape, key: &Dv, x: &[Kv; 8], proof: &[u64], hints: &mut dyn Hints) -> Claims {
    verify_from(c, sh, key, x, &mut Reader::new(proof), hints)
}
pub fn verify_from(c: &mut Cx, sh: &Shape, key: &Dv, x: &[Kv; 8], rd: &mut Reader, hints: &mut dyn Hints) -> Claims {
    let (nb, k0, zk, zero) = (sh.nb, sh.lv[0].k, sh.zk, Fv::default());
    let tr = &mut if sh.plain {
        Transcript::plain(key, sh.digest(), [Use::Step, Use::Challenge])
    } else {
        Transcript::new(c, key, proof_tag(sh), &x[6])
    };
    tr.statement(c, x);
    let mut root = tr.fresh(c, &rd.take(4 + sh.nkey()));
    let salt_key = root.split_off(4);
    let mut pads = vec![];
    let f = if sh.wide() { wide_front(c, sh, tr, rd) } else { narrow_front(c, sh, tr, rd, &mut pads) };
    let (ap, mu, y) = (&f.ap, &f.mu, &f.y);
    // the public words, and the coefficients of the matrices
    let u = fold(c, &lifted(x), &y[..3]);
    let mut t = c.mul_add(&u, &ap[8], &f.t);
    let e = eq_prefix(c, &y[3..6], 8);
    let mut coef = vec![zero.clone(); NS];
    coef[..4].clone_from_slice(&[ap[3].clone(), ap[4].clone(), mu[1].clone(), ap[5].clone()]);
    coef[S_DC] = c.mul(&mu[2], &e[0]).scalek(dot_weight(0));
    for i in 0..8 {
        coef[S_DA + i] = c.mul(&ap[6], &e[i]).scalek(dot_weight(i));
        coef[S_DB + i] = c.mul(&ap[7], &e[i]);
    }
    let padded = |c: &mut Cx, tr: &mut Transcript, rd: &mut Reader, t: &mut Fv, pads: &mut Vec<Pad>, gf| {
        let r = fold_round(c, tr, rd, t, gf);
        if zk {
            pads.extend([Pad::Scale(r.clone()), Pad::Add(c.cf(F::ONE)), Pad::Add(c.mul_add(&r, &r, &r))]);
        }
        r
    };
    // L1, L2; with a region, sum rounds on the block come first
    let rs = sum_rounds(c, tr, rd, &mut t, nb * sh.ring.is_some() as usize);
    let ell: Vec<Fv> = (0..8).map(|_| padded(c, tr, rd, &mut t, &mut pads, 0)).collect();
    let scale = prod(c, &[&ell[..], &rs].concat());
    let mut l2 = zero.clone();
    if zk {
        let m = tr.elems(c, rd, 1);
        l2 = tr.challenge();
        t = c.mul_add(&l2, &m[0], &t);
        pads.push(Pad::Add(l2.clone()));
    }
    // L3
    let s = tr.elems(c, rd, 64);
    let coins = [tr.challenge(), Fv::pack(&tr.more(c))];
    let rows1 = if sh.wide() { f.gates.clone() } else { y[..8].to_vec() };
    let v1 = hints.bits(sh.wide(), &values(&rows1), f.z.v, ap[1].v, &values(&ell), &values(&s)).0.map(|v| c.hint(v));
    let ring = sh.ring.map(|g| (if g.lane() { ring_hints } else { plain_hints })(c, g, &f, &rs, &ell, &s, &Fv::pack(&v1), hints));
    t.acc(&ring.as_ref().map_or(Fv::pack(&v1), |r| r.0.clone()));
    let (mut a, sums) = (zero.clone(), moore_mul(&values(&s)));
    for j in (0..64).rev() {
        let mut y = zero.clone();
        if c.mode == Mode::Setup {
            (0..64).for_each(|i| y.acc(&s[i].scalek(moore()[j][i])));
        } else {
            y.v = sums[j];
        }
        a = c.dot([(&coins[j / 32], &y), (&a, &a)], &zero);
    }
    t.acc(&a);
    // L4
    let theta: Vec<Fv> = (0..k0).map(|_| padded(c, tr, rd, &mut t, &mut pads, sh.gf)).collect();
    let mut comb = eq_prefix(c, &theta, sh.rows);
    let (star, mut l3) = (comb[(J_T >> (8 - k0)) + 1].clone(), zero.clone());
    if zk {
        let m = tr.elems(c, rd, 2);
        l3 = tr.challenge();
        let u = c.mul_add(&l3, &m[1], &t);
        t = c.mul_add(&l3, &u, &m[0]);
        comb.extend([l3.clone(), l3.scale(F::Y), l3.scale(F::Y2)]);
        let salt: Vec<Fv> = (0..sh.ns).map(|k| c.dot(comb.iter().zip(salt_key[k..].iter().map(|x| x.f())), &zero)).collect();
        comb.truncate(sh.rows + 1);
        comb = [salt, comb].concat();
    }
    let (op, factor) = match sh.row {
        Some(_) => {
            let (o, factor) = crate::word::verify(c, sh, tr, rd, &mut t, root, comb);
            (Opened { o, ..Default::default() }, Some(factor))
        }
        None => (openings(c, sh, tr, rd, &mut t, root, comb), None),
    };
    c.stage("P2");
    c.need(rd.i == rd.p.len());
    c.stage("length");
    // the weights W at the end point
    let (o, lo) = (&op.o, 8 - k0);
    let cols: Vec<Fv> = o[..lo].iter().chain(&theta).chain(&o[lo..]).cloned().collect();
    let v2 = hints.glue(&values(&coef), &values(&y[6..]), &values(&cols)).0.map(|v| c.hint(v));
    let u = eq_factors(c, &cols[..3], &y[..3]);
    let u = prod(c, &u);
    let w = eq_at(c, &cols[3..], 32 * sh.zb() + J_M / 8);
    let u = c.mul(&u, &w);
    let u = c.mul_add(&u, &ap[8], &Fv::pack(&v2));
    let mut wt = c.mul(&u, &scale);
    if sh.wide() {
        wt.acc(&wide_ring(c, &f, &ell, &coins, &cols));
    } else {
        // conjugates of the weights t, with the mask zone taken out and the masks of L2 put in
        let (nv, n1, n2) = (8 + nb, 11, 8 + sh.zb().max(1).ilog2() as usize);
        let mut cv: Vec<Fv> = ell.iter().chain(if rs.is_empty() { &y[8..] } else { &rs }).cloned().collect();
        let (mut zone, mut masks) = (zero.clone(), zero.clone());
        if zk {
            let k = eq_at(c, &cv[n2..], 0);
            cv.extend([k, l2.clone()]);
            zone = eq_at(c, &cols[n2..], 0);
            let u = eq_at(c, &cols[n1..n2], mask_block(sh) >> 3);
            masks = c.mul(&u, &zone);
        }
        cv.extend([coins[1].clone(), coins[0].clone()]);
        let rest: Vec<Fv> = cols.iter().map(|x| c.not(x)).collect();
        for j in 0..64 {
            if j == 32 {
                cv.pop();
            }
            if j > 0 {
                cv.iter_mut().for_each(|x| *x = c.mul(x, x));
            }
            let e: Vec<Fv> = (0..nv).map(|b| cv[b].add(&rest[b])).collect();
            let u = if zk {
                let u = prod(c, &e[n2..]);
                let u = c.mul_add(&cv[nv], &zone, &u);
                let u = e[n1..n2].iter().fold(u, |u, x| c.mul(&u, x));
                let u = c.mul_add(&cv[nv + 1], &masks, &u);
                e[..n1].iter().fold(u, |u, x| c.mul(&u, x))
            } else {
                prod(c, &e)
            };
            wt = c.mul_add(&u, cv.last().unwrap(), &wt);
        }
        if zk {
            if pad_shift(sh) > 0 {
                zone = c.mul(&zone, &o[8]);
            }
            let et = eq_prefix(c, &o[..8], 256);
            let u = c.mul(&l2, &star);
            let u = c.mul(&u, &et[PAD_STAR]);
            wt = c.mul_add(&u, &zone, &wt);
            let u = horner(c, &et[PAD_SKIP..PAD_SKIP + 63], &f.z);
            let (mut q, mut i) = (vec![(u, f.s6.clone())], 0);
            for p in pads {
                match p {
                    Pad::Add(w) => {
                        q.push((w, et[pad_place(i)].clone()));
                        i += 1;
                    }
                    Pad::Scale(r) => q = vec![(c.dot(q.iter().map(|x| (&x.0, &x.1)), &zero), r)],
                }
            }
            let u = c.dot(q.iter().map(|x| (&x.0, &x.1)), &zero);
            let u = c.mul(&u, &zone);
            wt = c.mul_add(&wt, &l3, &u);
        }
    }
    let gap = match factor {
        Some(u) => {
            c.enforce(&wt, &u, &t);
            wt.v * u.v + t.v
        }
        None => closing(c, sh, &op, wt, &t),
    };
    c.stage(if sh.pin.is_some() { "P3" } else { "P" });
    let alpha = [ap[1].clone(), ap[2].clone()];
    let rows2 = y[6..].to_vec();
    Claims {
        rows1,
        z: f.z,
        s6: f.s6,
        alpha,
        s,
        ell,
        v1,
        rows2,
        coef,
        cols,
        v2,
        ring: ring.map(|r| r.1),
        state: tr.st.clone(),
        read: rd.i,
        steps: tr.steps,
        gap,
    }
}
