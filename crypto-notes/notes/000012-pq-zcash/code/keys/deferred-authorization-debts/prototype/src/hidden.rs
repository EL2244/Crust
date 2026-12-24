//! The hidden signer: the 17 kB variant of SPHINCS+C, as in Section 2 of the page on the stateless hash-based signer.
//! `circuit_vars` lists the variables of its circuit, in the order of Lean's `ChainSigSet.varsOf`.
use prover::hash::{blake3, bytes_of, compress, lf, plain, Dg, END, IVW, KEYED, ROOT, START};

/// A hash value or a secret: 128 bits.
pub type Val = [u64; 2];
const CHAINS: usize = 64;
const SUM: usize = 71;
const WINDOW: usize = 15;
const TREES: usize = 23;
const TREE_HEIGHT: usize = 8;
/// Heights of the layers, top first.
const HEIGHTS: [usize; 12] = [4, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5];
pub const SIG_BYTES: usize = 16736;

/// The first chain in the window of row j.
fn base(j: usize) -> usize {
    (CHAINS * (2 * j + 1) / (2 * SUM)).saturating_sub(7).min(49)
}
fn ad(s: u64, l: usize, r: usize) -> u64 {
    s + 16 * l as u64 + ((r as u64) << 14)
}
fn shr(x: u64, n: usize) -> u64 {
    if n < 64 {
        x >> n
    } else {
        0
    }
}
fn lo(d: Dg) -> Val {
    [d[0], d[1]]
}

/// The constant that names the parameter set and the ledger.
pub fn set_id(chain: &Dg) -> Dg {
    let mut t = b"pq-sig128".to_vec();
    t.resize(16, 0);
    t.extend_from_slice(bytes_of(chain));
    t.extend([CHAINS, WINDOW, SUM, TREE_HEIGHT, TREES, HEIGHTS.len()].iter().chain(&HEIGHTS).map(|&x| x as u8));
    t.resize(70, 0);
    t.extend((0..SUM).map(|j| base(j) as u8));
    plain(&t)
}

/// H(P, .), with the first block P, id compressed once. It counts its compressions.
struct Hash {
    k: Dg,
    calls: std::cell::Cell<u64>,
}
impl Hash {
    fn new(p: &Dg, id: &Dg) -> Hash {
        let m = [p[0], p[1], p[2], p[3], id[0], id[1], id[2], id[3]];
        Hash { k: compress(&IVW, &m, 0, lf(64, START)), calls: 1.into() }
    }
    fn h(&self, w: &[u64]) -> Dg {
        let n = (w.len() - 1) / 8;
        self.calls.set(self.calls.get() + n as u64 + 1);
        w.chunks(8).enumerate().fold(self.k, |k, (i, c)| {
            let mut m = [0; 8];
            m[..c.len()].copy_from_slice(c);
            compress(&k, &m, 0, lf(8 * c.len() as u64, if i == n { END | ROOT } else { 0 }))
        })
    }
    /// One step along chain i, to position p.
    fn step(&self, l: usize, a: u64, i: usize, p: usize, x: Val) -> Val {
        lo(self.h(&[a, ad(1, l, p), x[0], x[1], 1 << i]))
    }
    /// From position p down to the end.
    fn walk(&self, l: usize, a: u64, i: usize, p: usize, x: Val) -> Val {
        (0..p).rev().fold(x, |x, q| self.step(l, a, i, q, x))
    }
    fn list(&self, a: u64, adr: u64, v: &[Val]) -> Dg {
        let w: Vec<u64> = [a, adr].into_iter().chain(v.iter().flatten().copied()).collect();
        self.h(&w)
    }
    fn leaf(&self, l: usize, a: u64, ends: &[Val]) -> Dg {
        let first = lo(self.list(a, ad(2, l, 0), &ends[..59]));
        self.list(a, ad(2, l, 1), &[&[first], &ends[59..]].concat())
    }
    fn signed(&self, l: usize, a: u64, m: Val, ctr: u64) -> Val {
        lo(self.h(&[a, ad(4, l, 0), m[0], m[1], ctr]))
    }
    fn digest(&self, r: &Dg, vk: &Dg, m: &Dg) -> (u64, [usize; TREES]) {
        let d = self.h(&[&[0, 8], &r[..], &vk[..], &m[..]].concat());
        (d[0], std::array::from_fn(|i| bytes_of(&d)[8 + i] as usize))
    }
    /// Up a path from node `at`; adr(j, index at height j) gives the two address words.
    fn climb(&self, adr: impl Fn(usize, u64) -> Val, mut x: Dg, at: u64, path: &[Val]) -> Dg {
        for (j, s) in path.iter().enumerate() {
            let a = adr(j + 1, shr(at, j + 1));
            x = self.list(a[0], a[1], &if at >> j & 1 == 1 { [*s, lo(x)] } else { [lo(x), *s] });
        }
        x
    }
    /// The root over the leaves first.., and the path of leaf `at`.
    fn tree(&self, adr: impl Fn(usize, u64) -> Val, mut v: Vec<Dg>, first: u64, at: u64) -> (Dg, Vec<Val>) {
        let (mut path, mut j) = (vec![], 0);
        while v.len() > 1 {
            path.push(lo(v[((at - first) >> j ^ 1) as usize]));
            j += 1;
            let up = |(i, c): (usize, &[Dg])| {
                let a = adr(j, shr(first, j) + i as u64);
                self.list(a[0], a[1], &[lo(c[0]), lo(c[1])])
            };
            v = v.chunks(2).enumerate().map(up).collect();
        }
        (v[0], path)
    }
}
fn layer_adr(l: usize) -> impl Fn(usize, u64) -> Val {
    move |j, a| [a, ad(3, l, j)]
}
fn fors_adr(ix: u64, i: usize) -> impl Fn(usize, u64) -> Val {
    move |j, a| [ix, ad(6, j, 512 * i + a as usize)]
}
fn digit(y: &Val, i: usize) -> usize {
    ((y[0] >> i & 1) + 2 * (y[1] >> i & 1)) as usize
}
fn sum_ok(y: &Val) -> bool {
    (y[0].count_ones() + 2 * y[1].count_ones()) as usize == SUM
}
/// Every chain with a step ends within the window of its last row.
fn windowed(y: &Val) -> bool {
    let mut j = 0;
    sum_ok(y)
        && (0..CHAINS).all(|i| {
            j += digit(y, i);
            digit(y, i) == 0 || (base(j - 1)..base(j - 1) + WINDOW).contains(&i)
        })
}
/// The keyed stream of n words: the input is padded to eight words, and then comes the word 1.
fn prf(k: &Dg, w: &[u64], n: usize) -> Vec<u64> {
    let mut m = [0; 9];
    m[..w.len()].copy_from_slice(w);
    m[8] = 1;
    blake3(k, KEYED, bytes_of(&m)).xof(n)
}
fn vals(w: &[u64]) -> Vec<Val> {
    w.chunks(2).map(|c| [c[0], c[1]]).collect()
}
fn word(w: &[u64]) -> Dg {
    [w[0], w[1], w[2], w[3]]
}

#[derive(Clone, PartialEq, Debug)]
pub struct Layer {
    pub ctr: u64,
    pub vals: Vec<Val>,
    pub path: Vec<Val>,
}
#[derive(Clone, PartialEq, Debug)]
pub struct Signature {
    pub p: Dg,
    pub r: Dg,
    pub fors: Vec<(Val, Vec<Val>)>,
    /// Bottom layer first.
    pub layers: Vec<Layer>,
}

pub struct Key {
    k1: Dg,
    k2: Dg,
    p: Dg,
    id: Dg,
    pub vk: Dg,
}
impl Key {
    pub fn new(seed: &Dg, chain: &Dg) -> Key {
        let id = set_id(chain);
        let sub = |r, n| prf(seed, &[0, ad(11, 0, r), 0, 0, id[0], id[1], id[2], id[3]], n);
        let k = sub(0, 8);
        let mut key = Key { k1: word(&k), k2: word(&k[4..]), p: word(&sub(1, 4)), id, vk: [0; 4] };
        key.vk = key.layer_tree(&Hash::new(&key.p, &id), 0, 0).0;
        key
    }
    fn starts(&self, l: usize, a: u64) -> Vec<Val> {
        vals(&prf(&self.k1, &[a, ad(9, l, 0)], 2 * CHAINS))
    }
    /// The tree of layer l that holds one-time key a, and the path of that key.
    fn layer_tree(&self, h: &Hash, l: usize, a: u64) -> (Dg, Vec<Val>) {
        let first = a >> HEIGHTS[l] << HEIGHTS[l];
        let leaf = |b| {
            let ends: Vec<Val> = self.starts(l, b).iter().enumerate().map(|(i, &x)| h.walk(l, b, i, 3, x)).collect();
            h.leaf(l, b, &ends)
        };
        h.tree(layer_adr(l), (0..1 << HEIGHTS[l]).map(|i| leaf(first + i)).collect(), first, a)
    }
    /// Signs a word, with the optional randomness 0. It fails only if a search runs out of counters.
    pub fn sign(&self, m: &Dg) -> Option<Signature> {
        let h = Hash::new(&self.p, &self.id);
        let r = word(&prf(&self.k2, &[0, 12, 0, 0, m[0], m[1], m[2], m[3]], 4));
        let (ix, js) = h.digest(&r, &self.vk, m);
        let (mut fors, mut roots) = (vec![], vec![]);
        for (i, &j) in js.iter().enumerate() {
            let s = vals(&prf(&self.k1, &[ix, ad(10, 0, 512 * i)], 2 << TREE_HEIGHT));
            let leaves = s.iter().enumerate().map(|(n, x)| h.list(ix, ad(5, 0, 512 * i + n), &[*x])).collect();
            let (root, path) = h.tree(fors_adr(ix, i), leaves, 0, j as u64);
            fors.push((s[j], path));
            roots.push(lo(root));
        }
        let (mut x, mut a, mut layers) = (h.list(ix, 7, &roots), ix, vec![]);
        for l in (0..HEIGHTS.len()).rev() {
            let ctr = (0..1 << 24).find(|&c| windowed(&h.signed(l, a, lo(x), c)))?;
            let y = h.signed(l, a, lo(x), ctr);
            let open = |(i, &s): (usize, &Val)| (digit(&y, i)..3).rev().fold(s, |v, p| h.step(l, a, i, p, v));
            let vals = self.starts(l, a).iter().enumerate().map(open).collect();
            let (root, path) = self.layer_tree(&h, l, a);
            layers.push(Layer { ctr, vals, path });
            (x, a) = (root, a >> HEIGHTS[l]);
        }
        Some(Signature { p: self.p, r, fors, layers })
    }
}

/// A chain step as the circuit routes it: input, tag and selector.
type Row = (Val, u64, usize);
/// The verifier's run: its last output, the ends and rows of each layer, whether all sums hold, and its calls.
fn run(chain: &Dg, vk: &Dg, m: &Dg, s: &Signature) -> (Dg, Vec<(Vec<Val>, Vec<Row>)>, bool, u64) {
    let h = Hash::new(&s.p, &set_id(chain));
    let (ix, js) = h.digest(&s.r, vk, m);
    let root = |(i, (x, path)): (usize, &(Val, Vec<Val>))| {
        lo(h.climb(fors_adr(ix, i), h.list(ix, ad(5, 0, 512 * i + js[i]), &[*x]), js[i] as u64, path))
    };
    let roots: Vec<Val> = s.fors.iter().enumerate().map(root).collect();
    let (mut x, mut a, mut trace, mut ok) = (h.list(ix, 7, &roots), ix, vec![], true);
    for (z, l) in s.layers.iter().zip((0..HEIGHTS.len()).rev()) {
        let y = h.signed(l, a, lo(x), z.ctr);
        ok &= sum_ok(&y);
        let (mut ends, mut rows) = (vec![], vec![]);
        for (i, &v) in z.vals.iter().enumerate() {
            let (mut v, d) = (v, digit(&y, i));
            let sel = i.saturating_sub(base((rows.len() + d).saturating_sub(1))) % 16;
            for p in (0..d).rev() {
                rows.push((v, 1 << i, if p == 0 { sel } else { 15 }));
                v = h.step(l, a, i, p, v);
            }
            ends.push(v);
        }
        x = h.climb(layer_adr(l), h.leaf(l, a, &ends), a, &z.path);
        a >>= HEIGHTS[l];
        trace.push((ends, rows));
    }
    (x, trace, ok, h.calls.get())
}
pub fn verify(chain: &Dg, vk: &Dg, m: &Dg, s: &Signature) -> bool {
    let (x, _, ok, _) = run(chain, vk, m, s);
    ok && x == *vk
}
/// The compressions that the verifier makes.
pub fn verify_calls(chain: &Dg, vk: &Dg, m: &Dg, s: &Signature) -> u64 {
    run(chain, vk, m, s).3
}
/// Key, message, the signature with chain ends in place of chain values, and seven words for each row.
pub fn circuit_vars(chain: &Dg, vk: &Dg, m: &Dg, s: &Signature) -> Vec<u64> {
    let trace = run(chain, vk, m, s).1;
    let mut v = [*vk, *m, s.p, s.r].concat();
    for (x, path) in &s.fors {
        v.extend(x.iter().chain(path.iter().flatten()));
    }
    for (z, t) in s.layers.iter().zip(&trace) {
        v.push(z.ctr);
        v.extend(t.0.iter().chain(&z.path).flatten());
    }
    for (x, tag, sel) in trace.iter().flat_map(|t| &t.1) {
        v.extend([x[0], x[1], *tag]);
        v.extend((0..4).map(|i| (sel >> i & 1) as u64));
    }
    v
}

impl Signature {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = bytes_of(&[self.p, self.r].concat()).to_vec();
        for (x, path) in &self.fors {
            b.extend(bytes_of(x));
            b.extend(bytes_of(&path.concat()));
        }
        for z in &self.layers {
            b.extend((z.ctr as u32).to_le_bytes());
            b.extend(bytes_of(&z.vals.concat()));
            b.extend(bytes_of(&z.path.concat()));
        }
        b
    }
    pub fn from_bytes(b: &[u8]) -> Option<Signature> {
        if b.len() != SIG_BYTES {
            return None;
        }
        let mut at = 0;
        let mut num = |n: usize| {
            at += n;
            b[at - n..at].iter().rev().fold(0, |x, &c| x << 8 | c as u64)
        };
        let (p, r) = ([(); 4].map(|_| num(8)), [(); 4].map(|_| num(8)));
        let fors = (0..TREES).map(|_| ([num(8), num(8)], (0..TREE_HEIGHT).map(|_| [num(8), num(8)]).collect())).collect();
        let layer = |&h: &usize| Layer {
            ctr: num(4),
            vals: (0..CHAINS).map(|_| [num(8), num(8)]).collect(),
            path: (0..h).map(|_| [num(8), num(8)]).collect(),
        };
        Some(Signature { p, r, fors, layers: HEIGHTS.iter().rev().map(layer).collect() })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn signs_and_verifies() {
        let (chain, m) = ([1, 2, 3, 4], [9, 8, 7, 6]);
        let k = Key::new(&[5; 4], &chain);
        let s = k.sign(&m).unwrap();
        let b = s.to_bytes();
        assert_eq!((b.len(), Signature::from_bytes(&b).as_ref()), (SIG_BYTES, Some(&s)));
        assert!(verify(&chain, &k.vk, &m, &s));
        assert_eq!(verify_calls(&chain, &k.vk, &m, &s), 1348);
        assert!(!verify(&chain, &k.vk, &[9, 8, 7, 7], &s) && !verify(&[1, 2, 3, 5], &k.vk, &m, &s));
        for at in (0..SIG_BYTES).step_by(97) {
            let mut c = b.clone();
            c[at] ^= 1;
            assert!(!verify(&chain, &k.vk, &m, &Signature::from_bytes(&c).unwrap()));
        }
    }
}
