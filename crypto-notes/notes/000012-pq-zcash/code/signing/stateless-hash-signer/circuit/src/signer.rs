//! The signer and verifier of Section 2. Test keys only: not constant-time.
use prover::hash::{compress, Dg};
use std::cell::Cell;

pub type Half = [u64; 2];
pub const V: usize = 64; // chains in a one-time key
pub const D: usize = 71; // digit sum, and rows in a layer
pub const WINDOW: usize = 15;
pub const K: usize = 23; // FORS trees
pub const A: usize = 8; // their height
pub const HEIGHTS: [usize; 12] = [4, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5];
pub const FIRST: usize = 59; // ends in the first hash of a leaf
pub const IV: Dg = [0xBB67AE856A09E667, 0xA54FF53A3C6EF372, 0x9B05688C510E527F, 0x5BE0CD191F83D9AB];
const START: u64 = 1;
const END_ROOT: u64 = 10;

thread_local!(static CALLS: Cell<u64> = const { Cell::new(0) }; static EVALS: Cell<u64> = const { Cell::new(0) });
/// Runs f and returns its result, its compressions and its evaluations of H.
pub fn counted<T>(f: impl FnOnce() -> T) -> (T, u64, u64) {
    let (c, e) = (CALLS.get(), EVALS.get());
    let r = f();
    (r, CALLS.get() - c, EVALS.get() - e)
}
fn call(cv: &Dg, block: &[u64], counter: u64, len: usize, flags: u64) -> Dg {
    CALLS.set(CALLS.get() + 1);
    compress(cv, &std::array::from_fn(|i| *block.get(i).unwrap_or(&0)), counter, control(len, flags))
}
pub fn control(len: usize, flags: u64) -> u64 { len as u64 | flags << 32 }
/// Length and flags of block i of n words that follow a first block.
pub fn tail_control(i: usize, n: usize) -> u64 {
    if 8 * (i + 1) >= n { control(8 * (n - 8 * i), END_ROOT) } else { control(64, 0) }
}
pub const FIRST_CONTROL: u64 = 64 | START << 32;
/// Chaining value after the 64-byte block a || b.
pub fn first_block(a: &Dg, b: &Dg) -> Dg { call(&IV, &[&a[..], b].concat(), 0, 64, START) }
/// BLAKE3 of a first block, given by its chaining value, and at most 120 words.
pub fn tail(cv: &Dg, w: &[u64]) -> Dg {
    assert!((1..=120).contains(&w.len()));
    EVALS.set(EVALS.get() + 1);
    w.chunks(8).enumerate().fold(*cv, |s, (i, b)| {
        let c = tail_control(i, w.len());
        call(&s, b, 0, (c & 255) as usize, c >> 32)
    })
}
/// n words of keyed BLAKE3 on w, padded to 8 words, and the word 1.
pub fn lambda(key: &Dg, w: &[u64], n: usize) -> Vec<u64> {
    let mut input = [0u64; 9];
    input[..w.len()].copy_from_slice(w);
    input[8] = 1;
    CALLS.set(CALLS.get() + 1 + n.div_ceil(8) as u64);
    let mut out = vec![0u8; 8 * n];
    let key: [u8; 32] = base::bytes(key).try_into().unwrap();
    blake3::Hasher::new_keyed(&key).update(&base::bytes(&input)).finalize_xof().fill(&mut out);
    base::words(&out)
}

pub const fn ad(s: u64, l: usize, r: u64) -> u64 { s + 16 * l as u64 + (r << 14) }
/// First chain in the window of row j.
pub fn window_base(j: usize) -> usize { (V * (2 * j + 1) / (2 * D)).saturating_sub(7).min(V - WINDOW) }
pub fn make_id(chain: &Dg) -> Dg {
    let mut t = vec![0u8; 70];
    t[..9].copy_from_slice(b"pq-sig128");
    t[16..48].copy_from_slice(&base::bytes(chain));
    t[48..54].copy_from_slice(&[V, WINDOW, D, A, K, HEIGHTS.len()].map(|x| x as u8));
    t[54..66].copy_from_slice(&HEIGHTS.map(|x| x as u8));
    t.extend((0..D).map(|j| window_base(j) as u8));
    base::words(blake3::hash(&t).as_bytes()).try_into().unwrap()
}
pub fn digit(y: &Half, i: usize) -> usize { (y[0] >> i & 1) as usize + 2 * (y[1] >> i & 1) as usize }
pub fn in_d(y: &Half) -> bool { y[0].count_ones() + 2 * y[1].count_ones() == D as u32 }
pub fn windowed(y: &Half) -> bool {
    let mut sum = 0;
    in_d(y) && (0..V).all(|i| {
        sum += digit(y, i);
        digit(y, i) == 0 || (window_base(sum - 1)..window_base(sum - 1) + WINDOW).contains(&i)
    })
}
/// Number of the one-time key above index I in layer l.
pub fn alpha(index: u64, l: usize) -> u64 { index >> HEIGHTS[l + 1..].iter().sum::<usize>() }
pub fn leaf_of(delta: &Dg, i: usize) -> u64 { delta[1 + i / 8] >> (8 * (i % 8)) & 255 }
fn lo(d: Dg) -> Half { [d[0], d[1]] }

/// H under one parameter P.
#[derive(Clone)]
pub struct Hash(pub Dg);
impl Hash {
    pub fn new(p: &Dg, id: &Dg) -> Hash { Hash(first_block(p, id)) }
    fn th(&self, a: u64, b: u64, m: &[u64]) -> Dg { tail(&self.0, &[&[a, b], m].concat()) }
    pub fn step(&self, l: usize, al: u64, i: usize, p: usize, x: &Half) -> Half { lo(self.th(al, ad(1, l, p as u64), &[x[0], x[1], 1 << i])) }
    /// Walks chain i from position from down to position to.
    pub fn walk(&self, l: usize, al: u64, i: usize, from: usize, to: usize, x: Half) -> Half { (to..from).rev().fold(x, |x, p| self.step(l, al, i, p, &x)) }
    pub fn leaf(&self, l: usize, al: u64, ends: &[Half]) -> Half {
        let first = lo(self.th(al, ad(2, l, 0), &ends[..FIRST].concat()));
        lo(self.th(al, ad(2, l, 1), &[&first[..], &ends[FIRST..].concat()].concat()))
    }
    pub fn digest(&self, l: usize, al: u64, root: &Half, counter: u64) -> Half { lo(self.th(al, ad(4, l, 0), &[root[0], root[1], counter])) }
    pub fn message(&self, r: &Dg, vk: &Dg, m: &Dg) -> Dg { self.th(0, 8, &[&r[..], vk, m].concat()) }
    fn fors_leaf(&self, index: u64, i: usize, j: u64, x: &Half) -> Half { lo(self.th(index, ad(5, 0, 512 * i as u64 + j), x)) }
    fn fors_key(&self, index: u64, roots: &[Half]) -> Half { lo(self.th(index, ad(7, 0, 0), &roots.concat())) }
    /// Climbs from position pos; adr gives the address of the node of height j at position pos >> j.
    fn climb(&self, x: Half, pos: u64, path: &[Half], adr: impl Fn(usize, u64) -> Half) -> Dg {
        path.iter().enumerate().fold([x[0], x[1], 0, 0], |x, (j, s)| {
            let (a, x) = (adr(j + 1, pos >> (j + 1)), lo(x));
            self.th(a[0], a[1], &if pos >> j & 1 == 0 { [x, *s] } else { [*s, x] }.concat())
        })
    }
    /// Root of the tree over the leaves first, first + 1, ..., and the path of leaf pos.
    fn tree(&self, mut level: Vec<Half>, first: u64, pos: u64, adr: impl Fn(usize, u64) -> Half) -> (Dg, Vec<Half>) {
        let (mut path, mut top) = (vec![], [0; 4]);
        for j in 0..level.len().trailing_zeros() as usize {
            path.push(level[((pos - first) >> j ^ 1) as usize]);
            level = level.chunks(2).enumerate().map(|(c, p)| {
                let a = adr(j + 1, (first >> (j + 1)) + c as u64);
                top = self.th(a[0], a[1], &p.concat());
                lo(top)
            }).collect();
        }
        (top, path)
    }
}
fn node_address(l: usize) -> impl Fn(usize, u64) -> Half { move |j, b| [b, ad(3, l, j as u64)] }
fn fors_address(index: u64, i: usize) -> impl Fn(usize, u64) -> Half { move |j, b| [index, ad(6, j, 512 * i as u64 + b)] }

#[derive(Clone, PartialEq)]
pub struct Layer { pub counter: u64, pub values: Vec<Half>, pub path: Vec<Half> }
/// layers[l] is layer l, top first; the wire form has them from the bottom up.
#[derive(Clone, PartialEq)]
pub struct Signature { pub p: Dg, pub r: Dg, pub fors: Vec<(Half, Vec<Half>)>, pub layers: Vec<Layer> }
impl Signature {
    pub fn encode(&self) -> Vec<u8> {
        let mut o = base::bytes(&[self.p, self.r].concat());
        for (x, path) in &self.fors { o.extend(base::bytes(&[&x[..], &path.concat()].concat())); }
        for y in self.layers.iter().rev() {
            o.extend((y.counter as u32).to_le_bytes());
            o.extend(base::bytes(&[y.values.concat(), y.path.concat()].concat()));
        }
        o
    }
    pub fn decode(b: &[u8]) -> Option<Signature> {
        if b.len() != 64 + K * 16 * (A + 1) + HEIGHTS.iter().map(|h| 4 + 16 * (V + h)).sum::<usize>() { return None; }
        let mut at = 0;
        let mut take = |n: usize| { at += n; base::words(&b[at - n..at]) };
        let halves = |w: Vec<u64>| -> Vec<Half> { w.chunks(2).map(|c| [c[0], c[1]]).collect() };
        let (p, r) = (take(32).try_into().unwrap(), take(32).try_into().unwrap());
        let fors = (0..K).map(|_| (halves(take(16))[0], halves(take(16 * A)))).collect();
        let mut layers: Vec<Layer> = HEIGHTS.iter().rev().map(|h| Layer { counter: take(4)[0], values: halves(take(16 * V)), path: halves(take(16 * h)) }).collect();
        layers.reverse();
        Some(Signature { p, r, fors, layers })
    }
}

pub struct Key { k1: Dg, k2: Dg, pub p: Dg, pub vk: Dg, h: Hash }
impl Key {
    pub fn new(seed: &Dg, acct: u64, id: &Dg) -> Key {
        let sub = |r, n| lambda(seed, &[&[acct, ad(11, 0, r), 0, 0], &id[..]].concat(), n);
        let (k, p): (_, Dg) = (sub(0, 8), sub(1, 4).try_into().unwrap());
        let mut key = Key { k1: k[..4].try_into().unwrap(), k2: k[4..].try_into().unwrap(), p, vk: [0; 4], h: Hash::new(&p, id) };
        key.vk = key.layer_tree(0, 0).0;
        key
    }
    fn stream(&self, a: u64, b: u64, n: usize) -> Vec<Half> { lambda(&self.k1, &[a, b], 2 * n).chunks(2).map(|c| [c[0], c[1]]).collect() }
    fn chain_values(&self, l: usize, al: u64, to: impl Fn(usize) -> usize) -> Vec<Half> {
        self.stream(al, ad(9, l, 0), V).iter().enumerate().map(|(i, x)| self.h.walk(l, al, i, 3, to(i), *x)).collect()
    }
    fn layer_tree(&self, l: usize, al: u64) -> (Dg, Vec<Half>) {
        let first = al >> HEIGHTS[l] << HEIGHTS[l];
        let leaves = (first..=first + ((1 << HEIGHTS[l]) - 1)).map(|a| self.h.leaf(l, a, &self.chain_values(l, a, |_| 0))).collect();
        self.h.tree(leaves, first, al, node_address(l))
    }
    pub fn sign(&self, o: u64, m: &Dg) -> Option<Signature> { self.sign_where(o, m, windowed) }
    /// Signs with the least counter whose digest satisfies wanted. Only tests pass another rule.
    pub fn sign_where(&self, o: u64, m: &Dg, wanted: fn(&Half) -> bool) -> Option<Signature> {
        let r: Dg = lambda(&self.k2, &[&[o, 12, 0, 0], &m[..]].concat(), 4).try_into().unwrap();
        let delta = self.h.message(&r, &self.vk, m);
        let (index, mut roots, mut fors) = (delta[0], vec![], vec![]);
        for i in 0..K {
            let (secrets, j) = (self.stream(index, ad(10, 0, 512 * i as u64), 1 << A), leaf_of(&delta, i));
            let leaves = secrets.iter().enumerate().map(|(t, x)| self.h.fors_leaf(index, i, t as u64, x)).collect();
            let (root, path) = self.h.tree(leaves, 0, j, fors_address(index, i));
            roots.push(lo(root));
            fors.push((secrets[j as usize], path));
        }
        let (mut root, mut layers) = (self.h.fors_key(index, &roots), vec![]);
        for l in (0..HEIGHTS.len()).rev() {
            let al = alpha(index, l);
            let (counter, y) = (0..1 << 24).map(|g| (g, self.h.digest(l, al, &root, g))).find(|x| wanted(&x.1))?;
            let (top, path) = self.layer_tree(l, al);
            layers.push(Layer { counter, values: self.chain_values(l, al, |i| digit(&y, i)), path });
            root = lo(top);
        }
        layers.reverse();
        Some(Signature { p: self.p, r, fors, layers })
    }
}

/// What the verifier computes in one layer: the digest and the ends.
pub struct Trace { pub y: Half, pub ends: Vec<Half> }
/// Runs the verifier to the end; returns its decision and the trace of each layer.
pub fn verify_traced(id: &Dg, vk: &Dg, m: &Dg, s: &Signature) -> (bool, Vec<Trace>) {
    let h = Hash::new(&s.p, id);
    let delta = h.message(&s.r, vk, m);
    let index = delta[0];
    let roots: Vec<Half> = s.fors.iter().enumerate().map(|(i, (x, path))| {
        let j = leaf_of(&delta, i);
        lo(h.climb(h.fors_leaf(index, i, j, x), j, path, fors_address(index, i)))
    }).collect();
    let root = h.fors_key(index, &roots);
    let (mut top, mut ok, mut trace) = ([root[0], root[1], 0, 0], true, vec![]);
    for (l, layer) in s.layers.iter().enumerate().rev() {
        let al = alpha(index, l);
        let y = h.digest(l, al, &lo(top), layer.counter);
        ok &= in_d(&y);
        let ends: Vec<Half> = layer.values.iter().enumerate().map(|(i, x)| h.walk(l, al, i, digit(&y, i), 0, *x)).collect();
        top = h.climb(h.leaf(l, al, &ends), al, &layer.path, node_address(l));
        trace.push(Trace { y, ends });
    }
    trace.reverse();
    (ok && top == *vk, trace)
}
pub fn verify(id: &Dg, vk: &Dg, m: &Dg, s: &Signature) -> bool {
    let shaped = s.fors.len() == K && s.fors.iter().all(|f| f.1.len() == A) && s.layers.len() == HEIGHTS.len()
        && s.layers.iter().zip(HEIGHTS).all(|(y, h)| y.values.len() == V && y.path.len() == h);
    shaped && verify_traced(id, vk, m, s).0
}
