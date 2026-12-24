//! The hash-based signer of the prime design, with its sizes as parameters.
//!
//! [`Params::full`] is the 29 kB scheme of Section 2 of the signer's page, and agrees bit for bit with
//! `code/signing/recursive-hash-signer/signer.c`. Smaller parameters keep the structure and serve experiments.
pub mod graft;

use prime_rows::hash::{compress, compress64, IVW};
use std::cell::Cell;

/// A 32-byte word.
pub type Word = [u64; 4];
/// A 192-bit hash value.
pub type Value = [u64; 3];
/// The two nodes below the root of a tree, left first.
pub type Pair = [Value; 2];

const WINDOW: usize = 15;
const GIVE_UP: u64 = 1 << 24;
const START: u64 = 1;
const END_ROOT: u64 = 2 | 8;
const KEYED: u64 = 16;

thread_local!(static CALLS: Cell<u64> = const { Cell::new(0) });

/// Runs `f` and counts the BLAKE3 compressions that this crate made on this thread.
pub fn count_calls<T>(f: impl FnOnce() -> T) -> (T, u64) {
    let before = CALLS.get();
    let r = f();
    (r, CALLS.get() - before)
}

/// BLAKE3 on one chunk from a given state; fills `out` from output block `first_block` on.
fn chunk(state: &Word, mut start: u64, mode: u64, mut input: &[u64], first_block: u64, out: &mut [u64]) {
    let mut cv = *state;
    while input.len() > 8 {
        cv = compress(&cv, input[..8].try_into().unwrap(), 0, 64 | (mode | start) << 32);
        CALLS.set(CALLS.get() + 1);
        input = &input[8..];
        start = 0;
    }
    let mut block = [0; 8];
    block[..input.len()].copy_from_slice(input);
    let tail = (8 * input.len() as u64) | (mode | start | END_ROOT) << 32;
    for (t, piece) in out.chunks_mut(8).enumerate() {
        let o = compress64(&cv, &block, first_block + t as u64, tail);
        CALLS.set(CALLS.get() + 1);
        piece.copy_from_slice(&o.as_flattened()[..piece.len()]);
    }
}

/// The pseudorandom function: keyed BLAKE3 on eight words and a final 1.
fn prf(key: &Word, input: &[u64], first_block: u64, out: &mut [u64]) {
    let mut x = [0; 9];
    x[..input.len()].copy_from_slice(input);
    x[8] = 1;
    chunk(key, START, KEYED, &x, first_block, out)
}

/// The second word of an address: type, layer and position.
const fn ad(kind: u64, layer: usize, r: u64) -> u64 {
    kind + 16 * layer as u64 + (r << 14)
}

/// Sizes of the scheme and the constant `id` that binds them.
#[derive(Clone, Debug, PartialEq)]
pub struct Params {
    /// Chains of a one-time key, the last of which carries the slack digit.
    pub chains: usize,
    /// The sum of the digits.
    pub sum: usize,
    /// Height of a FORS tree.
    pub fors_height: usize,
    /// Trees of a FORS key.
    pub fors_trees: usize,
    /// Bits of the message digest that must be zero.
    pub test_bits: usize,
    /// Heights of the layers, top first.
    pub heights: Vec<usize>,
    id: Word,
    base: Vec<usize>,
}

impl Params {
    pub fn new(
        ledger: &[u8; 32],
        chains: usize,
        sum: usize,
        (fors_height, fors_trees): (usize, usize),
        test_bits: usize,
        heights: &[usize],
    ) -> Params {
        assert!((WINDOW..=77).contains(&chains) && fors_trees % 2 == 0 && fors_trees <= 26 && fors_height <= 8);
        assert!(heights.len() <= 16 && heights.iter().sum::<usize>() <= 64);
        let base: Vec<usize> =
            (0..sum).map(|j| (chains * (2 * j + 1) / (2 * sum)).saturating_sub(7).min(chains - WINDOW)).collect();
        let mut text = vec![0u8; 80];
        text[..9].copy_from_slice(b"pq-sig192");
        text[16..48].copy_from_slice(ledger);
        let head = [chains, WINDOW, sum, fors_height, fors_trees, heights.len()];
        let tail = [test_bits, 24, chains.div_ceil(2), fors_trees / 2, 4, 1];
        for (i, x) in head.iter().chain(heights).enumerate() {
            text[48 + i] = *x as u8;
        }
        for (i, x) in tail.iter().enumerate() {
            text[70 + i] = *x as u8;
        }
        text.extend(base.iter().map(|b| *b as u8));
        let id = prime_rows::base::words(blake3::hash(&text).as_bytes()).try_into().unwrap();
        Params { chains, sum, fors_height, fors_trees, test_bits, heights: heights.to_vec(), id, base }
    }

    /// The design's set: 77 chains, digit sum 84, 26 FORS trees of height 8, 11 test bits, twelve layers.
    pub fn full(ledger: &[u8; 32]) -> Params {
        Params::new(ledger, 77, 84, (8, 26), 11, &[5, 5, 6, 5, 5, 6, 5, 5, 6, 5, 5, 6])
    }

    pub fn layers(&self) -> usize {
        self.heights.len()
    }

    /// Bits of the digest that a one-time key signs.
    pub fn digest_bits(&self) -> usize {
        2 * (self.chains - 1)
    }

    /// Total height of the layers 0 to `layer`.
    pub fn height_to(&self, layer: usize) -> usize {
        self.heights[..=layer].iter().sum()
    }

    /// Bytes of a signature.
    pub fn signature_bytes(&self) -> usize {
        let layers: usize = self.heights.iter().map(|h| 4 + 24 * (self.chains + h)).sum();
        32 + 24 + 4 + 24 * self.fors_trees * (self.fors_height + 1) + layers
    }

    /// The number of the one-time key of `layer` above the FORS key `index`.
    pub fn key_at(&self, index: u64, layer: usize) -> u64 {
        index >> self.heights[layer + 1..].iter().sum::<usize>()
    }

    /// The digits of a digest, if the slack digit lies in 0 to 3.
    pub fn digits(&self, y: &Value) -> Option<Vec<u8>> {
        let n = self.chains - 1;
        let extra = n.saturating_sub(64);
        let low = |w: u64, k: usize| if k < 64 { w & ((1 << k) - 1) } else { w };
        let (a, b) = (low(y[0], n), low(y[1], n));
        let (c, d) = (low(y[2], extra), low(y[2] >> extra, extra));
        let total = (a.count_ones() + c.count_ones() + 2 * (b.count_ones() + d.count_ones())) as usize;
        if total > self.sum || total + 3 < self.sum {
            return None;
        }
        let digit = |p: u64, q: u64, i: usize| ((p >> i & 1) + 2 * (q >> i & 1)) as u8;
        let mut out: Vec<u8> = (0..n.min(64)).map(|i| digit(a, b, i)).collect();
        out.extend((0..extra).map(|i| digit(c, d, i)));
        out.push((self.sum - total) as u8);
        Some(out)
    }

    /// Whether the last step of every chain falls in the window of its row of the circuit.
    pub fn in_windows(&self, digits: &[u8]) -> bool {
        let mut s = 0;
        digits.iter().enumerate().all(|(i, a)| {
            s += *a as usize;
            *a == 0 || (self.base[s - 1]..self.base[s - 1] + WINDOW).contains(&i)
        })
    }

    /// First chain of the window of row `j`.
    pub fn window_base(&self, j: usize) -> usize {
        self.base[j]
    }
}

/// The digest of a message: the FORS key, its leaves and the test.
pub struct Digest {
    pub index: u64,
    pub leaves: Vec<usize>,
    pub passes: bool,
}

/// The public hash of one key: the state after the block that holds the parameter and `id`.
#[derive(Clone)]
pub struct Hash<'a> {
    pub params: &'a Params,
    state: Word,
}

impl<'a> Hash<'a> {
    pub fn new(params: &'a Params, p: &Word) -> Hash<'a> {
        let block: [u64; 8] = [*p, params.id].concat().try_into().unwrap();
        CALLS.set(CALLS.get() + 1);
        Hash { params, state: compress(&IVW, &block, 0, 64 | START << 32) }
    }

    fn value(&self, input: &[u64]) -> Value {
        let mut o = [0; 3];
        chunk(&self.state, 0, 0, input, 0, &mut o);
        o
    }

    fn node(&self, at: u64, address: u64, pair: &Pair) -> Value {
        let [l, r] = pair;
        self.value(&[at, address, l[0], l[1], l[2], r[0], r[1], r[2]])
    }

    /// One step down chain `i`, from position `p + 1` to `p`.
    pub fn step(&self, key: u64, layer: usize, p: u8, i: usize, x: &Value) -> Value {
        let tag = 1u128 << i;
        self.value(&[key, ad(1, layer, p as u64), x[0], x[1], x[2], tag as u64, (tag >> 64) as u64])
    }

    fn leaf(&self, key: u64, layer: usize, ends: &[Value]) -> Value {
        let (first, rest) = ends.split_at(self.params.chains.div_ceil(2));
        let half = self.value(&[&[key, ad(2, layer, 0)], first.as_flattened()].concat());
        self.value(&[&[key, ad(2, layer, 1)], &half[..], rest.as_flattened()].concat())
    }

    /// The digest that one-time key `key` of `layer` signs for the pair below it.
    pub fn signed_digest(&self, key: u64, layer: usize, counter: u32, below: &Pair) -> Value {
        self.node(key, ad(4, layer, 0) + ((counter as u64) << 32), below)
    }

    fn fors_key(&self, index: u64, pairs: &[Pair]) -> Pair {
        let half = self.params.fors_trees / 2;
        [0, 1].map(|r| {
            let part = &pairs[r * half..(r + 1) * half];
            self.value(&[&[index, ad(7, 0, r as u64)], part.as_flattened().as_flattened()].concat())
        })
    }

    fn root(&self, top: &Pair) -> Word {
        let mut o = [0; 4];
        chunk(
            &self.state,
            0,
            0,
            &[&[0, ad(3, 0, self.params.heights[0] as u64)], top.as_flattened()].concat(),
            0,
            &mut o,
        );
        o
    }

    fn raw_digest(&self, r: &Value, counter: u32, m: &Word) -> [u64; 8] {
        let mut d = [0; 8];
        let input = [r[0], 8 + ((counter as u64) << 32), r[1], r[2], m[0], m[1], m[2], m[3]];
        chunk(&self.state, 0, 0, &input, 0, &mut d);
        d
    }

    fn bits(d: &[u64; 8], from: usize, n: usize) -> usize {
        (0..n).map(|i| ((d[1 + (from + i) / 64] >> ((from + i) % 64) & 1) as usize) << i).sum()
    }

    fn index(&self, d: &[u64; 8]) -> u64 {
        d[0] & (u64::MAX >> (64 - self.params.height_to(self.params.layers() - 1)))
    }

    fn passes(&self, d: &[u64; 8]) -> bool {
        Hash::bits(d, self.params.fors_height * self.params.fors_trees, self.params.test_bits) == 0
    }

    pub fn message_digest(&self, r: &Value, counter: u32, m: &Word) -> Digest {
        let (d, s) = (self.raw_digest(r, counter, m), self.params);
        let leaves = (0..s.fors_trees).map(|i| Hash::bits(&d, s.fors_height * i, s.fors_height)).collect();
        Digest { index: self.index(&d), leaves, passes: self.passes(&d) }
    }

    /// Hashes a level of leaves up to its pair, and lists the siblings of `position`, lowest first.
    fn climb(
        &self,
        mut level: Vec<Value>,
        mut position: usize,
        address: impl Fn(usize, u64) -> (u64, u64),
    ) -> (Vec<Value>, Pair) {
        let mut path = vec![];
        let mut height = 0;
        loop {
            path.push(level[position ^ 1]);
            if level.len() == 2 {
                return (path, [level[0], level[1]]);
            }
            height += 1;
            position >>= 1;
            level = (0..level.len() / 2)
                .map(|c| {
                    let (at, ad) = address(height, c as u64);
                    self.node(at, ad, &[level[2 * c], level[2 * c + 1]])
                })
                .collect();
        }
    }

    /// The pair that a leaf and its path lead to.
    fn follow(&self, leaf: Value, position: u64, path: &[Value], address: impl Fn(usize) -> (u64, u64)) -> Pair {
        let mut x = leaf;
        for (j, sibling) in path.iter().enumerate() {
            let pair = if position >> j & 1 == 1 { [*sibling, x] } else { [x, *sibling] };
            if j + 1 == path.len() {
                return pair;
            }
            let (at, ad) = address(j + 1);
            x = self.node(at, ad, &pair);
        }
        unreachable!()
    }
}

/// One layer of a signature.
#[derive(Clone, Debug, PartialEq)]
pub struct Layer {
    pub counter: u32,
    pub chains: Vec<Value>,
    pub path: Vec<Value>,
}

/// A parsed signature. `layers` is indexed by layer, top first.
#[derive(Clone, Debug, PartialEq)]
pub struct Signature {
    pub p: Word,
    pub r: Value,
    pub counter: u32,
    pub fors: Vec<(Value, Vec<Value>)>,
    pub layers: Vec<Layer>,
}

impl Signature {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut o = vec![];
        let put = |o: &mut Vec<u8>, w: &[u64]| o.extend(w.iter().flat_map(|x| x.to_le_bytes()));
        put(&mut o, &self.p);
        put(&mut o, &self.r);
        o.extend(self.counter.to_le_bytes());
        for (secret, path) in &self.fors {
            put(&mut o, secret);
            put(&mut o, path.as_flattened());
        }
        for layer in self.layers.iter().rev() {
            o.extend(layer.counter.to_le_bytes());
            put(&mut o, layer.chains.as_flattened());
            put(&mut o, layer.path.as_flattened());
        }
        o
    }

    /// The form that the circuits take, in which a counter fills the high half of a word.
    pub fn to_words(&self) -> Vec<u64> {
        let mut o = [&self.p[..], &self.r, &[(self.counter as u64) << 32]].concat();
        for (secret, path) in &self.fors {
            o.extend(secret.iter().chain(path.as_flattened()));
        }
        for layer in self.layers.iter().rev() {
            o.push((layer.counter as u64) << 32);
            o.extend(layer.chains.as_flattened().iter().chain(layer.path.as_flattened()));
        }
        o
    }

    pub fn from_bytes(params: &Params, bytes: &[u8]) -> Option<Signature> {
        if bytes.len() != params.signature_bytes() {
            return None;
        }
        let rest = Cell::new(bytes);
        let take = |n: usize| {
            let (a, b) = rest.get().split_at(n);
            rest.set(b);
            a
        };
        let counter = || u32::from_le_bytes(take(4).try_into().unwrap());
        let value = || -> Value { prime_rows::base::words(take(24)).try_into().unwrap() };
        let values = |n: usize| -> Vec<Value> { (0..n).map(|_| value()).collect() };
        let p = prime_rows::base::words(take(32)).try_into().unwrap();
        let r = value();
        let c = counter();
        let fors = (0..params.fors_trees).map(|_| (value(), values(params.fors_height))).collect();
        let layer = |h: &usize| Layer { counter: counter(), chains: values(params.chains), path: values(*h) };
        let mut layers: Vec<Layer> = params.heights.iter().rev().map(layer).collect();
        layers.reverse();
        Some(Signature { p, r, counter: c, fors, layers })
    }
}

/// What a build adds to the specified search. The default adds nothing.
#[derive(Clone, Copy, Default, Debug, PartialEq)]
pub struct Hedge {
    /// Added to the randomizer of the message digest.
    pub randomizer: Value,
    /// Where the search for the counter of each one-time signature starts.
    pub first_counter: u32,
}

/// The secret trees under one key for secrets. A signing key has one, and a forger builds its own.
pub struct Trees<'a> {
    pub hash: Hash<'a>,
    secrets: Word,
}

impl<'a> Trees<'a> {
    pub fn new(hash: Hash<'a>, secrets: Word) -> Trees<'a> {
        Trees { hash, secrets }
    }

    fn chain_starts(&self, key: u64, layer: usize) -> Vec<Value> {
        let mut e = vec![[0; 3]; self.hash.params.chains];
        prf(&self.secrets, &[key, ad(9, layer, 0)], 0, e.as_flattened_mut());
        e
    }

    fn open(&self, key: u64, layer: usize, digits: &[u8]) -> Vec<Value> {
        let down = |(i, x): (usize, Value)| (digits[i]..3).rev().fold(x, |x, p| self.hash.step(key, layer, p, i, &x));
        self.chain_starts(key, layer).into_iter().enumerate().map(down).collect()
    }

    fn tree(&self, layer: usize, key: u64) -> (Vec<Value>, Pair) {
        let h = self.hash.params.heights[layer];
        let first = key >> h << h;
        let zeros = vec![0; self.hash.params.chains];
        let leaves =
            (first..first + (1 << h)).map(|k| self.hash.leaf(k, layer, &self.open(k, layer, &zeros))).collect();
        self.hash.climb(leaves, (key - first) as usize, |j, c| ((first >> j) + c, ad(3, layer, j as u64)))
    }

    /// Opens the FORS key that a digest selects.
    pub fn fors(&self, d: &Digest) -> (Vec<(Value, Vec<Value>)>, Pair) {
        let (mut opened, mut pairs) = (vec![], vec![]);
        for (i, j) in d.leaves.iter().enumerate() {
            let at = 1024 * i as u64;
            let mut secrets = vec![[0; 3]; 1 << self.hash.params.fors_height];
            prf(&self.secrets, &[d.index, ad(10, 0, at)], 0, secrets.as_flattened_mut());
            let leaf = |(n, x): (usize, &Value)| self.hash.value(&[d.index, ad(5, 0, at + n as u64), x[0], x[1], x[2]]);
            let leaves = secrets.iter().enumerate().map(leaf).collect();
            let (path, pair) = self.hash.climb(leaves, *j, |h, c| (d.index, ad(6, h, at + c)));
            opened.push((secrets[*j], path));
            pairs.push(pair);
        }
        (opened, self.hash.fors_key(d.index, &pairs))
    }

    /// Signs the pair below with the one-time key of `layer`, and returns the pair of that key's tree.
    pub fn sign_layer(&self, layer: usize, index: u64, below: &Pair, first: u32) -> Option<(Layer, Pair)> {
        let s = self.hash.params;
        let key = s.key_at(index, layer);
        let (counter, digits) = (0..GIVE_UP as u32).map(|g| first.wrapping_add(g)).find_map(|g| {
            let digits = s.digits(&self.hash.signed_digest(key, layer, g, below))?;
            s.in_windows(&digits).then_some((g, digits))
        })?;
        let chains = self.open(key, layer, &digits);
        let (path, pair) = self.tree(layer, key);
        Some((Layer { counter, chains, path }, pair))
    }
}

/// A signing key.
pub struct Key<'a> {
    trees: Trees<'a>,
    randomizers: Word,
    p: Word,
    /// The 32-byte public key.
    pub public: Word,
}

impl<'a> Key<'a> {
    pub fn new(params: &'a Params, seed: &Word) -> Key<'a> {
        let id = params.id;
        let (mut subkeys, mut p) = ([[0; 4]; 2], [0; 4]);
        prf(seed, &[0, 11, 0, 0, id[0], id[1], id[2], id[3]], 0, subkeys.as_flattened_mut());
        prf(seed, &[0, ad(11, 0, 1), 0, 0, id[0], id[1], id[2], id[3]], 0, &mut p);
        let trees = Trees::new(Hash::new(params, &p), subkeys[0]);
        let public = trees.hash.root(&trees.tree(0, 0).1);
        Key { trees, randomizers: subkeys[1], p, public }
    }

    /// The specified signature, a function of the key and the message alone.
    pub fn sign(&self, m: &Word) -> Option<Signature> {
        self.sign_hedged(m, &Hedge::default())
    }

    /// A signature that verifies but departs from the specified search by `hedge`.
    pub fn sign_hedged(&self, m: &Word, hedge: &Hedge) -> Option<Signature> {
        let hash = &self.trees.hash;
        let mut r = [0; 3];
        let tries = (0..GIVE_UP).find(|t| {
            if t % 256 == 0 {
                prf(&self.randomizers, &[0, 12, 0, 0, m[0], m[1], m[2], m[3]], t / 256, &mut r);
                r = std::array::from_fn(|i| r[i] ^ hedge.randomizer[i]);
            }
            hash.passes(&hash.raw_digest(&r, (t % 256) as u32, m))
        })?;
        let counter = (tries % 256) as u32;
        let digest = hash.message_digest(&r, counter, m);
        let (fors, mut below) = self.trees.fors(&digest);
        let mut layers = vec![];
        for l in (0..hash.params.layers()).rev() {
            let (layer, pair) = self.trees.sign_layer(l, digest.index, &below, hedge.first_counter)?;
            layers.push(layer);
            below = pair;
        }
        layers.reverse();
        Some(Signature { p: self.p, r, counter, fors, layers })
    }
}

/// What the verifier computes on its way up: for each layer, the one-time key and the digits that it signed.
pub struct Trace {
    pub index: u64,
    pub digits: Vec<Vec<u8>>,
    pub root: Word,
}

/// Follows a signature from the message to the public key that it implies.
pub fn trace(params: &Params, m: &Word, s: &Signature) -> Option<Trace> {
    let hash = Hash::new(params, &s.p);
    let d = hash.message_digest(&s.r, s.counter, m);
    if !d.passes {
        return None;
    }
    let mut pairs = vec![];
    for (i, (j, (x, path))) in d.leaves.iter().zip(&s.fors).enumerate() {
        let (at, j) = (1024 * i as u64, *j as u64);
        let leaf = hash.value(&[d.index, ad(5, 0, at + j), x[0], x[1], x[2]]);
        pairs.push(hash.follow(leaf, j, path, |h| (d.index, ad(6, h, at + (j >> h)))));
    }
    let mut below = hash.fors_key(d.index, &pairs);
    let mut all = vec![];
    for (l, layer) in s.layers.iter().enumerate().rev() {
        let key = params.key_at(d.index, l);
        let digits = params.digits(&hash.signed_digest(key, l, layer.counter, &below))?;
        let end = |(i, x): (usize, &Value)| (0..digits[i]).rev().fold(*x, |x, p| hash.step(key, l, p, i, &x));
        let ends: Vec<Value> = layer.chains.iter().enumerate().map(end).collect();
        below = hash.follow(hash.leaf(key, l, &ends), key, &layer.path, |h| (key >> h, ad(3, l, h as u64)));
        all.push(digits);
    }
    all.reverse();
    Some(Trace { index: d.index, digits: all, root: hash.root(&below) })
}

pub fn verify(params: &Params, public: &Word, m: &Word, signature: &[u8]) -> bool {
    let parsed = Signature::from_bytes(params, signature);
    parsed.and_then(|s| trace(params, m, &s)).is_some_and(|t| t.root == *public)
}
