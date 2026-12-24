//! The stateless hash-based signer with 16-byte values (16,736-byte signatures, windowed digests).
//! Trees are built 16 leaves at a time.
use crate::blake3::{self, broadcast, compress, compress_lanes, compress_wide, Lanes, END, IV, KEYED, LANES, ROOT, START};
use crate::word::*;

const CHAINS: usize = 64;
const SUM: usize = 71;
const FORS_HEIGHT: usize = 8;
const FORS_TREES: usize = 23;
const HEIGHTS: [usize; 12] = [4, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5];
const LAYERS: usize = HEIGHTS.len();
pub const SIG_BYTES: usize = 64 + FORS_TREES * 16 * (FORS_HEIGHT + 1) + LAYERS * (4 + 16 * CHAINS) + 16 * 64;

/// Limbs in the variables of one signature check.
pub const CIRCUIT_VARS: usize = 16 + FORS_TREES * 2 * (FORS_HEIGHT + 1) + LAYERS * (1 + 2 * CHAINS + 7 * SUM) + 2 * 64;

/// A 16-byte value.
type V = [u64; 2];

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Layer {
    pub counter: u64,
    pub values: Vec<V>,
    pub path: Vec<V>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Signature {
    pub p: W,
    pub r: W,
    pub fors: Vec<(V, Vec<V>)>,
    /// Bottom layer first.
    pub layers: Vec<Layer>,
}

/// The first chain in the window of row j.
fn base(j: usize) -> usize {
    ((2 * j + 1) * CHAINS / (2 * SUM)).saturating_sub(7).min(49)
}

fn ad(kind: u64, layer: usize, rest: usize) -> u64 {
    kind + 16 * layer as u64 + ((rest as u64) << 14)
}

fn digit(y: &V, i: usize) -> usize {
    ((y[0] >> i & 1) + 2 * (y[1] >> i & 1)) as usize
}

fn sum_ok(y: &V) -> bool {
    (y[0].count_ones() + 2 * y[1].count_ones()) as usize == SUM
}

fn windowed(y: &V) -> bool {
    let mut rows = 0;
    (0..CHAINS).all(|i| {
        rows += digit(y, i);
        digit(y, i) == 0 || (base(rows - 1) <= i && i < base(rows - 1) + 15)
    })
}

fn low(x: W) -> V {
    [x[0], x[1]]
}

fn block(l: &[u64]) -> [u64; 8] {
    std::array::from_fn(|i| *l.get(i).unwrap_or(&0))
}

/// H(P, words), from the chaining value k after the block P | id.
fn h(k: &W, words: &[u64]) -> W {
    let (mut cv, mut rest) = (*k, words);
    while rest.len() > 8 {
        let o = compress_wide(&cv, &block(rest), 0, 64, 0);
        cv = [o[0], o[1], o[2], o[3]];
        rest = &rest[8..];
    }
    let o = compress_wide(&cv, &block(rest), 0, 8 * rest.len() as u32, END | ROOT);
    [o[0], o[1], o[2], o[3]]
}

/// State of Lambda(key; x | y, 1) before its output blocks.
fn stream(key: &W, x: &W, y: &W) -> W {
    compress(key, x, y, 0, 64, KEYED | START)
}

fn stream_block(state: &W, t: u64) -> [u64; 8] {
    compress_wide(state, &[1, 0, 0, 0, 0, 0, 0, 0], t, 8, KEYED | END | ROOT)
}

fn step(k: &W, alpha: u64, layer: usize, p: usize, chain: usize, x: V) -> V {
    low(h(k, &[alpha, ad(1, layer, p), x[0], x[1], 1 << chain]))
}

fn leaf(k: &W, alpha: u64, layer: usize, ends: &[V]) -> W {
    let mut w = vec![alpha, ad(2, layer, 0)];
    w.extend(ends[..59].iter().flatten());
    let first = low(h(k, &w));
    let mut w = vec![alpha, ad(2, layer, 1), first[0], first[1]];
    w.extend(ends[59..].iter().flatten());
    h(k, &w)
}

/// From x at leaf `index` up the path; `address(j, index >> j)` names the node of height j.
fn climb(k: &W, mut x: W, index: u64, path: &[V], address: impl Fn(usize, u64) -> V) -> W {
    for (j, s) in path.iter().enumerate() {
        let a = address(j + 1, index >> (j + 1));
        let (l, r) = if index >> j & 1 == 1 { (*s, low(x)) } else { (low(x), *s) };
        x = h(k, &[a[0], a[1], l[0], l[1], r[0], r[1]]);
    }
    x
}

// Sixteen lanes. A limb of each lane is a pair of 32-bit lane words.
type Limb = [Lanes; 2];

fn same(x: u64) -> Limb {
    [[x as u32; LANES], [(x >> 32) as u32; LANES]]
}

fn each(f: impl Fn(usize) -> u64) -> Limb {
    [std::array::from_fn(|i| f(i) as u32), std::array::from_fn(|i| (f(i) >> 32) as u32)]
}

fn lane(x: &[Lanes], limb: usize, i: usize) -> u64 {
    x[2 * limb][i] as u64 | (x[2 * limb + 1][i] as u64) << 32
}

fn lanes_block(l: &[Limb]) -> [Lanes; 16] {
    let mut m = [[0; LANES]; 16];
    for (i, x) in l.iter().take(8).enumerate() {
        m[2 * i] = x[0];
        m[2 * i + 1] = x[1];
    }
    m
}

fn h_lanes(k: &[Lanes; 8], words: &[Limb]) -> [Lanes; 16] {
    let (mut cv, mut rest) = (*k, words);
    while rest.len() > 8 {
        cv = compress_lanes(&cv, &lanes_block(rest), [0; LANES], 64, 0)[..8].try_into().unwrap();
        rest = &rest[8..];
    }
    compress_lanes(&cv, &lanes_block(rest), [0; LANES], 8 * rest.len() as u32, END | ROOT)
}

fn value(o: &[Lanes], quarter: usize) -> [Limb; 2] {
    [[o[4 * quarter], o[4 * quarter + 1]], [o[4 * quarter + 2], o[4 * quarter + 3]]]
}

/// Levels of a tree above its leaves, 16 nodes at a time. Returns the path of `index` and the 32-byte top node.
fn tree(k: &W, mut level: Vec<V>, index: usize, address: impl Fn(usize, usize) -> V) -> (Vec<V>, W) {
    let wide = broadcast(k);
    let mut path = vec![];
    let mut j = 0;
    loop {
        path.push(level[(index >> j) ^ 1]);
        j += 1;
        let n = level.len() / 2;
        if n == 1 {
            let a = address(j, 0);
            return (path, h(k, &[a[0], a[1], level[0][0], level[0][1], level[1][0], level[1][1]]));
        }
        let mut next = Vec::with_capacity(n);
        for c in (0..n).step_by(LANES) {
            let at = |i: usize| (c + i).min(n - 1);
            let child = |side: usize, limb: usize| each(|i| level[2 * at(i) + side][limb]);
            let o = h_lanes(&wide, &[
                each(|i| address(j, at(i))[0]), each(|i| address(j, at(i))[1]),
                child(0, 0), child(0, 1), child(1, 0), child(1, 1),
            ]);
            next.extend((0..LANES.min(n - c)).map(|i| [lane(&o, 0, i), lane(&o, 1, i)]));
        }
        level = next;
    }
}

/// The parameter set on one ledger.
#[derive(Clone)]
pub struct Scheme {
    pub id: W,
}

pub struct Key {
    k1: W,
    k2: W,
    p: W,
    k: W,
    pub vk: W,
}

impl Scheme {
    pub fn new(chain_id: &W) -> Self {
        let mut t = b"pq-sig128".to_vec();
        t.resize(16, 0);
        t.extend(to_bytes(chain_id));
        t.extend([CHAINS, 15, SUM, FORS_HEIGHT, FORS_TREES, LAYERS].iter().chain(&HEIGHTS).map(|x| *x as u8));
        t.resize(70, 0);
        t.extend((0..SUM).map(|j| base(j) as u8));
        Scheme { id: blake3::hash(&t) }
    }

    fn start(&self, p: &W) -> W {
        compress(&IV, p, &self.id, 0, 64, START)
    }

    pub fn keygen(&self, seed: &W) -> Key {
        let sub = |r| stream_block(&stream(seed, &[0, ad(11, 0, r), 0, 0], &self.id), 0);
        let (u, p) = (sub(0), sub(1));
        let p: W = p[..4].try_into().unwrap();
        let mut key = Key { k1: u[..4].try_into().unwrap(), k2: u[4..].try_into().unwrap(), p, k: self.start(&p), vk: ZERO };
        key.vk = key.layer_tree(0, 0).1;
        key
    }

    /// Runs the verifier. `visit` sees each layer's index, key number, digest and chain ends.
    fn walk(&self, vk: &W, m: &W, s: &Signature, mut visit: impl FnMut(&W, usize, u64, &V, &[V])) -> Option<W> {
        let shape = s.fors.len() == FORS_TREES
            && s.fors.iter().all(|t| t.1.len() == FORS_HEIGHT)
            && s.layers.len() == LAYERS
            && s.layers.iter().zip(HEIGHTS.iter().rev()).all(|(y, h)| y.values.len() == CHAINS && y.path.len() == *h);
        if !shape {
            return None;
        }
        let k = self.start(&s.p);
        let (mut alpha, leaves) = draw(&k, &s.r, vk, m);
        let mut roots = vec![alpha, 7];
        for (i, (secret, path)) in s.fors.iter().enumerate() {
            let x = h(&k, &[alpha, ad(5, 0, 512 * i + leaves[i]), secret[0], secret[1]]);
            roots.extend(low(climb(&k, x, leaves[i] as u64, path, |j, n| [alpha, ad(6, j, 512 * i + n as usize)])));
        }
        let mut x = h(&k, &roots);
        for (y, l) in s.layers.iter().zip((0..LAYERS).rev()) {
            let digest = low(h(&k, &[alpha, ad(4, l, 0), x[0], x[1], y.counter]));
            if !sum_ok(&digest) {
                return None;
            }
            let walk = |(i, v): (usize, &V)| (0..digit(&digest, i)).rev().fold(*v, |x, p| step(&k, alpha, l, p, i, x));
            let ends: Vec<V> = y.values.iter().enumerate().map(walk).collect();
            visit(&k, l, alpha, &digest, &ends);
            x = climb(&k, leaf(&k, alpha, l, &ends), alpha, &y.path, |j, n| [n, ad(3, l, j)]);
            alpha >>= y.path.len();
        }
        Some(x)
    }

    pub fn verify(&self, vk: &W, m: &W, s: &Signature) -> bool {
        self.walk(vk, m, s, |_, _, _, _, _| ()) == Some(*vk)
    }

    /// Every digest is windowed, so that the signature fits the circuit.
    pub fn fits_circuit(&self, vk: &W, m: &W, s: &Signature) -> bool {
        let mut ok = true;
        self.walk(vk, m, s, |_, _, _, y, _| ok &= windowed(y)).is_some() && ok
    }

    /// The variables of the circuit's signature check: key, message, the signature with chain ends in place of chain
    /// values, and for each chain step its input, the chain's tag and four bits that route its output.
    pub fn circuit_vars(&self, vk: &W, m: &W, s: &Signature) -> Option<Vec<u64>> {
        let mut head = [*vk, *m, s.p, s.r].concat();
        for (secret, path) in &s.fors {
            head.extend(secret.iter().chain(path.iter().flatten()));
        }
        let mut rows = vec![];
        self.walk(vk, m, s, |k, l, alpha, y, ends| {
            let layer = &s.layers[LAYERS - 1 - l];
            head.push(layer.counter);
            head.extend(ends.iter().chain(&layer.path).flatten());
            let mut row = 0;
            for (i, v) in layer.values.iter().enumerate() {
                let (a, mut x) = (digit(y, i), *v);
                row += a;
                for p in (0..a).rev() {
                    let route = if p == 0 { i.saturating_sub(base(row - 1)) % 16 } else { 15 };
                    rows.extend([x[0], x[1], 1 << i]);
                    rows.extend((0..4).map(|b| (route >> b & 1) as u64));
                    x = step(k, alpha, l, p, i, x);
                }
            }
        })?;
        head.extend(rows);
        Some(head)
    }
}

/// The index and the FORS leaves of a message.
fn draw(k: &W, r: &W, vk: &W, m: &W) -> (u64, [usize; FORS_TREES]) {
    let d = h(k, &[&[0, 8][..], r, vk, m].concat());
    (d[0], std::array::from_fn(|i| (d[1 + i / 8] >> (8 * (i % 8)) & 255) as usize))
}

impl Key {
    /// Leaves of the one-time keys first, ..., first + 15.
    fn leaves(&self, l: usize, first: u64) -> Vec<V> {
        let k = broadcast(&self.k);
        let alpha = each(|i| first + i as u64);
        let seed = lanes_block(&[alpha, same(ad(9, l, 0))]);
        let state: [Lanes; 8] = compress_lanes(&broadcast(&self.k1), &seed, [0; LANES], 64, KEYED | START)[..8].try_into().unwrap();
        let one = lanes_block(&[same(1)]);
        let mut ends = vec![alpha, same(ad(2, l, 0))];
        for t in 0..CHAINS / 4 {
            let starts = compress_lanes(&state, &one, [t as u32; LANES], 8, KEYED | END | ROOT);
            for q in 0..4 {
                let mut x = value(&starts, q);
                for p in (0..3).rev() {
                    x = value(&h_lanes(&k, &[alpha, same(ad(1, l, p)), x[0], x[1], same(1 << (4 * t + q))]), 0);
                }
                ends.extend(x);
            }
        }
        let first_hash = value(&h_lanes(&k, &ends[..120]), 0);
        let second = [&[alpha, same(ad(2, l, 1))][..], &first_hash, &ends[120..]].concat();
        let o = h_lanes(&k, &second);
        (0..LANES).map(|i| [lane(&o, 0, i), lane(&o, 1, i)]).collect()
    }

    /// The tree of layer l that holds key alpha: the path of that key, and the root.
    fn layer_tree(&self, l: usize, alpha: u64) -> (Vec<V>, W) {
        let n = 1u64 << HEIGHTS[l];
        let first = alpha / n * n;
        let leaves = (0..n).step_by(LANES).flat_map(|c| self.leaves(l, first + c)).collect();
        tree(&self.k, leaves, (alpha % n) as usize, |j, c| [(first >> j) + c as u64, ad(3, l, j)])
    }

    /// The secret and path of one leaf of FORS tree i, and the tree's root.
    fn fors_tree(&self, index: u64, i: usize, leaf: usize) -> (V, Vec<V>, V) {
        let k = broadcast(&self.k);
        let state = broadcast(&stream(&self.k1, &[index, ad(10, 0, 512 * i), 0, 0], &ZERO));
        let one = lanes_block(&[same(1)]);
        let (mut leaves, mut secret) = (vec![[0; 2]; 256], [0; 2]);
        for t in (0..64).step_by(LANES) {
            let secrets = compress_lanes(&state, &one, std::array::from_fn(|j| (t + j) as u32), 8, KEYED | END | ROOT);
            for q in 0..4 {
                let x = value(&secrets, q);
                let o = h_lanes(&k, &[same(index), each(|j| ad(5, 0, 512 * i + 4 * (t + j) + q)), x[0], x[1]]);
                for j in 0..LANES {
                    leaves[4 * (t + j) + q] = [lane(&o, 0, j), lane(&o, 1, j)];
                    if 4 * (t + j) + q == leaf {
                        secret = [lane(&secrets, 2 * q, j), lane(&secrets, 2 * q + 1, j)];
                    }
                }
            }
        }
        let (path, root) = tree(&self.k, leaves, leaf, |j, c| [index, ad(6, j, 512 * i + c)]);
        (secret, path, low(root))
    }

    /// The least counter below 2^24 whose digest has the right sum and is windowed.
    fn counter(&self, l: usize, alpha: u64, x: &W) -> Option<(u64, V)> {
        let k = broadcast(&self.k);
        (0..1u64 << 24).step_by(LANES).find_map(|t| {
            let o = h_lanes(&k, &[same(alpha), same(ad(4, l, 0)), same(x[0]), same(x[1]), each(|i| t + i as u64)]);
            (0..LANES).map(|i| (t + i as u64, [lane(&o, 0, i), lane(&o, 1, i)])).find(|c| sum_ok(&c.1) && windowed(&c.1))
        })
    }

    pub fn sign(&self, m: &W) -> Option<Signature> {
        let r: W = stream_block(&stream(&self.k2, &[0, 12, 0, 0], m), 0)[..4].try_into().unwrap();
        let (mut alpha, leaves) = draw(&self.k, &r, &self.vk, m);
        let (mut fors, mut roots) = (vec![], vec![alpha, 7]);
        for (i, leaf) in leaves.iter().enumerate() {
            let (secret, path, root) = self.fors_tree(alpha, i, *leaf);
            fors.push((secret, path));
            roots.extend(root);
        }
        let mut x = h(&self.k, &roots);
        let mut layers = vec![];
        for l in (0..LAYERS).rev() {
            let (counter, y) = self.counter(l, alpha, &x)?;
            let state = stream(&self.k1, &[alpha, ad(9, l, 0), 0, 0], &ZERO);
            let starts: Vec<u64> = (0..CHAINS as u64 / 4).flat_map(|t| stream_block(&state, t)).collect();
            let open = |i: usize| {
                (digit(&y, i)..3).rev().fold([starts[2 * i], starts[2 * i + 1]], |v, p| step(&self.k, alpha, l, p, i, v))
            };
            let (path, root) = self.layer_tree(l, alpha);
            layers.push(Layer { counter, values: (0..CHAINS).map(open).collect(), path });
            x = root;
            alpha >>= HEIGHTS[l];
        }
        Some(Signature { p: self.p, r, fors, layers })
    }
}

impl Signature {
    /// The transmitted form, with each counter in four bytes.
    pub fn to_bytes(&self) -> Vec<u8> {
        let values = |v: &[V]| limbs_to_bytes(v.as_flattened());
        let mut out = limbs_to_bytes(&[self.p, self.r].concat());
        for (secret, path) in &self.fors {
            out.extend(limbs_to_bytes(secret));
            out.extend(values(path));
        }
        for y in &self.layers {
            out.extend((y.counter as u32).to_le_bytes());
            out.extend(values(&y.values));
            out.extend(values(&y.path));
        }
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Signature> {
        if b.len() != SIG_BYTES {
            return None;
        }
        let mut at = 64;
        let mut values = |skip: usize, n: usize| -> Vec<V> {
            at += skip + 16 * n;
            b[at - 16 * n..at].chunks(16).map(|c| low(from_bytes(c))).collect()
        };
        let fors = (0..FORS_TREES).map(|_| (values(0, 1)[0], values(0, FORS_HEIGHT))).collect();
        let mut start = 64 + FORS_TREES * 16 * (FORS_HEIGHT + 1);
        let mut layer = |h: &usize| {
            let counter = from_bytes(&b[start..start + 4])[0];
            start += 4 + 16 * (CHAINS + h);
            Layer { counter, values: values(4, CHAINS), path: values(0, *h) }
        };
        let layers = HEIGHTS.iter().rev().map(&mut layer).collect();
        Some(Signature { p: from_bytes(&b[..32]), r: from_bytes(&b[32..64]), fors, layers })
    }
}
