//! SHA-256 and SLH-DSA-SHA2-128f (FIPS 205), for test keys. Hash values are pairs of big-endian words.
use ledger::{bytes, word, W};

pub const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01,
    0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
    0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147,
    0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08,
    0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
    0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];
/// The state, as four words of two halves each.
pub type State = [u64; 4];
pub const IV: State = [0x6a09e667bb67ae85, 0x3c6ef372a54ff53a, 0x510e527f9b05688c, 0x1f83d9ab5be0cd19];
pub type Node = [u64; 2];
/// The context string of the ledger's signatures.
pub const CONTEXT: &[u8] = b"pq-slh";
pub const LAYERS: usize = 22;
pub const TREES: usize = 33;
pub const CHAINS: usize = 35;
/// Hash values in a signature.
pub const NODES: usize = 1 + 7 * TREES + 38 * LAYERS;

/// One compression. The block is bits 16 to 527 of nine words.
pub fn compress(h: &State, v: &[u64]) -> State {
    let mut w = [0u32; 64];
    for i in 0..8 {
        (w[2 * i], w[2 * i + 1]) = ((v[i] >> 16) as u32, (v[i] << 16 | v[i + 1] >> 48) as u32);
    }
    for i in 16..64 {
        let (a, b) = (w[i - 15], w[i - 2]);
        let (s0, s1) = (a.rotate_right(7) ^ a.rotate_right(18) ^ a >> 3, b.rotate_right(17) ^ b.rotate_right(19) ^ b >> 10);
        w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
    }
    let h: [u32; 8] = std::array::from_fn(|i| (h[i / 2] >> (32 * (1 - i % 2))) as u32);
    let mut s = h;
    for i in 0..64 {
        let [a, b, c, d, e, f, g, z] = s;
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let t1 = z.wrapping_add(s1).wrapping_add(e & f ^ !e & g).wrapping_add(K[i]).wrapping_add(w[i]);
        let t2 = (a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22)).wrapping_add(a & b ^ a & c ^ b & c);
        s = [t1.wrapping_add(t2), a, b, c, d.wrapping_add(t1), e, f, g];
    }
    std::array::from_fn(|i| (h[2 * i].wrapping_add(s[2 * i]) as u64) << 32 | h[2 * i + 1].wrapping_add(s[2 * i + 1]) as u64)
}
/// Whole blocks of bytes as the words that compress reads: 16 zero bits first, and 48 last.
pub fn shifted(m: &[u8]) -> Vec<u64> {
    [&[0; 2], m, &[0; 6]].concat().chunks(8).map(|c| u64::from_be_bytes(c.try_into().unwrap())).collect()
}
/// The padding after n bytes.
pub fn pad(n: usize) -> Vec<u8> {
    [&[0x80][..], &vec![0; (119 - n % 64) % 64], &(8 * n as u64).to_be_bytes()].concat()
}
pub fn be(w: &[u64]) -> Vec<u8> {
    w.iter().flat_map(|x| x.to_be_bytes()).collect()
}
/// Sees every compression of a verification: state, block and result.
pub type Log<'a> = &'a mut dyn FnMut(&State, &[u64], &State);
fn run(mut s: State, v: &[u64], log: Log) -> State {
    for i in 0..v.len() / 8 {
        let (h, b) = (s, &v[8 * i..8 * i + 9]);
        s = compress(&h, b);
        log(&h, b, &s);
    }
    s
}
pub fn sha256(m: &[u8]) -> State {
    run(IV, &shifted(&[m, &pad(m.len())].concat()), &mut |_, _, _| ())
}
/// The words after k words of input to a tweaked hash.
pub fn tail(k: usize) -> Vec<u64> {
    [vec![1 << 63], vec![0; (8 - (k + 4) % 8) % 8], vec![(688 + 64 * k as u64) << 48]].concat()
}
/// (layer, tree, type, and three fields)
pub type Address = (usize, u64, u64, u64, u64, u64);
pub fn address((layer, tree, ty, a, b, c): Address) -> [u64; 3] {
    [(layer as u64) << 40 | tree >> 24, tree << 40 | ty << 32 | a, b << 32 | c]
}
/// F, H and T, from the state after the public seed.
fn th(h: &State, a: Address, x: &[u64], log: Log) -> Node {
    let s = run(*h, &[&address(a), x, &tail(x.len())].concat(), log);
    [s[0], s[1]]
}
fn quiet(h: &State, a: Address, x: &[u64]) -> Node {
    th(h, a, x, &mut |_, _, _| ())
}
pub fn step(h: &State, (layer, tree, leaf): (usize, u64, u64), chain: usize, s: usize, x: &Node) -> Node {
    let a = address((layer, tree, 0, leaf, chain as u64, s as u64));
    let o = compress(h, &[a[0], a[1], a[2], x[0], x[1], 1 << 63, 0, 0, 816 << 48]);
    [o[0], o[1]]
}
pub fn digits(x: &Node) -> [usize; CHAINS] {
    let d = |i: usize| (x[i / 16] >> (60 - i % 16 * 4) & 15) as usize;
    let sum: usize = (0..32).map(|i| 15 - d(i)).sum();
    std::array::from_fn(|i| if i < 32 { d(i) } else { sum >> (4 * (34 - i)) & 15 })
}
fn seeded(seed: &[u8], log: Log) -> State {
    run(IV, &shifted(&[seed, &[0; 48]].concat()), log)
}
/// What the message selects: five words of digest, the tree and the leaf.
pub struct Digest {
    pub inner: State,
    pub words: [u64; 5],
    pub tree: u64,
    pub leaf: u64,
}
impl Digest {
    fn new(r: &Node, pk: &[u8], y: &[u8], log: Log) -> Digest {
        let m = [&be(r), pk, &[0, CONTEXT.len() as u8], CONTEXT, y].concat();
        let inner = run(IV, &shifted(&[&m[..], &pad(m.len())].concat()), log);
        let t = run(IV, &shifted(&[&be(r), &pk[..16], &be(&inner)].concat()), log);
        let [a, b] = [0u32, 1].map(|i| run(t, &shifted(&[&i.to_be_bytes()[..], &pad(68)].concat()), log));
        let words = [a[0], a[1], a[2], a[3], b[0]];
        Digest { inner, words, tree: (a[3] << 8 | b[0] >> 56) & !(1 << 63), leaf: b[0] >> 48 & 7 }
    }
    /// The index in tree i of the few-time signature.
    pub fn index(&self, i: usize) -> u64 {
        (0..6).fold(i as u64, |s, b| s << 1 | self.words[(6 * i + b) / 64] >> (63 - (6 * i + b) % 64) & 1)
    }
}
/// A chain of a signature: its address, digit, start and end.
#[derive(Clone, Copy, Default)]
pub struct Chain {
    pub at: (usize, u64, u64),
    pub index: usize,
    pub digit: usize,
    pub start: Node,
    pub end: Node,
}
/// All that a verification computes.
pub struct Trace {
    pub seeded: State,
    pub digest: Digest,
    /// for each layer, the node that it signs
    pub signed: Vec<Node>,
    pub chains: Vec<Chain>,
    pub valid: bool,
}
fn climb(h: &State, a: impl Fn(u64, u64) -> Address, mut index: u64, mut x: Node, path: &[Node], log: Log) -> Node {
    for (z, u) in path.iter().enumerate() {
        let m = if index & 1 == 0 { [x, *u] } else { [*u, x] };
        index >>= 1;
        x = th(h, a(z as u64 + 1, index), m.as_flattened(), log);
    }
    x
}
/// slh_verify. The log sees all compressions but those of the chains.
pub fn verify(vk: &W, m: &W, sig: &[u64], log: Log) -> Trace {
    let (pk, g): (_, Vec<Node>) = (bytes(&[*vk]), sig.chunks(2).map(|c| [c[0], c[1]]).collect());
    assert_eq!(g.len(), NODES);
    let h = seeded(&pk[..16], log);
    let d = Digest::new(&g[0], &pk, &bytes(&[*m]), log);
    let (mut tree, mut leaf, mut roots) = (d.tree, d.leaf, vec![]);
    for (i, g) in g[1..1 + 7 * TREES].chunks(7).enumerate() {
        let x = th(&h, (0, tree, 3, leaf, 0, d.index(i)), &g[0], log);
        roots.extend(climb(&h, |z, i| (0, tree, 3, leaf, z, i), d.index(i), x, &g[1..], log));
    }
    let (mut x, mut signed, mut chains) = (th(&h, (0, tree, 4, leaf, 0, 0), &roots, log), vec![], vec![]);
    for (j, g) in g[1 + 7 * TREES..].chunks(38).enumerate() {
        signed.push(x);
        let (at, mut ends) = ((j, tree, leaf), vec![]);
        for (index, digit) in digits(&x).into_iter().enumerate() {
            let end = (digit..15).fold(g[index], |x, s| step(&h, at, index, s, &x));
            chains.push(Chain { at, index, digit, start: g[index], end });
            ends.extend(end);
        }
        x = th(&h, (j, tree, 1, leaf, 0, 0), &ends, log);
        x = climb(&h, |z, i| (j, tree, 2, 0, z, i), leaf, x, &g[CHAINS..], log);
        (leaf, tree) = (tree & 7, tree >> 3);
    }
    Trace { seeded: h, digest: d, signed, chains, valid: be(&x) == pk[16..] }
}

/// A key from its three seeds.
pub struct Key {
    sk: Node,
    prf: Vec<u8>,
    h: State,
    pub vk: W,
}
impl Key {
    pub fn from_seeds(sk: &[u8], prf: &[u8], seed: &[u8]) -> Key {
        let half = |b: &[u8]| u64::from_be_bytes(b.try_into().unwrap());
        let mut k = Key { sk: [half(&sk[..8]), half(&sk[8..])], prf: prf.to_vec(), h: seeded(seed, &mut |_, _, _| ()), vk: [0; 4] };
        k.vk = word(&[seed, &be(&k.node(LAYERS - 1, 0, 0, 3))].concat());
        k
    }
    pub fn new(seed: &W) -> Key {
        let s = prover::hash::shake256(&bytes(&[*seed]), 48);
        Key::from_seeds(&s[..16], &s[16..32], &s[32..])
    }
    fn chain(&self, at: (usize, u64, u64), i: usize, n: usize) -> Node {
        (0..n).fold(quiet(&self.h, (at.0, at.1, 5, at.2, i as u64, 0), &self.sk), |x, s| step(&self.h, at, i, s, &x))
    }
    fn node(&self, j: usize, tree: u64, i: u64, z: u64) -> Node {
        if z == 0 {
            let ends: Vec<u64> = (0..CHAINS).flat_map(|c| self.chain((j, tree, i), c, 15)).collect();
            return quiet(&self.h, (j, tree, 1, i, 0, 0), &ends);
        }
        quiet(&self.h, (j, tree, 2, 0, z, i), &[self.node(j, tree, 2 * i, z - 1), self.node(j, tree, 2 * i + 1, z - 1)].concat())
    }
    fn few(&self, tree: u64, leaf: u64, i: u64, z: u64) -> Node {
        let x = match z {
            0 => quiet(&self.h, (0, tree, 6, leaf, 0, i), &self.sk).to_vec(),
            _ => [self.few(tree, leaf, 2 * i, z - 1), self.few(tree, leaf, 2 * i + 1, z - 1)].concat(),
        };
        quiet(&self.h, (0, tree, 3, leaf, z, i), &x)
    }
    /// Deterministic slh_sign.
    pub fn sign(&self, m: &W) -> Vec<u64> {
        let (pk, y) = (bytes(&[self.vk]), bytes(&[*m]));
        let keyed = |c: u8| (0..64).map(|i| self.prf.get(i).unwrap_or(&0) ^ c).collect::<Vec<u8>>();
        let inner = sha256(&[&keyed(0x36), &pk[..16], &[0, CONTEXT.len() as u8], CONTEXT, &y].concat());
        let r = sha256(&[keyed(0x5c), be(&inner)].concat());
        let d = Digest::new(&[r[0], r[1]], &pk, &y, &mut |_, _, _| ());
        let (mut tree, mut leaf, mut sig, mut roots) = (d.tree, d.leaf, r[..2].to_vec(), vec![]);
        for i in 0..TREES {
            let p = d.index(i);
            sig.extend(quiet(&self.h, (0, tree, 6, leaf, 0, p), &self.sk));
            sig.extend((0..6).flat_map(|z| self.few(tree, leaf, p >> z ^ 1, z)));
            roots.extend(self.few(tree, leaf, i as u64, 6));
        }
        let mut x = quiet(&self.h, (0, tree, 4, leaf, 0, 0), &roots);
        for j in 0..LAYERS {
            sig.extend(digits(&x).iter().enumerate().flat_map(|(i, &n)| self.chain((j, tree, leaf), i, n)));
            sig.extend((0..3).flat_map(|z| self.node(j, tree, leaf >> z ^ 1, z)));
            x = self.node(j, tree, 0, 3);
            (leaf, tree) = (tree & 7, tree >> 3);
        }
        sig
    }
}
