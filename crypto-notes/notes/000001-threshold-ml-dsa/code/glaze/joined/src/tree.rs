//! The cap of a block's tree, made faster than [glaze_proof::pcs::commit] makes it and equal to it: all polynomials
//! are transformed side by side on cosets of 64 points, and four leaves or nodes are hashed at a time. The search for
//! a counter of work takes four at a time too.
use crate::form::Params;
use glaze_proof::Fp;
use glaze_proof::hash::{Digest, Hasher};
use glaze_proof::pcs::{self, Hashers};
use mldsa::keccak::keccak_p;
use zeroize::Zeroizing;

/// The digests of one level under two nodes of the cap.
type Level = [u64; COSET * MOST];
/// Bytes of a context with its length and its zeros.
const NAME: usize = 137;
const LEAF: &[u8] = b"glaze-joined/tree-leaf";
const NODE: &[u8] = b"glaze-joined/tree-node";
/// Points of a coset, which holds the leaves under two nodes of the cap.
const COSET: usize = 64;
/// Words of a block of the sponge, and the most words of a digest.
const RATE: usize = 17;
const MOST: usize = 8;

/// The context after its length, filled with zeros to 137 bytes, so that the values of a leaf begin at a whole word of
/// the sponge.
fn name(context: &[u8]) -> [u8; NAME] {
    let mut out = [0u8; NAME];
    out[0] = context.len() as u8;
    out[1..1 + context.len()].copy_from_slice(context);
    out
}

/// The hashes of the tree. The leaves have no salt.
pub fn hashers(p: &Params, context: &[u8]) -> Hashers {
    Hashers {
        leaf: Hasher::with_context(LEAF, &name(context), p.digest),
        node: Hasher::new(NODE, p.digest),
        salt: 0,
    }
}

/// The expression for each of 0 to 4, written out so that all places and turns are constants.
macro_rules! five {
    ($x:ident => $e:expr) => {
        five!($x => $e; 0 1 2 3 4)
    };
    ($x:ident => $e:expr; $($value:literal)*) => {
        [$({ let $x = $value; $e }),*]
    };
}

/// The rotation of each word in a round of Keccak-f[1600].
const TURNS: [u32; 25] =
    [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];

/// The round constants, from the shift register of FIPS 202, Algorithm 5.
const CONSTANTS: [u64; 24] = {
    let (mut constants, mut register, mut i) = ([0; 24], 1u8, 0);
    while i < 7 * 24 {
        constants[i / 7] |= (register as u64 & 1) << ((1 << (i % 7)) - 1);
        (register, i) = ((register << 1) ^ ((register >> 7) * 0x71), i + 1);
    }
    constants
};

/// Four states side by side: word w of state l stands at 4 w + l, so the loop over the states compiles to vector
/// instructions.
type Four = [u64; 100];

#[inline(always)]
fn row(a: &Four, d: &[u64; 5], next: &mut Four, l: usize, y: usize) {
    let from = five!(x => (x + 3 * y) % 5 + 5 * x);
    let b = five!(x => (a[4 * from[x] + l] ^ d[from[x] % 5]).rotate_left(TURNS[from[x]]));
    five!(x => next[4 * (x + 5 * y) + l] = b[x] ^ !b[(x + 1) % 5] & b[(x + 2) % 5]);
}

#[inline(always)]
fn round(a: &Four, next: &mut Four, constant: u64) {
    for l in 0..4 {
        let c = five!(x => a[4 * x + l] ^ a[4 * x + 20 + l] ^ a[4 * x + 40 + l] ^ a[4 * x + 60 + l] ^ a[4 * x + 80 + l]);
        let d = five!(x => c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1));
        five!(y => row(a, &d, next, l, y));
        next[l] ^= constant;
    }
}

#[inline(never)]
fn permute(a: &mut Four, between: &mut Four) {
    for i in 0..12 {
        round(a, between, CONSTANTS[2 * i]);
        round(between, a, CONSTANTS[2 * i + 1]);
    }
}

/// Adds bytes to a state from its first byte on.
fn add_bytes(state: &mut [u64; 25], bytes: &[u8]) {
    for i in 0..bytes.len() {
        state[i / 8] ^= (bytes[i] as u64) << (8 * (i % 8));
    }
}

/// The state of cSHAKE256 after its first block, for a label of under 32 bytes.
fn labelled(label: &[u8]) -> [u64; 25] {
    let (mut state, mut block) = ([0u64; 25], vec![1, 136, 1, 0, 1, 8 * label.len() as u8]);
    block.extend_from_slice(label);
    add_bytes(&mut state, &block);
    keccak_p(&mut state, 24);
    state
}

/// The state of the leaves' hash after the context: one block, and the last four bytes of the name.
fn leaf_state(context: &[u8]) -> [u64; 25] {
    let (mut state, mut bytes) = (labelled(LEAF), vec![2, 0x04, 0x48]);
    bytes.extend_from_slice(&name(context));
    add_bytes(&mut state, &bytes[..8 * RATE]);
    keccak_p(&mut state, 24);
    add_bytes(&mut state, &bytes[8 * RATE..]);
    state
}

/// The state of the nodes' hash after its label.
fn node_state() -> [u64; 25] {
    labelled(NODE)
}

/// The room in which four inputs are hashed.
struct Sponges {
    state: Zeroizing<Four>,
    between: Zeroizing<Four>,
    /// Words of a digest.
    words: usize,
}

impl Sponges {
    fn new(words: usize) -> Sponges {
        Sponges { state: Zeroizing::new([0; 100]), between: Zeroizing::new([0; 100]), words }
    }

    /// Hashes four strings of len words, string l from input[l * len] on, each after the state start, and writes the
    /// four digests in a row.
    fn hash(&mut self, start: &[u64; 25], input: &[u64], len: usize, out: &mut [u64]) {
        for w in 0..25 {
            for l in 0..4 {
                self.state[4 * w + l] = start[w];
            }
        }
        let mut at = 0;
        for i in 0..len {
            for l in 0..4 {
                self.state[4 * at + l] ^= input[l * len + i];
            }
            at += 1;
            if at == RATE {
                permute(&mut self.state, &mut self.between);
                at = 0;
            }
        }
        for l in 0..4 {
            self.state[4 * at + l] ^= 0x04;
            self.state[4 * (RATE - 1) + l] ^= 0x80 << 56;
        }
        permute(&mut self.state, &mut self.between);
        for l in 0..4 {
            for w in 0..self.words {
                out[l * self.words + w] = self.state[4 * w + l];
            }
        }
    }
}

/// The least counter below end whose hash with the digest, as eight bytes after it, begins with so many zero bits.
/// The label has under 32 bytes, and end is a multiple of four.
pub fn work(label: &[u8], digest: &[u8; 64], bits: u32, end: u32) -> Option<u32> {
    let mut start = labelled(label);
    add_bytes(&mut start, digest);
    let (mut four, mut input, mut out) = (Sponges::new(1), [0u64; 36], [0u64; 4]);
    let (mut first, mut found) = (0, None);
    while first < end && found.is_none() {
        for l in 0..4 {
            input[9 * l + 8] = first as u64 + l as u64;
        }
        four.hash(&start, &input, 9, &mut out);
        found = least(&out, bits, first);
        first += 4;
    }
    found
}

/// The first of four counters from first on whose word begins with so many zero bits.
fn least(out: &[u64; 4], bits: u32, first: u32) -> Option<u32> {
    let mut found = None;
    for l in 0..4 {
        if found.is_none() && out[l] & ((1 << bits) - 1) == 0 {
            found = Some(first + l as u32);
        }
    }
    found
}

/// The transform of size 64 on the rows of x, each of width values, by decimation in frequency: row i ends with the
/// values at the power of the root whose exponent is i with its six bits reversed.
fn transform(x: &mut [Fp], width: usize, powers: &[Fp]) {
    let mut half = COSET / 2;
    while half >= 1 {
        for part in 0..COSET / 2 / half {
            for k in 0..half {
                let w = powers[k * (COSET / 2 / half)];
                butterflies(&mut x[(2 * half * part + k) * width..], half * width, width, w);
            }
        }
        half /= 2;
    }
}

/// One step on the first row of x and the row at this distance.
fn butterflies(x: &mut [Fp], apart: usize, width: usize, w: Fp) {
    let (low, high) = x.split_at_mut(apart);
    for i in 0..width {
        let (u, v) = (low[i], high[i]);
        low[i] = u + v;
        high[i] = (u - v) * w;
    }
}

/// The first powers of a root of the order of a coset.
fn powers() -> Vec<Fp> {
    let (mut out, mut power, root) = (Vec::with_capacity(COSET / 2), Fp::ONE, Fp::root_of_unity(COSET));
    for _ in 0..COSET / 2 {
        out.push(power);
        power *= root;
    }
    out
}

/// The coefficients of the polynomials on the coset of this shift, by rows. On a coset the powers of the root repeat
/// after 64 steps.
fn fold(x: &mut [Fp], polys: &[Vec<Fp>], len: usize, shift: Fp) {
    let (width, mut power) = (polys.len(), Fp::ONE);
    for e in 0..COSET {
        for i in 0..width {
            x[e * width + i] = if e < polys[i].len() { polys[i][e] * power } else { Fp::ZERO };
        }
        power *= shift;
    }
    for e in COSET..len {
        for i in 0..width {
            x[e % COSET * width + i] += polys[i][e] * power;
        }
        power *= shift;
    }
}

/// The inputs of the leaves of coset j. The even powers of the root lie under node j of the cap, and the odd ones
/// under node j + cosets.
fn lay(words: &mut [u64], x: &[Fp], width: usize, j: usize, cosets: usize) {
    for r in 0..COSET {
        let e = (r as u8).reverse_bits() as usize >> 2;
        let place = COSET / 2 * (e % 2) + e / 2;
        let position = (j + cosets * (e % 2)) * COSET / 2 + e / 2;
        words[place * (width + 1)] = (position as u64) << 32;
        for i in 0..width {
            words[place * (width + 1) + 1 + i] = x[r * width + i].to_u64();
        }
    }
}

/// The digests of the leaves of a coset.
fn plant(four: &mut Sponges, leaf: &[u64; 25], words: &[u64], len: usize, level: &mut Level, size: usize) {
    for g in 0..COSET / 4 {
        four.hash(leaf, &words[4 * g * len..], len, &mut level[4 * g * size..]);
    }
}

/// The two nodes over the leaves of a coset, in the first words of level. The last level has two nodes, and two lanes
/// hash what lies past them.
fn climb(four: &mut Sponges, node: &[u64; 25], level: &mut Level, up: &mut Level, size: usize) {
    let mut count = COSET / 2;
    while count >= 2 {
        for g in 0..count.div_ceil(4) {
            four.hash(node, &level[8 * g * size..], 2 * size, &mut up[4 * g * size..]);
        }
        *level = *up;
        count /= 2;
    }
}

/// The digest with these words, and zeros after them.
fn digest(words: &[u64]) -> Digest {
    let mut out = [0u8; 64];
    for w in 0..words.len() {
        out[8 * w..8 * w + 8].copy_from_slice(&words[w].to_le_bytes());
    }
    out
}

/// The room in which one coset is hashed.
struct Room {
    four: Sponges,
    x: Zeroizing<Vec<Fp>>,
    words: Zeroizing<Vec<u64>>,
    level: Level,
    up: Level,
    /// The states after the labels of leaves and nodes, and the powers of the root.
    leaf: [u64; 25],
    node: [u64; 25],
    powers: Vec<Fp>,
}

impl Room {
    /// The nodes j and j + cosets of the cap, over the coset of this shift.
    fn nodes(&mut self, polys: &[Vec<Fp>], len: usize, j: usize, cosets: usize, shift: Fp) -> [Digest; 2] {
        let (width, size) = (polys.len(), self.four.words);
        fold(&mut self.x, polys, len, shift);
        transform(&mut self.x, width, &self.powers);
        lay(&mut self.words, &self.x, width, j, cosets);
        plant(&mut self.four, &self.leaf, &self.words, width + 1, &mut self.level, size);
        climb(&mut self.four, &self.node, &mut self.level, &mut self.up, size);
        [digest(&self.level[..size]), digest(&self.level[size..2 * size])]
    }
}

/// The nodes at height 5 of the tree over the values of these polynomials, which have the length of the degree test.
pub fn cap(p: &Params, context: &[u8], polys: &[Vec<Fp>]) -> Vec<Digest> {
    let (width, cosets) = (polys.len(), 1 << (p.log_leaves - pcs::CAP - 1));
    let mut room = Room {
        four: Sponges::new(p.digest / 8),
        x: Zeroizing::new(vec![Fp::ZERO; COSET * width]),
        words: Zeroizing::new(vec![0u64; COSET * (width + 1)]),
        level: [0u64; COSET * MOST],
        up: [0u64; COSET * MOST],
        leaf: leaf_state(context),
        node: node_state(),
        powers: powers(),
    };
    let (mut out, mut shift) = (vec![[0u8; 64]; 2 * cosets], pcs::domain_shift());
    let step = Fp::root_of_unity(1 << p.log_leaves);
    for j in 0..cosets {
        let two = room.nodes(polys, p.test_length(), j, cosets, shift);
        (out[j], out[j + cosets]) = (two[0], two[1]);
        shift *= step;
    }
    out
}
#[test]
fn the_first_of_four_counters_is_taken() {
    assert_eq!([least(&[1, 4, 8, 3], 2, 8), least(&[1, 2, 3, 5], 2, 8)], [Some(9), None]);
}
