//! The strings that signers form. The coordinator forms none of them. Trees of leaves, nodes and the toss
//! are those of the joined form. Contents, statements, views and labels have labels of their own.
use crate::relation::{Pre, Short};
use glaze::draw::Draw;
use glaze::latent::Fixed;
use glaze::params::P;
use glaze_joined::wire::{Digest, digest, put_fps};
use glaze_proof::Fp;
use mldsa::keccak::Xof;

/// A working copy that is wiped when it is dropped.
#[cfg(not(lean))]
macro_rules! held {
    ($value:expr) => {
        zeroize::Zeroizing::new($value)
    };
}

/// The translation to Lean reads the value alone.
#[cfg(lean)]
macro_rules! held {
    ($value:expr) => {
        $value
    };
}

/// Digests in a working copy, which is wiped when it is dropped.
#[cfg(not(lean))]
pub type Shorts = zeroize::Zeroizing<Vec<Short>>;

/// The translation to Lean reads the list alone.
#[cfg(lean)]
pub type Shorts = Vec<Short>;

/// Moves the digests to a list with room for n, since a list that grows leaves copies behind.
#[cfg(not(lean))]
fn make_room(x: &mut Shorts, n: usize) {
    let mut wide = held!(Vec::with_capacity(n));
    wide.extend_from_slice(x);
    *x = wide;
}

/// Bytes of a root, a node, a half and a string m.
pub const SHORT: usize = 48;
/// Bytes of a secret of a toss.
pub const SECRET: usize = 32;

/// The direction and indices of attempt k of the pool, from its block's seed.
pub fn fixed(context: &[u8], seed: &[u8; 32], k: usize) -> Fixed {
    glaze::latent::fix(&mut Draw::new("glaze-joined/fix", &[context, seed, &(k as u64).to_le_bytes()]))
}

/// What the leaf of an attempt holds.
pub fn pre(f: &Fixed, e: Fp, mu: &[Fp; 4]) -> Pre {
    let mut a = [0i32; 257];
    for t in 0..257 {
        a[t] = f.a[t] as i32;
    }
    Pre { a, j: [f.j as u8, f.j2 as u8], e, mu: *mu }
}

fn pair(label: &[u8], context: &[u8], left: &Short, right: &Short) -> Short {
    let (mut x, mut out) = (Xof::labelled(label), [0u8; 64]);
    x.absorb_string(context);
    x.absorb(&left[..SHORT]);
    x.absorb(&right[..SHORT]);
    x.finish().squeeze(&mut out[..SHORT]);
    out
}

fn parent(context: &[u8], left: &Short, right: &Short) -> Short {
    pair(b"glaze-joined/leaf-tree", context, left, right)
}

/// The digests of 48 bytes that fill b.
pub fn shorts(b: &[u8]) -> Shorts {
    let mut out = held!(vec![[0u8; 64]; b.len() / SHORT]);
    for i in 0..out.len() {
        out[i][..SHORT].copy_from_slice(&b[i * SHORT..(i + 1) * SHORT]);
    }
    out
}

/// The digests in a row.
pub fn packed(digests: &[Short]) -> Vec<u8> {
    let mut out = Vec::with_capacity(SHORT * digests.len());
    for i in 0..digests.len() {
        out.extend_from_slice(&digests[i][..SHORT]);
    }
    out
}

/// The depth of a tree over n leaves.
pub fn depth(n: usize) -> usize {
    glaze::tree::depth(n)
}

/// The root of the tree over a block's leaves, filled with zero digests, and the siblings on the way from leaf i.
pub fn root_and_path(context: &[u8], leaves: &[Short], i: usize) -> (Short, Shorts) {
    let mut level = held!(leaves.to_vec());
    #[cfg(not(lean))]
    make_room(&mut level, 1 << depth(leaves.len()));
    level.resize(1 << depth(leaves.len()), [0u8; 64]);
    let (mut path, mut at) = (held!(Vec::new()), i);
    #[cfg(not(lean))]
    make_room(&mut path, depth(leaves.len()));
    while level.len() > 1 {
        path.push(level[at ^ 1]);
        let mut next = held!(Vec::with_capacity(level.len() / 2));
        for j in 0..level.len() / 2 {
            next.push(parent(context, &level[2 * j], &level[2 * j + 1]));
        }
        level = next;
        at /= 2;
    }
    (level[0], path)
}

/// The root that a leaf at place i leads to with these siblings.
pub fn climb(context: &[u8], leaf: &Short, i: usize, path: &[Short]) -> Short {
    let (mut h, mut at) = (*leaf, i);
    for j in 0..path.len() {
        h = if at % 2 == 0 { parent(context, &h, &path[j]) } else { parent(context, &path[j], &h) };
        at /= 2;
    }
    h
}

/// The node of a plain block.
pub fn node(context: &[u8], block: &Short, root: &Short) -> Short {
    pair(b"glaze-joined/block", context, block, root)
}

/// The places of the T - 1 members before this place in the cyclic order, nearest first.
pub fn verified(place: usize, size: usize, t: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(t - 1);
    for step in 1..t {
        out.push((place + size - step) % size);
    }
    out
}

/// The commitment to a secret of Toss.
pub fn toss_commit(sid: &Digest, party: usize, secret: &[u8]) -> Digest {
    digest("glaze-joined/toss-commit", &[sid, &(party as u16).to_le_bytes(), secret])
}

/// The toss seed, from the key's name, the steering name, the digest after List and all secrets.
pub fn toss_seed(key: &Digest, name: &[u8], after: &Digest, secrets: &[u8]) -> Digest {
    digest("glaze-joined/toss", &[key, name, after, secrets])
}

/// lambda' of an attempt of the pool.
pub fn lambda(toss: &Digest, attempt: usize) -> [Fp; 4] {
    let mut d = Draw::new("glaze-lasting/link", &[toss, &(attempt as u32).to_le_bytes()]);
    let mut out = [Fp::ZERO; 4];
    for j in 0..4 {
        out[j] = Fp::new(d.below(P));
    }
    out
}

/// The content of a block.
pub fn content(sid: &Digest, toss: &Digest, b: usize, set: &[usize], mu: &Digest, bound: &Digest) -> Digest {
    let mut numbers = Vec::with_capacity(2 * set.len());
    for i in 0..set.len() {
        numbers.extend_from_slice(&(set[i] as u16).to_le_bytes());
    }
    digest("glaze-lasting/content", &[sid, toss, &(b as u32).to_le_bytes(), &numbers, mu, bound])
}

/// V1.
pub fn first_view(content: &Digest, last: &Digest, k: usize, group: usize, scores: &[Fp]) -> Digest {
    let (k, group) = ((k as u16).to_le_bytes(), (group as u16).to_le_bytes());
    digest("glaze-lasting/first-view", &[content, last, &k, &group, &put_fps(scores)])
}

/// V2, or V of the tossed form, where the strings are not empty.
pub fn second_view(first: &Digest, links: &[u8], strings: &[u8], sums: &[u8]) -> Digest {
    digest("glaze-lasting/second-view", &[first, links, strings, sums])
}

/// The digest vw of a Check on tossed lanes.
pub fn tossed_lanes(sid: &Digest, b: usize, view: &Digest, secrets: &[u8]) -> Digest {
    digest("glaze-lasting/tossed-lanes", &[sid, &(b as u32).to_le_bytes(), view, secrets])
}

/// The label of the masks on a response.
pub fn label(view: &Digest) -> Digest {
    digest("glaze-lasting/label", &[view])
}
