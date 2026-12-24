//! What List fixes for a block and the signing steps read again: the direction and indices of an attempt, the tree of
//! a block's leaves, the node of a block, and the members whose proofs a signer checks.
use crate::relation::{Pre, Short};
use glaze::draw::Draw;
use glaze::latent::Fixed;
use glaze_proof::Fp;
use mldsa::keccak::Xof;
use zeroize::Zeroize;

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

pub(crate) use held;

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

/// The direction and indices of attempt k of the pool, from its block's seed.
pub fn fixed(context: &[u8], seed: &[u8; 32], k: usize) -> Fixed {
    glaze::latent::fix(&mut Draw::new("glaze-joined/fix", &[context, seed, &(k as u64).to_le_bytes()]))
}

/// What the leaf of attempt k holds: the direction, the indices, and the shares of its quartet.
pub fn pre(f: &Fixed, e: &[Fp], mu: &[[Fp; 4]], k: usize) -> Pre {
    let mut a = [0i32; 257];
    for t in 0..257 {
        a[t] = f.a[t] as i32;
    }
    let g = k / 4;
    let four = [e[4 * g], e[4 * g + 1], e[4 * g + 2], e[4 * g + 3]];
    Pre { a, j: [f.j as u8, f.j2 as u8], e: four, mu: mu[g] }
}

/// Wipes what a leaf holds.
pub fn wipe(pre: &mut Pre) {
    pre.a.zeroize();
    pre.j.zeroize();
    pre.e.zeroize();
    pre.mu.zeroize();
}

/// The digest of size bytes under a label, on the context and two digests of this size.
fn pair(label: &[u8], size: usize, context: &[u8], left: &Short, right: &Short) -> Short {
    let (mut x, mut out) = (Xof::labelled(label), [0u8; 64]);
    x.absorb_string(context);
    x.absorb(&left[..size]);
    x.absorb(&right[..size]);
    x.finish().squeeze(&mut out[..size]);
    out
}

fn parent(size: usize, context: &[u8], left: &Short, right: &Short) -> Short {
    pair(b"glaze-joined/leaf-tree", size, context, left, right)
}

/// The digests of size bytes that fill b.
pub fn shorts(size: usize, b: &[u8]) -> Shorts {
    let mut out = held!(vec![[0u8; 64]; b.len() / size]);
    for i in 0..out.len() {
        out[i][..size].copy_from_slice(&b[i * size..(i + 1) * size]);
    }
    out
}

/// The digests in a row, at size bytes each.
pub fn packed(size: usize, digests: &[Short]) -> Vec<u8> {
    let mut out = Vec::with_capacity(size * digests.len());
    for i in 0..digests.len() {
        out.extend_from_slice(&digests[i][..size]);
    }
    out
}

/// The depth of a tree over n leaves.
pub fn depth(n: usize) -> usize {
    glaze::tree::depth(n)
}

/// The root of the tree over a block's leaves, padded with zero digests to a power of two, and the siblings on the
/// way from leaf i. A digest has size bytes.
pub fn root_and_path(size: usize, context: &[u8], leaves: &[Short], i: usize) -> (Short, Shorts) {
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
            next.push(parent(size, context, &level[2 * j], &level[2 * j + 1]));
        }
        level = next;
        at /= 2;
    }
    (level[0], path)
}

/// The root that a leaf at place i leads to with these siblings. The caller fixes their count.
pub fn climb(size: usize, context: &[u8], leaf: &Short, i: usize, path: &[Short]) -> Short {
    let (mut h, mut at) = (*leaf, i);
    for j in 0..path.len() {
        h = if at % 2 == 0 {
            parent(size, context, &h, &path[j])
        } else {
            parent(size, context, &path[j], &h)
        };
        at /= 2;
    }
    h
}

/// The node of a block, which List sends: a digest of the block's digest and the root of its leaves.
pub fn node(size: usize, context: &[u8], block: &Short, root: &Short) -> Short {
    pair(b"glaze-joined/block", size, context, block, root)
}

/// The places of the T - 1 members before this place in the cyclic order of a set of this size, nearest first.
pub fn verified(place: usize, size: usize, t: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(t - 1);
    for step in 1..t {
        out.push((place + size - step) % size);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paths_lead_to_the_root_at_their_own_place_only() {
        for (n, size) in [(1usize, 48), (2, 48), (3, 64), (9, 48), (9, 64), (17, 48)] {
            let leaves = shorts(size, &(0..n * size).map(|i| (i / size) as u8 + 1).collect::<Vec<u8>>());
            for i in 0..n {
                let (root, path) = root_and_path(size, b"c", &leaves, i);
                assert_eq!(path.len(), depth(n));
                assert_eq!(climb(size, b"c", &leaves[i], i, &path), root);
                if n > 1 {
                    assert_ne!(climb(size, b"c", &leaves[i], i ^ 1, &path), root);
                    assert_ne!(climb(size, b"d", &leaves[i], i, &path), root);
                }
            }
        }
    }

    #[test]
    fn each_member_has_an_honest_verifier_among_t_less_one() {
        // With T - 1 cheaters in a row each one meets an honest verifier; with T - 2 verifiers the first does not.
        let (size, t) = (7, 5);
        let checked = |count: usize, cheater: usize| {
            (t - 1..size).any(|v| verified(v, size, count + 1).contains(&cheater))
        };
        assert!((0..t - 1).all(|c| checked(t - 1, c)));
        assert!(!checked(t - 2, 0));
    }
}
