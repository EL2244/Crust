//! A Merkle tree of 64-byte digests, for the one root that a party sends over all the commitments of its pool.
use mldsa::keccak::Xof;

/// A digest.
pub type Digest = [u8; 64];

fn node(a: &Digest, b: &Digest) -> Digest {
    Xof::labelled(b"glaze/tree").with(a).with(b).digest64()
}

/// The levels of a tree, from the leaves (padded with zeros to a power of two) to the root.
pub struct Tree {
    levels: Vec<Vec<Digest>>,
}

impl Tree {
    /// Builds the tree over the leaves.
    pub fn new(leaves: &[Digest]) -> Tree {
        let mut width = 1;
        while width < leaves.len() {
            width *= 2;
        }
        let mut level = leaves.to_vec();
        level.resize(width, [0u8; 64]);
        let mut levels = vec![level];
        while levels[levels.len() - 1].len() > 1 {
            let last = &levels[levels.len() - 1];
            let mut next = Vec::with_capacity(last.len() / 2);
            for i in 0..last.len() / 2 {
                next.push(node(&last[2 * i], &last[2 * i + 1]));
            }
            levels.push(next);
        }
        Tree { levels }
    }

    /// The root.
    pub fn root(&self) -> Digest {
        self.levels[self.levels.len() - 1][0]
    }

    /// The siblings on the way from leaf i to the root.
    pub fn path(&self, i: usize) -> Vec<Digest> {
        let mut out = Vec::with_capacity(self.levels.len() - 1);
        let mut at = i;
        for l in 0..self.levels.len() - 1 {
            out.push(self.levels[l][at ^ 1]);
            at /= 2;
        }
        out
    }
}

/// Whether a leaf at place i with its siblings leads to the root.
pub fn check(root: &Digest, leaf: &Digest, i: usize, path: &[Digest]) -> bool {
    let mut at = i;
    let mut h = *leaf;
    for s in path {
        h = if at.is_multiple_of(2) { node(&h, s) } else { node(s, &h) };
        at /= 2;
    }
    at == 0 && h == *root
}

/// The depth of a tree over n leaves.
pub fn depth(n: usize) -> usize {
    let mut d = 0;
    while (1usize << d) < n {
        d += 1;
    }
    d
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paths_check_and_fail() {
        let leaves: Vec<Digest> = (0..11u8).map(|i| [i; 64]).collect();
        let t = Tree::new(&leaves);
        for i in 0..11 {
            assert!(check(&t.root(), &leaves[i], i, &t.path(i)));
            assert!(!check(&t.root(), &leaves[(i + 1) % 11], i, &t.path(i)));
        }
        assert_eq!(t.path(3).len(), depth(11));
    }
}
