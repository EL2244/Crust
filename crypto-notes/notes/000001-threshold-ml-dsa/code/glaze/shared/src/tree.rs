//! The tree over the leaves of one signer's block. Each node names its pool, block, owner and place.
use crate::hash;
use crate::hash::Digest;

/// The depth of a tree over n leaves.
pub fn depth(n: usize) -> usize {
    let mut d = 0;
    while (1usize << d) < n {
        d += 1;
    }
    d
}

/// The node at a place of a tree with this name. The root has place 1, and place p has the children 2p and 2p + 1.
fn node(name: &[u8], place: usize, left: &Digest, right: &Digest) -> Digest {
    hash::digest("pingo/node", &[name, &(place as u32).to_le_bytes(), left, right])
}

/// All nodes by place. Places past the last leaf hold zeros.
pub fn build(name: &[u8], leaves: &[Digest]) -> Vec<Digest> {
    let width = 1 << depth(leaves.len());
    let mut out = vec![[0u8; 64]; 2 * width];
    out[width..width + leaves.len()].copy_from_slice(leaves);
    for p in (1..width).rev() {
        out[p] = node(name, p, &out[2 * p], &out[2 * p + 1]);
    }
    out
}

/// The siblings on the way from leaf k to the root.
pub fn path(nodes: &[Digest], k: usize) -> Vec<Digest> {
    let mut out = Vec::new();
    let mut at = nodes.len() / 2 + k;
    while at > 1 {
        out.push(nodes[at ^ 1]);
        at /= 2;
    }
    out
}

/// The root that leaf k and its path give. k must lie below 2 to the length of the path.
pub fn root(name: &[u8], leaf: &Digest, k: usize, path: &[Digest]) -> Digest {
    let mut at: usize = (1 << path.len()) + k;
    let mut h = *leaf;
    for i in 0..path.len() {
        h = if at.is_multiple_of(2) {
            node(name, at / 2, &h, &path[i])
        } else {
            node(name, at / 2, &path[i], &h)
        };
        at /= 2;
    }
    h
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paths_lead_to_the_root_from_their_own_place_alone() {
        for n in [1, 2, 5, 8, 10] {
            let leaves: Vec<Digest> = (0..n as u8).map(|i| [i + 1; 64]).collect();
            let nodes = build(b"a", &leaves);
            for k in 0..n {
                let p = path(&nodes, k);
                assert_eq!((p.len(), root(b"a", &leaves[k], k, &p)), (depth(n), nodes[1]));
                if n > 1 {
                    assert_ne!(root(b"b", &leaves[k], k, &p), nodes[1]);
                    assert_ne!(root(b"a", &leaves[k], k ^ 1, &p), nodes[1]);
                }
            }
        }
    }
}
