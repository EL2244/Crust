//! Hashes: the transcript of the Fiat-Shamir transform, the hashes of leaves and nodes, and Merkle trees. All are
//! cSHAKE256 under labels of the form "glaze-proof/purpose"; a digest holds at least twice the bits of security.

use crate::field::{BITS, Fp, P};
use mldsa::keccak::{Stream, Xof};

/// A digest; its first bytes are used, as many as the parameter set says, and the rest are zero.
pub type Digest = [u8; 64];

/// A labelled hash whose label block is absorbed once.
#[derive(Clone)]
pub struct Hasher {
    base: Xof,
    /// Bytes of a digest.
    pub out: usize,
}

impl Hasher {
    /// The hash under a label, with digests of out bytes.
    pub fn new(label: &[u8], out: usize) -> Hasher {
        Hasher { base: Xof::labelled(label), out }
    }

    /// The hash under a label, with a context string taken in once, so that digests of different contexts differ.
    pub fn with_context(label: &[u8], context: &[u8], out: usize) -> Hasher {
        let mut base = Xof::labelled(label);
        base.absorb_string(context);
        Hasher { base, out }
    }

    /// A sponge that has taken the label.
    pub fn start(&self) -> Xof {
        self.base.clone()
    }

    /// The digest of what a sponge has taken.
    pub fn end(&self, x: Xof) -> Digest {
        let mut d = [0u8; 64];
        x.finish().squeeze(&mut d[..self.out]);
        d
    }

    /// The parent of two nodes.
    pub fn node(&self, left: &Digest, right: &Digest) -> Digest {
        let mut x = self.start();
        x.absorb(&left[..self.out]);
        x.absorb(&right[..self.out]);
        self.end(x)
    }
}

/// Takes in field elements, eight bytes each.
pub fn absorb_elements(x: &mut Xof, v: &[Fp]) {
    for i in 0..v.len() {
        x.absorb(&v[i].to_bytes());
    }
}

/// The running hash of a proof: each message is absorbed in turn, and each challenge is drawn from all before it.
#[derive(Clone)]
pub struct Transcript {
    x: Xof,
}

impl Transcript {
    /// A transcript under a label.
    pub fn new(label: &[u8]) -> Transcript {
        Transcript { x: Xof::labelled(label) }
    }

    /// Takes in a message under a tag.
    pub fn absorb(&mut self, tag: &[u8], data: &[u8]) {
        self.x.absorb_string(tag);
        self.x.absorb_string(data);
    }

    /// Takes in field elements under a tag.
    pub fn absorb_fps(&mut self, tag: &[u8], v: &[Fp]) {
        self.x.absorb_string(tag);
        self.x.absorb_number(v.len() as u64);
        absorb_elements(&mut self.x, v);
    }

    /// Takes in a number under a tag.
    pub fn absorb_number(&mut self, tag: &[u8], n: u64) {
        self.x.absorb_string(tag);
        self.x.absorb_number(n);
    }

    /// A stream of challenges under a tag, from all that has been absorbed.
    pub fn stream(&self, tag: &[u8]) -> Stream {
        let mut x = self.x.clone();
        x.absorb_string(b"challenge");
        x.absorb_string(tag);
        x.finish()
    }
}

/// A uniform field element from a stream, by rejection of 44-bit values at or above P. The value kept does not depend
/// on the number of tries, which is opened.
pub fn sample_fp(s: &mut Stream) -> Fp {
    loop {
        let mut b = [0u8; 8];
        s.squeeze(&mut b[..6]);
        let v = u64::from_le_bytes(b) & ((1u64 << BITS) - 1);
        if ct::open(v < P) {
            return Fp::new(v);
        }
    }
}

/// n uniform field elements from a stream.
pub fn sample_fps(s: &mut Stream, n: usize) -> Vec<Fp> {
    let mut v = Vec::with_capacity(n);
    for _ in 0..n {
        v.push(sample_fp(s));
    }
    v
}

/// Rows of n uniform field elements from a stream.
pub fn sample_rows(s: &mut Stream, rows: usize, n: usize) -> Vec<Vec<Fp>> {
    let mut v = Vec::with_capacity(rows);
    for _ in 0..rows {
        v.push(sample_fps(s, n));
    }
    v
}

/// A uniform number below n, for n a power of two up to 2^32.
pub fn sample_index(s: &mut Stream, n: usize) -> usize {
    let mut b = [0u8; 4];
    s.squeeze(&mut b);
    (u32::from_le_bytes(b) as usize) & (n - 1)
}

/// A Merkle tree over a power-of-two number of leaves. Its nodes are wiped when it is dropped.
pub struct Tree {
    /// Level 0 holds the leaves and the last level the root.
    levels: Vec<Vec<Digest>>,
}

#[cfg(not(lean))]
impl Drop for Tree {
    fn drop(&mut self) {
        for level in &mut self.levels {
            wipe(level);
        }
    }
}

/// Overwrites a list of digests and the unused room behind it.
#[cfg(not(lean))]
pub(crate) fn wipe(list: &mut Vec<Digest>) {
    use zeroize::Zeroize;
    list.as_flattened_mut().zeroize();
    list.spare_capacity_mut().zeroize();
}

/// The level above.
fn above(below: &[Digest], h: &Hasher) -> Vec<Digest> {
    let mut up = Vec::with_capacity(below.len() / 2);
    for i in 0..below.len() / 2 {
        up.push(h.node(&below[2 * i], &below[2 * i + 1]));
    }
    up
}

impl Tree {
    /// Builds the tree.
    pub fn build(leaves: Vec<Digest>, h: &Hasher) -> Tree {
        assert!(leaves.len().is_power_of_two());
        let (mut levels, mut level) = (Vec::new(), leaves);
        while level.len() > 1 {
            let up = above(&level, h);
            levels.push(level);
            level = up;
        }
        levels.push(level);
        Tree { levels }
    }

    /// The root.
    pub fn root(&self) -> Digest {
        self.levels[self.levels.len() - 1][0]
    }

    /// The nodes at a height: the leaves at 0.
    pub fn level(&self, height: usize) -> &[Digest] {
        &self.levels[height]
    }

    /// The nodes that a verifier needs to rebuild the root from the leaves at sorted, distinct positions, in the
    /// order in which root_from takes them.
    pub fn open(&self, positions: &[usize]) -> Vec<Digest> {
        let wanted = wanted(positions, (self.levels.len() - 1) as u32);
        let mut out = Vec::with_capacity(wanted.len());
        for n in 0..wanted.len() {
            out.push(self.levels[wanted[n].0][wanted[n].1]);
        }
        out
    }
}

/// Appends the siblings that a level's list does not hold, each with the height.
fn add_missing(places: &[usize], height: usize, out: &mut Vec<(usize, usize)>) {
    let mut i = 0;
    while i < places.len() {
        if siblings(places, i) {
            i += 2;
        } else {
            out.push((height, places[i] ^ 1));
            i += 1;
        }
    }
}

/// The height and index of each node that opens sorted, distinct positions of a tree of 2^log_n leaves, in the order in
/// which root_from takes them.
pub fn wanted(positions: &[usize], log_n: u32) -> Vec<(usize, usize)> {
    let (mut places, mut out) = (positions.to_vec(), Vec::new());
    for height in 0..log_n as usize {
        add_missing(&places, height, &mut out);
        places = parents(&places);
    }
    out
}

/// Whether the positions rise and lie below 2^log_n.
fn rising(positions: &[usize], log_n: u32) -> bool {
    let mut ok = true;
    for i in 0..positions.len() {
        ok &= positions[i] >> log_n == 0 && (i == 0 || positions[i] > positions[i - 1]);
    }
    ok
}

/// Whether the places i and i + 1 of a level's list hold two children of one node.
fn siblings(places: &[usize], i: usize) -> bool {
    places[i].is_multiple_of(2) && i + 1 < places.len() && places[i + 1] == places[i] + 1
}

/// The places one level up.
fn parents(places: &[usize]) -> Vec<usize> {
    let mut next = Vec::with_capacity(places.len());
    let mut i = 0;
    while i < places.len() {
        next.push(places[i] >> 1);
        i += if siblings(places, i) { 2 } else { 1 };
    }
    next
}

/// The parent of the node d at a place and of its sibling s.
fn joined(place: usize, d: &Digest, s: &Digest, h: &Hasher) -> Digest {
    if place.is_multiple_of(2) { h.node(d, s) } else { h.node(s, d) }
}

/// The digests one level up, with the count of nodes taken so far. A count above the number of nodes says that they
/// ran out.
fn climb(
    places: &[usize],
    known: &[Digest],
    nodes: &[Digest],
    from: usize,
    h: &Hasher,
) -> (Vec<Digest>, usize) {
    let mut next = Vec::with_capacity(places.len());
    let mut taken = from;
    let mut i = 0;
    while i < places.len() {
        if siblings(places, i) {
            next.push(h.node(&known[i], &known[i + 1]));
            i += 2;
        } else {
            let s = if taken < nodes.len() { nodes[taken] } else { [0u8; 64] };
            next.push(joined(places[i], &known[i], &s, h));
            taken += 1;
            i += 1;
        }
    }
    (next, taken)
}

/// The root that the leaves at sorted, distinct positions and the given nodes lead to, or None if the nodes are
/// too few or too many.
pub fn root_from(
    positions: &[usize],
    leaves: &[Digest],
    nodes: &[Digest],
    log_n: u32,
    h: &Hasher,
) -> Option<Digest> {
    if positions.is_empty() || positions.len() != leaves.len() || !rising(positions, log_n) {
        return None;
    }
    let mut places = positions.to_vec();
    let mut known = leaves.to_vec();
    let mut taken = 0;
    for _ in 0..log_n {
        (known, taken) = climb(&places, &known, nodes, taken, h);
        places = parents(&places);
    }
    if taken != nodes.len() || known.len() != 1 {
        return None;
    }
    Some(known[0])
}

/// The places of a level whose sibling is not in the list.
fn alone(places: &[usize]) -> usize {
    let mut count = 0;
    let mut i = 0;
    while i < places.len() {
        if siblings(places, i) {
            i += 2;
        } else {
            count += 1;
            i += 1;
        }
    }
    count
}

/// The number of nodes that open returns for these sorted, distinct positions.
pub fn nodes_needed(positions: &[usize], log_n: u32) -> usize {
    let mut places = positions.to_vec();
    let mut count = 0;
    for _ in 0..log_n {
        count += alone(&places);
        places = parents(&places);
    }
    count
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn openings_lead_to_the_root() {
        let h = Hasher::new(b"glaze-proof/test", 48);
        let leaves: Vec<Digest> = (0..64u8)
            .map(|i| {
                let mut d = [0u8; 64];
                d[0] = i;
                d
            })
            .collect();
        let t = Tree::build(leaves.clone(), &h);
        let pos = [0usize, 1, 5, 17, 62, 63];
        let nodes = t.open(&pos);
        assert_eq!(nodes.len(), nodes_needed(&pos, 6));
        let ls: Vec<Digest> = pos.iter().map(|&p| leaves[p]).collect();
        assert_eq!(root_from(&pos, &ls, &nodes, 6, &h), Some(t.root()));
        let mut bad = ls.clone();
        bad[2][3] ^= 1;
        assert_ne!(root_from(&pos, &bad, &nodes, 6, &h), Some(t.root()));
        assert_eq!(root_from(&pos, &ls, &nodes[1..], 6, &h), None);
    }
}
