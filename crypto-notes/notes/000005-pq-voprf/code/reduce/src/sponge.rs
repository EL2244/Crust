//! The simulator that answers calls of Keccak-f and of its inverse from a random oracle for SHAKE256.

use crate::trie::{get, set, Trie};
use alloc::vec::Vec;
use sylvanite_core::pack::words_to_bytes;

pub type State = [u64; 25];

/// A state reached from zero: the blocks absorbed, as words, and the state.
pub struct Node {
    pub path: Vec<u64>,
    pub at: State,
}

/// The pairs of input and output by either side, and the nodes of fewer than limit words by their last 8 lanes.
pub struct Sim {
    pub fwd: Trie<State>,
    pub inv: Trie<State>,
    pub nodes: Trie<Node>,
    pub limit: usize,
}

pub enum Plan {
    Known(State),
    /// The answer is uniform.
    Loose,
    /// The input extends a path. If the new path is a padded message, its hash starts the answer.
    Extend(Vec<u64>, Option<Vec<u8>>),
}

fn key(w: &[u64]) -> Vec<u8> {
    let mut k = Vec::new();
    words_to_bytes(w, &mut k);
    k
}

fn grow(s: Sim, path: Vec<u64>, y: &State) -> Sim {
    if path.len() < s.limit {
        Sim { fwd: s.fwd, inv: s.inv, nodes: set(s.nodes, key(&y[17..25]), Node { path, at: *y }), limit: s.limit }
    } else {
        s
    }
}

/// Extends paths of fewer than depth blocks.
pub fn start(depth: usize) -> Sim {
    grow(Sim { fwd: Trie::Empty, inv: Trie::Empty, nodes: Trie::Empty, limit: 17 * depth }, Vec::new(), &[0; 25])
}

/// The message whose padded form is b, a nonempty string of whole blocks.
fn unpad(b: &[u8]) -> Option<Vec<u8>> {
    let n = b.len();
    let mut j = n - 1;
    let mut ok = b[j] == 0x9f;
    if b[j] == 0x80 {
        j -= 1;
        while j > n - 136 && b[j] == 0 {
            j -= 1;
        }
        ok = b[j] == 0x1f;
    }
    if ok {
        let mut m = Vec::new();
        m.extend_from_slice(&b[0..j]);
        Some(m)
    } else {
        None
    }
}

fn longer(n: &Node, x: &State) -> Vec<u64> {
    let mut p = Vec::new();
    p.extend_from_slice(&n.path);
    let mut i = 0;
    while i < 17 {
        p.push(n.at[i] ^ x[i]);
        i += 1;
    }
    p
}

/// How to answer a call of the permutation on x.
pub fn probe(s: &Sim, x: &State) -> Plan {
    match get(&s.fwd, &key(x)) {
        Some(y) => Plan::Known(*y),
        None => match get(&s.nodes, &key(&x[17..25])) {
            None => Plan::Loose,
            Some(n) => {
                let p = longer(n, x);
                let m = unpad(&key(&p));
                Plan::Extend(p, m)
            }
        },
    }
}

/// The recorded input with output y.
pub fn back(s: &Sim, y: &State) -> Option<State> {
    match get(&s.inv, &key(y)) {
        Some(x) => Some(*x),
        None => None,
    }
}

pub fn record(s: Sim, x: &State, y: &State) -> Sim {
    Sim { fwd: set(s.fwd, key(x), *y), inv: set(s.inv, key(y), *x), nodes: s.nodes, limit: s.limit }
}

/// Records the pair and the node that it reaches.
pub fn extend(s: Sim, x: &State, y: &State, path: Vec<u64>) -> Sim {
    grow(record(s, x, y), path, y)
}
