//! A map from byte strings. An operation on a key of n bytes passes at most 9 n + 1 branches.

use alloc::boxed::Box;
use alloc::vec::Vec;

pub enum Trie<V> {
    Empty,
    Leaf(Vec<u8>, V),
    Branch(Box<Trie<V>>, Box<Trie<V>>),
}

/// The way down, innermost step first: the side taken and the other subtree.
pub enum Path<V> {
    Top,
    Step(bool, Box<Trie<V>>, Box<Path<V>>),
}

/// Bit r of byte j, where bit 0 says that the byte exists.
fn bit(k: &[u8], j: usize, r: u32) -> bool {
    if j >= k.len() {
        false
    } else if r == 0 {
        true
    } else {
        (k[j] >> (r - 1)) & 1 == 1
    }
}

fn next(j: usize, r: u32) -> (usize, u32) {
    if r == 8 { (j + 1, 0) } else { (j, r + 1) }
}

pub fn same(a: &[u8], b: &[u8]) -> bool {
    let mut ok = a.len() == b.len();
    let mut i = 0;
    while ok && i < a.len() {
        ok = a[i] == b[i];
        i += 1;
    }
    ok
}

fn descend<'a, V>(t: &'a Trie<V>, k: &[u8]) -> &'a Trie<V> {
    let mut cur = t;
    let mut j = 0;
    let mut r = 0;
    let mut go = true;
    while go {
        match cur {
            Trie::Branch(lo, hi) => {
                if bit(k, j, r) {
                    cur = hi;
                } else {
                    cur = lo;
                }
                go = j < k.len();
                (j, r) = next(j, r);
            }
            _ => go = false,
        }
    }
    cur
}

pub fn get<'a, V>(t: &'a Trie<V>, k: &[u8]) -> Option<&'a V> {
    match descend(t, k) {
        Trie::Leaf(x, v) => {
            if same(k, x) { Some(v) } else { None }
        }
        _ => None,
    }
}

fn open<V>(t: Trie<V>, k: &[u8]) -> (Trie<V>, Path<V>, usize, u32) {
    let mut cur = t;
    let mut path = Path::Top;
    let mut j = 0;
    let mut r = 0;
    let mut go = true;
    while go {
        match cur {
            Trie::Branch(lo, hi) => {
                if bit(k, j, r) {
                    path = Path::Step(true, lo, Box::new(path));
                    cur = *hi;
                } else {
                    path = Path::Step(false, hi, Box::new(path));
                    cur = *lo;
                }
                go = j < k.len();
                (j, r) = next(j, r);
            }
            Trie::Leaf(x, v) => {
                cur = Trie::Leaf(x, v);
                go = false;
            }
            Trie::Empty => {
                cur = Trie::Empty;
                go = false;
            }
        }
    }
    (cur, path, j, r)
}

/// Extends the path along the bits that k and x share.
fn share<V>(p: Path<V>, k: &[u8], x: &[u8], j0: usize, r0: u32) -> (Path<V>, bool) {
    let mut path = p;
    let mut j = j0;
    let mut r = r0;
    while j < k.len() && bit(k, j, r) == bit(x, j, r) {
        path = Path::Step(bit(k, j, r), Box::new(Trie::Empty), Box::new(path));
        (j, r) = next(j, r);
    }
    (path, bit(k, j, r))
}

fn close<V>(t: Trie<V>, p: Path<V>) -> Trie<V> {
    let mut cur = t;
    let mut path = p;
    let mut go = true;
    while go {
        match path {
            Path::Step(b, other, up) => {
                if b {
                    cur = Trie::Branch(other, Box::new(cur));
                } else {
                    cur = Trie::Branch(Box::new(cur), other);
                }
                path = *up;
            }
            Path::Top => {
                path = Path::Top;
                go = false;
            }
        }
    }
    cur
}

/// Sets the value of k.
pub fn set<V>(t: Trie<V>, k: Vec<u8>, v: V) -> Trie<V> {
    let (cur, path, j, r) = open(t, &k);
    match cur {
        Trie::Leaf(x, w) => {
            if same(&k, &x) {
                close(Trie::Leaf(k, v), path)
            } else {
                let (p, b) = share(path, &k, &x, j, r);
                let old = Box::new(Trie::Leaf(x, w));
                let new = Box::new(Trie::Leaf(k, v));
                if b { close(Trie::Branch(old, new), p) } else { close(Trie::Branch(new, old), p) }
            }
        }
        _ => close(Trie::Leaf(k, v), path),
    }
}
