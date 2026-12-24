//! The extractor of the client proof. It reads an index of the adversary's hash calls.

use sylvanite_core::params::HW;
use crate::table::Block;
use crate::trie::{get, set, Trie};
use alloc::vec::Vec;
use sylvanite_core::nizk_a::ParamsA;
use sylvanite_core::nizk_decs::{dtag, point_powers, Decs};
use sylvanite_core::nizk_vec::{column, dots, lincomb, placed, same, vscale, vsub};
use sylvanite_core::pack::{bytes_to_words, packed_words, unpack, words_to_bytes};
use sylvanite_core::tags::{N_LEAF, N_NODE};
use sylvanite_core::wire::digest_at;
use sylvanite_core::xof::Digest;
use sylvanite_core::zq::Zq;

/// From tag word and digest to the two children of a node or the values of a leaf.
pub type Index = Trie<Vec<u64>>;

fn slot(tg: u64, dg: &[u64]) -> Vec<u8> {
    let mut k = Vec::new();
    words_to_bytes(&[tg], &mut k);
    words_to_bytes(dg, &mut k);
    k
}

/// The content of w if it is the input of a node or leaf hash of this proof system.
fn content(z: &Zq, d: &Decs, w: &[u64]) -> Option<Vec<u64>> {
    if w.len() == 2 * HW + 1 && w[0] >> 32 == dtag(d, N_NODE, 0) >> 32 {
        Some(w[1..2 * HW + 1].to_vec())
    } else if w.len() == 1 + packed_words(z.bits, d.nr + d.eta) && w[0] >> 32 == dtag(d, N_LEAF, 0) >> 32 {
        unpack(z.bits, d.nr + d.eta, z.q, w, 1)
    } else {
        None
    }
}

/// Enters the call b with answer v, unless an earlier call has the same tag and digest.
pub fn note(z: &Zq, d: &Decs, ix: Index, b: &[u8], v: &Block) -> Index {
    let Some(w) = bytes_to_words(b) else { return ix };
    let Some(x) = content(z, d, &w) else { return ix };
    let k = slot(w[0], &v[0..HW]);
    match get(&ix, &k) {
        Some(_) => ix,
        None => set(ix, k, x),
    }
}

/// The digests below rt by heap index, and whether the index resolves them.
pub struct Resolved {
    pub dig: Vec<Digest>,
    pub have: Vec<bool>,
}

fn children(d: &Decs, ix: &Index, have: bool, x: &Digest, i: usize) -> Option<(Digest, Digest)> {
    if !have {
        return None;
    }
    let Some(c) = get(ix, &slot(dtag(d, N_NODE, i), x)) else { return None };
    Some((digest_at(&c[0..HW]), digest_at(&c[HW..2 * HW])))
}

pub fn resolve(d: &Decs, ix: &Index, rt: &Digest) -> Resolved {
    let n = 1usize << d.logn;
    let mut dig = alloc::vec![[0u64; HW]; 2 * n];
    let mut have = alloc::vec![false; 2 * n];
    dig[1] = *rt;
    have[1] = true;
    let mut i = 1;
    while i < n {
        let x = dig[i];
        match children(d, ix, have[i], &x, i) {
            Some((a, b)) => {
                dig[2 * i] = a;
                dig[2 * i + 1] = b;
                have[2 * i] = true;
                have[2 * i + 1] = true;
            }
            None => {}
        }
        i += 1;
    }
    Resolved { dig, have }
}

/// The row values of leaf x, if it is committed and passes the degree test.
fn good(z: &Zq, d: &Decs, ix: &Index, t: &Resolved, gm: &[Vec<u64>], cm: &[Vec<u64>], x: usize) -> Option<Vec<u64>> {
    let i = (1usize << d.logn) + x;
    if !t.have[i] {
        return None;
    }
    let Some(v) = get(ix, &slot(dtag(d, N_LEAF, i), &t.dig[i])) else { return None };
    let col = &v[0..d.nr];
    let masks = vsub(z, &dots(z, cm, d.eta, &point_powers(z, d, x, d.d1)), &dots(z, gm, d.eta, col));
    if same(&masks, &v[d.nr..d.nr + d.eta]) { Some(col.to_vec()) } else { None }
}

/// The points and row values of the first d1 good leaves.
pub fn gather(z: &Zq, d: &Decs, ix: &Index, t: &Resolved, gm: &[Vec<u64>], cm: &[Vec<u64>]) -> (Vec<u64>, Vec<Vec<u64>>) {
    let mut xs = Vec::new();
    let mut cols = Vec::new();
    let mut x = 0;
    while x < 1usize << d.logn && xs.len() < d.d1 {
        match good(z, d, ix, t, gm, cm, x) {
            Some(c) => {
                xs.push(point_powers(z, d, x, 2)[1]);
                cols.push(c);
            }
            None => {}
        }
        x += 1;
    }
    (xs, cols)
}

/// The product of X - x over xs.
fn nodal(z: &Zq, xs: &[u64]) -> Vec<u64> {
    let mut p = Vec::new();
    p.push(1u64);
    let mut i = 0;
    while i < xs.len() {
        p = vsub(z, &placed(&p, 1, i + 2), &placed(&vscale(z, &p, xs[i]), 0, i + 2));
        i += 1;
    }
    p
}

/// The quotient of p by X - x.
fn divide(z: &Zq, p: &[u64], x: u64) -> Vec<u64> {
    let mut q = alloc::vec![0u64; p.len() - 1];
    let mut r = 0;
    let mut i = p.len() - 1;
    while i > 0 {
        r = z.add(p[i], z.mul(x, r));
        i -= 1;
        q[i] = r;
    }
    q
}

/// sum a[i] * x^i.
pub fn eval(z: &Zq, a: &[u64], x: u64) -> u64 {
    let w = z.tw(x);
    let mut r = 0;
    let mut i = a.len();
    while i > 0 {
        i -= 1;
        r = z.mul_lazy(w, r) + a[i];
    }
    z.reduce(r)
}

/// The Lagrange basis of xs, each padded to len coefficients.
pub fn basis(z: &Zq, xs: &[u64], len: usize) -> Vec<Vec<u64>> {
    let p = nodal(z, xs);
    let mut out = Vec::new();
    let mut j = 0;
    while j < xs.len() {
        let q = divide(z, &p, xs[j]);
        out.push(placed(&vscale(z, &q, z.inv(eval(z, &q, xs[j]))), 0, len));
        j += 1;
    }
    out
}

/// The committed table under rt, row by row, for the challenge gm and the message cm.
pub fn extract(z: &Zq, p: &ParamsA, ix: &Index, rt: &Digest, gm: &[Vec<u64>], cm: &[Vec<u64>]) -> Vec<u64> {
    let d = &p.decs;
    let (xs, cols) = gather(z, d, ix, &resolve(d, ix, rt), gm, cm);
    let bs = basis(z, &xs, d.d1);
    let mut out = Vec::new();
    let mut i = 0;
    while i < p.m {
        out.extend_from_slice(&lincomb(z, &column(&cols, i), &bs, p.k));
        i += 1;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;
    use sylvanite_core::nizk_decs::{commit, degree_test};
    use sylvanite_core::nizk_vec::{cut, packed};
    use sylvanite_core::ntt::roots;

    fn small() -> (Zq, Decs) {
        let z = Zq::new(sylvanite_core::suites::P192T.q);
        let psi = z.pow(11, (z.q - 1) >> 5);
        (z, Decs { suite: 1, sys: 0x40, psi, logn: 4, lc: 2, d1: 3, nopen: 2, nr: 2, eta: 1, ell: 1, grind: 0 })
    }

    #[test]
    fn calls_are_told_by_tag_and_length() {
        let (z, d) = small();
        let call = |kind, n| [vec![dtag(&d, kind, 5)], vec![0; n]].concat();
        assert_eq!(content(&z, &d, &call(N_NODE, 2 * HW)), Some(vec![0; 2 * HW]));
        assert_eq!(content(&z, &d, &call(N_LEAF, 2)), Some(vec![0; 3]));
        for w in [call(N_LEAF, 2 * HW), call(N_NODE, 2), call(N_NODE, 2 * HW + 1), call(N_LEAF, 3)] {
            assert_eq!(content(&z, &d, &w), None);
        }
        assert_eq!(slot(1, &[2]), [1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]);
    }

    #[test]
    fn only_nodes_below_the_root_are_resolved() {
        let d = Decs { logn: 2, ..small().1 };
        let node = |ix, i, x: u64, a: u64| set(ix, slot(dtag(&d, N_NODE, i), &[x; HW]), [[a; HW], [a + 1; HW]].concat());
        // Node 3 has no entry under its digest; 4 is a leaf.
        let ix = node(node(node(Trie::Empty, 1, 1, 2), 2, 2, 4), 4, 4, 8);
        let t = resolve(&d, &ix, &[1; HW]);
        assert_eq!(t.have, [false, true, true, true, true, true, false, false]);
        assert_eq!(t.dig, [0, 1, 2, 3, 4, 5, 0, 0].map(|x| [x; HW]));
        assert!(children(&d, &ix, false, &[1; HW], 1).is_none());
    }

    #[test]
    fn the_first_good_leaves_are_gathered() {
        let (z, d) = small();
        let rows = cut(&[1, 2, 3, 4, 5, 6, 7, 8, 9], 0, 3, 3);
        let (tree, gm) = (commit(&z, &d, &roots(&z, 4, d.psi), &rows), [vec![3, 5]]);
        let cm = cut(&degree_test(&z, &d, &gm, &rows), 0, 1, 3);
        let mut ix = Trie::Empty;
        for x in 0..16 {
            let w = [vec![dtag(&d, N_LEAF, 16 + x)], packed(z.bits, &dots(&z, &rows, 3, &point_powers(&z, &d, x, 3)))].concat();
            ix = set(ix, slot(w[0], &tree[16 + x]), content(&z, &d, &w).unwrap());
        }
        let mut t = Resolved { dig: tree, have: vec![true; 32] };
        t.have[17] = false;
        assert_eq!(gather(&z, &d, &ix, &t, &gm, &cm).0, [0, 2, 3].map(|x| point_powers(&z, &d, x, 2)[1]));
    }

    #[test]
    fn polynomials() {
        let z = small().0;
        let p = nodal(&z, &[2, 3]);
        assert_eq!(p, [6, z.q - 5, 1]);
        assert_eq!(divide(&z, &p, 2), [z.q - 3, 1]);
    }
}
