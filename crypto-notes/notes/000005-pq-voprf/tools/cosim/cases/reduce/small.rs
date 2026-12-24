//! trie, table, sponge, draw, extract.
use sylvanite_core::params::HW;
use crate::extract::{extract, note, Index};
use crate::trie::{get, set, Trie};
use crate::{draw, sponge, table};
use alloc::vec::Vec;
use sylvanite_core::cosim::util::*;
use sylvanite_core::nizk::params_a;
use sylvanite_core::nizk_decs::{commit, degree_test, dtag, point_powers, Decs};
use sylvanite_core::nizk_vec::{cut, dots, packed};
use sylvanite_core::ntt::roots;
use sylvanite_core::pack::words_to_bytes;
use sylvanite_core::suites::P192T;
use sylvanite_core::tags::{N_LEAF, N_NODE};
use sylvanite_core::xof::Digest;
use sylvanite_core::zq::Zq;

/// Keys of up to two bytes, many of them equal or prefixes of each other.
fn key(w: u64) -> Vec<u8> {
    [(w & 3) as u8, (w >> 2 & 1) as u8 * 128][..(w >> 3) as usize % 3].to_vec()
}

fn look(t: &Trie<u64>, k: &[u8]) -> u64 {
    match get(t, k) {
        Some(v) => *v,
        None => 99,
    }
}

/// runs: 12
pub fn map(x: &[u64; 16]) -> Vec<u64> {
    let w = below(x[0], 24, 24);
    let mut t = Trie::Empty;
    let mut r = Vec::new();
    let mut i = 0;
    while i < 12 {
        t = set(t, key(w[i]), i as u64);
        r.push(look(&t, &key(w[12 + i])));
        i += 1;
    }
    let mut k = 0;
    while k < 24 {
        r.push(look(&t, &key(k)));
        k += 1;
    }
    r
}

fn step(t: table::Table, op: u64, b: &[u8], v: &table::Block) -> (table::Table, u64) {
    match op {
        0 => (table::put(t, b, v), 0),
        1 => (table::mark(t), 0),
        2 => (table::undo(t), 0),
        3 => {
            let (s, y) = table::private(t, b, v);
            (s, y[16])
        }
        _ => {
            let (s, y) = table::hash(t, b, v);
            (s, y[0])
        }
    }
}

/// runs: 8
pub fn lazy_table(x: &[u64; 16]) -> Vec<u64> {
    let w = below(x[0], 24, 16);
    let mut t = table::empty();
    let mut r = Vec::new();
    let mut i = 0;
    while i < 24 {
        let (s, y) = step(t, w[i] / 2, &[(w[i] % 2) as u8], &[i as u64; 17]);
        t = s;
        r.push(y);
        i += 1;
    }
    r.push(t.now);
    r.push(t.own);
    r
}

/// runs: 8
pub fn samplers(x: &[u64; 16]) -> Vec<u64> {
    let mut r = draw::uniform(x[15] | 1, 3, x, 1);
    let cs = [1 << 63, 1 << 62, 1 << 61, 1 << 60];
    let g = draw::gauss(&cs, 2, 2, &words(x[0], 300));
    r.extend_from_slice(&unsigned(&g));
    r.push(draw::gauss_words(&cs, 3) as u64);
    r
}

fn string(tag: u64, a: &[u64], b: &[u64]) -> Vec<u8> {
    let mut s = Vec::new();
    words_to_bytes(&[tag], &mut s);
    words_to_bytes(a, &mut s);
    words_to_bytes(b, &mut s);
    s
}

fn block(d: &Digest) -> table::Block {
    let mut b = [0u64; 17];
    b[..HW].copy_from_slice(d);
    b
}

/// The calls that build the tree, without node or leaf number skip.
fn index(z: &Zq, d: &Decs, rows: &[Vec<u64>], tree: &[Digest], skip: usize) -> Index {
    let mut ix = Trie::Empty;
    let mut i = 1;
    while i < 32 {
        let s = if i < 16 {
            string(dtag(d, N_NODE, i), &tree[2 * i], &tree[2 * i + 1])
        } else {
            string(dtag(d, N_LEAF, i), &packed(z.bits, &dots(z, rows, 3, &point_powers(z, d, i - 16, d.d1))), &[])
        };
        if i != skip {
            ix = note(z, d, ix, &s, &block(&tree[i]));
        }
        i += 1;
    }
    ix
}

/// runs: 5, counted
pub fn extractor(x: &[u64; 16]) -> Vec<u64> {
    let z = Zq::new(P192T.q);
    let mut s = P192T;
    s.e = 2;
    let mut p = params_a(&s, &z);
    let psi = z.pow(11, (z.q - 1) >> 5);
    p.decs = Decs { suite: 1, sys: 0x40, psi, logn: 4, lc: 2, d1: 3, nopen: 2, nr: 2, eta: 1, ell: 1, grind: 0 };
    p.k = 2;
    p.m = 2;
    let d = &p.decs;
    let rows = cut(&below(x[1], 9, z.q), 0, 3, 3);
    let tree = commit(&z, d, &roots(&z, 4, psi), &rows);
    let gm = cut(&below(x[2], 2, z.q), 0, 1, 2);
    let mut c = degree_test(&z, d, &gm, &rows);
    c[0] = z.add(c[0], (x[0] == 4) as u64);
    let mut ix = index(&z, d, &rows, &tree, [0, 1, 4, 16, 0][x[0] as usize]);
    let v = block(&tree[1]);
    ix = note(&z, d, ix, &string(dtag(d, N_NODE, 1), &tree[3], &tree[2]), &v);
    ix = note(&z, d, ix, &[0; 3], &v);
    ix = note(&z, d, ix, &[0; 8 * (2 * HW + 1)], &v);
    ix = note(&z, d, ix, &[0; 24], &v);
    let mut r = concat2(&rows);
    r.extend_from_slice(&extract(&z, &p, &ix, &tree[1], &gm, &cut(&c, 0, 1, 3)));
    r
}

fn concat2(rows: &[Vec<u64>]) -> Vec<u64> {
    [rows[0][0], rows[0][1], rows[1][0], rows[1][1]].to_vec()
}

fn shown(p: &sponge::Plan) -> u64 {
    match p {
        sponge::Plan::Known(y) => y[0],
        sponge::Plan::Loose => 1,
        sponge::Plan::Extend(w, m) => match m {
            Some(b) => 1000 * w.len() as u64 + b.len() as u64,
            None => 1000 * w.len() as u64 + 999,
        },
    }
}

/// One call on a first block with the given first and last lane, answered by y.
fn first(s: sponge::Sim, a: u64, z: u64, y: &sponge::State) -> (sponge::Sim, u64) {
    let mut x = [0; 25];
    x[0] = a;
    x[16] = z;
    let p = sponge::probe(&s, &x);
    let v = shown(&p);
    match p {
        sponge::Plan::Extend(w, _) => (sponge::extend(s, &x, y, w), v),
        _ => (s, v),
    }
}

/// runs: 2
pub fn sponge_sim(x: &[u64; 16]) -> Vec<u64> {
    let mut r = Vec::new();
    let y = [x[0] | 2; 25];
    let (s, v) = first(sponge::start(1 + (x[1] % 2) as usize), 0x1f, 0x80 << 56, &y);
    r.push(v);
    let (s, v) = first(s, 0x1f, 0x80 << 56, &y);
    r.push(v);
    let (s, v) = first(s, 5, 0x9f << 56, &[7; 25]);
    r.push(v);
    let (s, v) = first(s, 5, 0x80 << 56, &[8; 25]);
    r.push(v);
    let (s, v) = first(s, 6, 1, &[9; 25]);
    r.push(v);
    r.push(shown(&sponge::probe(&s, &y)));
    r.push(shown(&sponge::probe(&s, &[1; 25])));
    let s = sponge::record(s, &[1; 25], &[3; 25]);
    r.push(match sponge::back(&s, &[3; 25]) {
        Some(u) => u[0],
        None => 0,
    });
    r.push(sponge::back(&s, &[4; 25]).is_none() as u64);
    r
}
