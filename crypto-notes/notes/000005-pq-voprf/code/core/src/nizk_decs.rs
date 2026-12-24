//! The degree-enforcing commitment shared by both proofs: Reed-Solomon rows under a Merkle tree,
//! the degree test, grinding and openings.
use crate::nizk_vec::*;
use crate::keccak::X4;
use crate::merkle;
use crate::nizk_proj::{z_ok, z_unshift, Proj};
use crate::rs::{coset_tw, rs_encode, TwW};
use crate::par::{each, Job};
use crate::pack::{pack, packed_words, unpack};
use crate::params::HW;
use crate::tags::*;
use crate::transcript::{fs, grind, queries, uniform_fill};
use crate::wire::{differ, digest_at};
use crate::xof::{hash, hash4, Digest, Stream, Xof};
use crate::zq::Zq;
use alloc::vec;
use alloc::vec::Vec;
use sylvanite_ct::public_slice;

/// 2^logn leaves in cosets of 2^lc; rows have d1 <= 2^lc coefficients. The first nopen rows are
/// opened, the first nr are under the degree test, and eta mask rows follow them.
pub struct Decs {
    pub suite: u8,
    pub sys: u8,
    /// A primitive 2^(logn+1)-th root of unity.
    pub psi: u64,
    pub logn: u32,
    pub lc: usize,
    pub d1: usize,
    pub nopen: usize,
    pub nr: usize,
    pub eta: usize,
    pub ell: usize,
    pub grind: u32,
}

#[inline(always)]
fn or_shl(a: X4, v: X4, s: u32) -> X4 {
    [a[0] | (v[0] << s), a[1] | (v[1] << s), a[2] | (v[2] << s), a[3] | (v[3] << s)]
}

#[inline(always)]
fn shr(v: X4, s: u32) -> X4 {
    [v[0] >> s, v[1] >> s, v[2] >> s, v[3] >> s]
}

/// Packs entry x of every row, lane by lane, into out.
fn pack_lanes(bits: u32, buf: &[Vec<X4>], x: usize, out: &mut [X4]) {
    sylvanite_ct::avx2! { out =>
        let mut acc = [0u64; 4];
        let mut nb = 0;
        let mut w = 0;
        let mut r = 0;
        while r < buf.len() {
            let v = buf[r][x];
            acc = or_shl(acc, v, nb);
            nb += bits;
            if nb >= 64 {
                out[w] = acc;
                w += 1;
                nb -= 64;
                acc = shr(v, bits - nb);
            }
            r += 1;
        }
        if nb > 0 {
            out[w] = acc;
        }
    }
}

/// The result does not depend on the old contents of out: the encoder overwrites a vector of even length.
fn encode_row(z: &Zq, tw: &[TwW<4>], row: &[u64], nc: usize, out: &mut Vec<X4>) {
    out.resize(nc / 2 * 2, [0u64; 4]);
    rs_encode(z, tw, row, out);
}

fn encode_rows(z: &Zq, tw: &[TwW<4>], rows: &[Vec<u64>], nc: usize, buf: &mut Vec<Vec<X4>>) {
    buf.resize(rows.len(), Vec::new());
    let mut r = 0;
    while r < rows.len() {
        encode_row(z, tw, &rows[r], nc, &mut buf[r]);
        r += 1;
    }
}

/// The tag of a hash or stream of this proof system.
pub fn dtag(p: &Decs, kind: u8, index: usize) -> u64 {
    tag(p.suite, p.sys | kind, index as u32)
}

/// Hashes the leaves of the four cosets that start at heap index first into t, from entry 4 * 2^lc on.
fn hash_cosets(z: &Zq, p: &Decs, buf: &[Vec<X4>], first: usize, t: &mut [Digest]) {
    let nc = 1usize << p.lc;
    let mut lw = vec![[0u64; 4]; packed_words(z.bits, buf.len())];
    let mut x = 0;
    while x < nc {
        pack_lanes(z.bits, buf, x, &mut lw);
        let i0 = first + x;
        let i1 = i0 + nc;
        let i2 = i1 + nc;
        let i3 = i2 + nc;
        let d = hash4([dtag(p, N_LEAF, i0), dtag(p, N_LEAF, i1), dtag(p, N_LEAF, i2), dtag(p, N_LEAF, i3)], &lw);
        t[4 * nc + x] = d[0];
        t[5 * nc + x] = d[1];
        t[6 * nc + x] = d[2];
        t[7 * nc + x] = d[3];
        x += 1;
    }
}

/// Job g computes the subtree over cosets 4 g to 4 g + 3. There are `parts` jobs.
struct Commit<'a> {
    z: &'a Zq,
    p: &'a Decs,
    roots: &'a [u64],
    rows: &'a [Vec<u64>],
    parts: usize,
}

/// The subtree in heap order. Entries 0 to 3 stay zero.
fn subtree(c: &Commit, buf: &mut Vec<Vec<X4>>, g: usize) -> Vec<Digest> {
    let nc = 1usize << c.p.lc;
    let top = c.parts + g;
    encode_rows(c.z, &coset_tw::<4>(c.z, c.roots, c.p.lc, 4 * g), c.rows, nc, buf);
    let mut t = vec![[0u64; HW]; 8 * nc];
    hash_cosets(c.z, c.p, buf, top * (4 * nc), &mut t);
    merkle::build_part(dtag(c.p, N_NODE, 0), top, &mut t);
    t
}

impl<'a> Job<Vec<Vec<X4>>, Vec<Digest>, Vec<Digest>> for Commit<'a> {
    fn scratch(&self) -> Vec<Vec<X4>> {
        Vec::new()
    }

    fn run(&self, buf: &mut Vec<Vec<X4>>, g: usize) -> Vec<Digest> {
        subtree(self, buf, g)
    }

    fn put(&self, tree: &mut Vec<Digest>, g: usize, t: Vec<Digest>) {
        merkle::put_part(tree, self.parts + g, &t);
    }
}

/// The Merkle tree over the evaluations of all rows, four cosets at a time (lc + 2 <= logn). roots = ntt::roots(logn, psi).
pub fn commit(z: &Zq, p: &Decs, roots: &[u64], rows: &[Vec<u64>]) -> Vec<Digest> {
    let n = 1usize << p.logn;
    let parts = n / (4 * (1usize << p.lc));
    let mut tree = vec![[0u64; HW]; 2 * n];
    each(&Commit { z, p, roots, rows, parts }, parts, &mut tree);
    merkle::build(dtag(p, N_NODE, 0), &mut tree[0..8 * parts]);
    tree
}

/// n uniform elements of F_q from the stream with the given tag and seed.
pub fn uniform_vec(z: &Zq, tag: u64, h: &Digest, n: usize) -> Option<Vec<u64>> {
    let mut x = Stream::new(tag, h, 0);
    let mut out = vec![0u64; n];
    if uniform_fill(&mut x, z.q, z.bits, &mut out) {
        Some(out)
    } else {
        None
    }
}

/// The words of the matrix R of projection sid, from the challenge of round 1.
pub fn expand_r(p: &Decs, h: &Digest, sid: u64, pr: &Proj) -> Vec<u64> {
    let mut x = Stream::new(dtag(p, N_CHAL, 1), h, sid);
    let mut out = vec![0u64; pr.rows / 4 * (pr.cols / 8)];
    x.fill(&mut out);
    // A challenge.
    public_slice(&out);
    out
}

/// The Fiat-Shamir step that absorbs the message of a round.
pub fn absorb(p: &Decs, round: usize, h: &Digest, msg: &[u64]) -> Digest {
    fs(dtag(p, N_ABSORB, round), h, msg)
}

/// i with its low n bits reversed.
fn brv(i: usize, n: u32) -> u64 {
    let mut r = 0u64;
    let mut x = i as u64;
    let mut j = 0;
    while j < n {
        r = 2 * r + (x & 1);
        x >>= 1;
        j += 1;
    }
    r
}

/// The first n powers of the point psi^(2 brv(i) + 1) of leaf i.
pub fn point_powers(z: &Zq, p: &Decs, i: usize, n: usize) -> Vec<u64> {
    z.powers(z.pow(p.psi, 2 * brv(i, p.logn) + 1), n)
}

/// Gamma, eta rows of nr values, from the challenge of round 0.
pub fn gamma_rows(z: &Zq, p: &Decs, h: &Digest) -> Option<Vec<Vec<u64>>> {
    let Some(v) = uniform_vec(z, dtag(p, N_CHAL, 0), h, p.eta * p.nr) else { return None };
    Some(cut(&v, 0, p.eta, p.nr))
}

/// C_j = M_j + sum_i Gamma_ji P_i, one after another.
pub fn degree_test(z: &Zq, p: &Decs, gm: &[Vec<u64>], rows: &[Vec<u64>]) -> Vec<u64> {
    let mut out = Vec::with_capacity(p.eta * p.d1);
    let mut j = 0;
    while j < p.eta {
        let t = lincomb(z, &gm[j], rows, p.d1);
        out.extend_from_slice(&vadd(z, &rows[p.nr + j], &t));
        j += 1;
    }
    out
}

/// Commits to the rows and runs round 0. Returns the tree, the proof so far and the hash state.
pub fn start(z: &Zq, p: &Decs, roots: &[u64], h0: &Digest, rows: &[Vec<u64>]) -> Option<(Vec<Digest>, Vec<u64>, Digest)> {
    let tree = commit(z, p, roots, rows);
    let mut out = tree[1].to_vec();
    let h1 = absorb_root(p, h0, &out);
    let Some(gm) = gamma_rows(z, p, &h1) else { return None };
    let cw = packed(z.bits, &degree_test(z, p, &gm, rows));
    out.extend_from_slice(&cw);
    let h2 = absorb(p, 0, &h1, &cw);
    Some((tree, out, h2))
}

/// The opened rows at each position, one column after another.
pub fn open_columns(z: &Zq, p: &Decs, rows: &[Vec<u64>], pos: &[usize]) -> Vec<u64> {
    let mut out = Vec::with_capacity(pos.len() * p.nopen);
    let mut i = 0;
    while i < pos.len() {
        let pw = point_powers(z, p, pos[i], p.d1);
        out.extend_from_slice(&dots(z, rows, p.nopen, &pw));
        i += 1;
    }
    out
}

/// Appends the nonce, the opened columns and the Merkle siblings to the proof.
pub fn finish(z: &Zq, p: &Decs, h: &Digest, rows: &[Vec<u64>], tree: &[Digest], head: Vec<u64>) -> Option<Vec<u64>> {
    let Some(nonce) = grind(dtag(p, N_QUERY, 0), h, p.grind) else { return None };
    let Some(pos) = queries(dtag(p, N_QUERY, 0), h, nonce, p.grind, p.logn, p.ell) else { return None };
    let mut out = head;
    out.push(nonce);
    pack(z.bits, &open_columns(z, p, rows, &pos), &mut out);
    merkle::open(tree, p.logn, &pos, &mut out);
    Some(out)
}

/// What the verifier needs for the openings.
pub struct Opened {
    pub pos: Vec<usize>,
    pub cols: Vec<Vec<u64>>,
    pub cm: Vec<Vec<u64>>,
    pub gm: Vec<Vec<u64>>,
}

/// Positions from the nonce at word on, the columns after it, C from word HW, and Gamma.
pub fn read_opened(z: &Zq, p: &Decs, pf: &[u64], on: usize, h1: &Digest, h: &Digest) -> Option<Opened> {
    let Some(pos) = queries(dtag(p, N_QUERY, 0), h, pf[on], p.grind, p.logn, p.ell) else { return None };
    let Some(cols) = unpack(z.bits, p.ell * p.nopen, z.q, pf, on + 1) else { return None };
    let Some(c) = unpack(z.bits, p.eta * p.d1, z.q, pf, HW) else { return None };
    let Some(gm) = gamma_rows(z, p, h1) else { return None };
    Some(Opened { pos, cols: cut(&cols, 0, p.ell, p.nopen), cm: cut(&c, 0, p.eta, p.d1), gm })
}

/// The leaf digest at position x, given the nr values under the degree test and the powers of the
/// point: the masks are M_j(x) = C_j(x) - sum_i Gamma_ji col_i.
pub fn derive_leaf(z: &Zq, p: &Decs, o: &Opened, x: usize, pw: &[u64], col: &[u64]) -> Digest {
    let masks = vsub(z, &dots(z, &o.cm, p.eta, pw), &dots(z, &o.gm, p.eta, col));
    let mut all = col.to_vec();
    all.extend_from_slice(&masks);
    hash(dtag(p, N_LEAF, (1usize << p.logn) + x), &packed(z.bits, &all))
}

/// Reads z for one projection at word off and applies the norm test.
pub fn read_z(z: &Zq, p: &Proj, pf: &[u64], off: usize) -> Option<Vec<u64>> {
    let Some(u) = unpack(p.zb, p.rows, 1u64 << p.zb, pf, off) else { return None };
    if z_ok(p.zb, p.zsq, &u) {
        Some(z_unshift(z, p.zb, &u))
    } else {
        None
    }
}

/// Whether the leaves at pos and the siblings give the root stored in the first HW words of pf.
pub fn root_ok(p: &Decs, pos: &[usize], leaves: &[Digest], pf: &[u64], osib: usize) -> bool {
    let Some(r) = merkle::root(dtag(p, N_NODE, 0), p.logn, pos, leaves, &pf[osib..pf.len()]) else { return false };
    differ(&r, &digest_at(pf)) == 0
}

/// The state after the root, which is the first HW words of pf.
pub fn absorb_root(p: &Decs, h0: &Digest, pf: &[u64]) -> Digest {
    fs(dtag(p, N_ROOT, 0), h0, &pf[0..HW])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lanes_are_packed_as_single_values() {
        for (bits, n) in (1..70).flat_map(|n| [(31, n), (48, n)]) {
            let buf: Vec<Vec<X4>> = (0..n).map(|r| vec![[0, 1, 2, 3].map(|l| (1 << bits) - 1 - 4 * r - l)]).collect();
            let mut out = vec![[0; 4]; packed_words(bits, n as usize)];
            pack_lanes(bits, &buf, 0, &mut out);
            for l in 0..4 {
                let lane = |v: &[X4]| v.iter().map(|x| x[l]).collect::<Vec<_>>();
                assert_eq!(lane(&out), packed(bits, &lane(&buf.concat())));
            }
        }
    }

    #[test]
    fn bits_reversed() {
        assert_eq!([0, 1, 6, 8, 15].map(|i| brv(i, 4)), [0, 8, 6, 1, 15]);
    }
}
