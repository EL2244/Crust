//! ExpandA and the expanded key, one entry after another.
use super::DRAWS;
use super::K;
use super::KEY_BYTES;
use super::L;
use super::N;
use super::Poly;
use super::ntt;
use crate::fq::Q;
use alloc::vec::Vec;
use standard::Set;
use standard::Xof;
use standard::encode::pk_decode;
use standard::hash::tr;

/// RejNTTPoly (FIPS 204, Algorithm 30) for entry (k, m). The flag is false if `DRAWS` draws do not suffice.
fn entry(rho: &[u8; 32], k: usize, m: usize) -> (Poly, bool) {
    let mut stream = Xof::shake128().with(rho).with(&[m as u8, k as u8]).finish();
    let (mut a, mut b) = ([0; N], [0u8; 3]);
    let (mut kept, mut drawn) = (0, 0);
    while kept < N && drawn < DRAWS {
        stream.squeeze(&mut b);
        let z = b[0] as u32 + 256 * b[1] as u32 + 65536 * (b[2] % 128) as u32;
        if z < Q {
            a[kept] = z;
            kept += 1
        }
        drawn += 1
    }
    (a, kept == N)
}
fn row(rho: &[u8; 32], k: usize) -> ([Poly; L], bool) {
    let (mut row, mut whole) = ([[0; N]; L], true);
    for m in 0..L {
        let (a, ended) = entry(rho, k, m);
        row[m] = a;
        whole &= ended
    }
    (row, whole)
}
/// ExpandA (FIPS 204, Algorithm 32), or None if an entry needs more than `DRAWS` draws.
pub fn expand_matrix(rho: &[u8; 32]) -> Option<[[Poly; L]; K]> {
    let (mut a, mut whole) = ([[[0; N]; L]; K], true);
    for k in 0..K {
        let (r, ended) = row(rho, k);
        a[k] = r;
        whole &= ended
    }
    if whole { Some(a) } else { None }
}
/// The transform of 2^13 t1. Since t1 is below 2^10, the product is at most q - 1.
fn raised(t1: &Poly) -> Poly {
    let mut t = [0; N];
    for u in 0..N {
        t[u] = 8192 * t1[u]
    }
    ntt(&mut t);
    t
}
/// A-hat and the transform of 2^13 t1 of a key, or None if ExpandA passes its bound on draws.
pub fn expand_key(pk: &[u8; KEY_BYTES]) -> Option<([[Poly; L]; K], [Poly; K])> {
    let mut t = [[0; N]; K];
    let rho = pk_decode(Set::MlDsa65, pk, &mut t);
    let a = expand_matrix(&rho)?;
    for k in 0..K {
        t[k] = raised(&t[k])
    }
    Some((a, t))
}
/// tr = SHAKE256(pk, 64) of each key, in the order of the keys.
pub fn key_hashes(keys: &[[u8; KEY_BYTES]]) -> Vec<[u8; 64]> {
    let mut out = Vec::new();
    for i in 0..keys.len() {
        out.push(tr(&keys[i]))
    }
    out
}
