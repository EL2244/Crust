//! The hash functions that the security proof treats as random oracles. All such calls of a party go through here, apart
//! from those inside its identity signature.
use crate::Digest;
use crate::suite::SET;
use crate::vector::{K, VecK};
use mldsa::sample::expand_a;
use mldsa::{Matrix, Poly, Q, Stream, Xof};

/// H of FIPS 204: the first 256 bytes of SHAKE256.
pub fn h(input: &[u8]) -> [u8; 256] {
    let mut out = [0; 256];
    Xof::shake256().with(input).finish().squeeze(&mut out);
    out
}

/// G: len bytes of cSHAKE256 with the label as customization string. Each label gives a function of its own.
pub fn g(label: &[u8], input: &[u8], len: usize) -> Vec<u8> {
    let mut out = vec![0; len];
    Xof::labelled(label).with(input).finish().squeeze(&mut out);
    out
}

/// Keeps the values below q among the 56 triples of a block, from place j on, up to 256 in all. Which candidates are
/// skipped shows in time, and is independent of the values kept.
fn keep_below_q(a: &mut Poly, j: usize, block: &[u8; 168]) -> usize {
    let mut j = j;
    for t in 0..56 {
        let z = block[3 * t] as u32 | (block[3 * t + 1] as u32) << 8 | (block[3 * t + 2] as u32 & 127) << 16;
        if ct::open(z < Q) && j < 256 {
            a[j] = z;
            j += 1;
        }
    }
    j
}

/// RejNTTPoly (FIPS 204, Algorithm 30) on a secret stream, cut at 336 candidates. They fall short with chance below
/// 2^-256, and zeros then fill the rest.
fn uniform(stream: &mut Stream) -> Poly {
    let mut a = [0; 256];
    let mut block = [0u8; 168];
    let mut j = 0;
    for _ in 0..6usize {
        if j < 256 {
            stream.squeeze(&mut block);
            j = keep_below_q(&mut a, j, &block);
        }
    }
    a
}

/// G read as 64 bytes and then K uniform polynomials mod q.
pub fn g_mod_q(label: &[u8], input: &[u8]) -> (Digest, VecK) {
    let mut stream = Xof::labelled(label).with(input).finish();
    let mut digest = [0; 64];
    stream.squeeze(&mut digest);
    let mut pad = [[0; 256]; K];
    for i in 0..K {
        pad[i] = uniform(&mut stream);
    }
    (digest, pad)
}

/// ExpandA.
pub fn matrix(rho: &[u8; 32]) -> Matrix {
    expand_a(SET, rho)
}
