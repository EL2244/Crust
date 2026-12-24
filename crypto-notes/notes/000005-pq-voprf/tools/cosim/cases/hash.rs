//! keccak, xof, merkle, transcript.
use crate::params::HW;
use crate::cosim::util::*;
use crate::keccak::*;
use crate::transcript::*;
use crate::xof::*;
use crate::merkle;
use alloc::vec::Vec;

fn dg(x: &[u64; 16]) -> Digest {
    crate::wire::digest_at(x)
}

/// runs: 6
pub fn permutation(x: &[u64; 16]) -> Vec<u64> {
    let mut a = [x[0]; 25];
    let mut b = [[x[1], x[2], x[3], x[4]]; 25];
    a[3] = x[5];
    b[7][2] = x[6];
    f1600(&mut a);
    f1600x4(&mut b);
    let mut r = a.to_vec();
    r.extend_from_slice(&b[0]);
    r.extend_from_slice(&b[24]);
    r
}

/// runs: 12
pub fn shake(x: &[u64; 16]) -> Vec<u64> {
    let m = bytes(x[0], 130 + (x[1] % 12) as usize);
    let mut o = alloc::vec![0u8; 130 + (x[2] % 12) as usize];
    shake256(&m, &mut o);
    let mut r = widen(&o);
    let mut t = Transcript::new(x[3]);
    t.field(&m[..9]);
    t.field_digest(&dg(x));
    r.extend_from_slice(&t.digest());
    r.extend_from_slice(&digest_from_bytes(&digest_to_bytes(&dg(x))));
    r
}

/// runs: 12
pub fn word_hashes(x: &[u64; 16]) -> Vec<u64> {
    let w = words(x[6], 12 + (x[7] % 9) as usize);
    let mut r = hash(x[8], &w).to_vec();
    r.extend_from_slice(&hash2(x[8], &dg(x), &w));
    r.extend_from_slice(&fs(x[9], &dg(x), &w));
    let mut s = Stream::new(x[10], &dg(x), x[11]);
    let mut o = alloc::vec![0u64; 60 + (x[12] % 20) as usize];
    r.push(s.word());
    s.fill(&mut o);
    r.extend_from_slice(&o);
    r
}

fn sizes(p: Option<Vec<usize>>, r: &mut Vec<u64>) {
    match p {
        Some(v) => {
            let mut i = 0;
            while i < v.len() {
                r.push(v[i] as u64);
                i += 1;
            }
        }
        None => r.push(99),
    }
}

/// runs: 12
pub fn samplers(x: &[u64; 16]) -> Vec<u64> {
    let mut s = Stream::new(x[6], &dg(x), x[7]);
    let mut r = Vec::new();
    opt(uniform(&mut s, 1073479681, 30), &mut r);
    let mut o = [0u64; 9];
    r.push(uniform_fill(&mut s, 600, 10, &mut o) as u64);
    r.extend_from_slice(&o);
    sizes(positions(&mut s, 5, 9), &mut r);
    opt(grind(x[10], &dg(x), 2), &mut r);
    sizes(queries(x[10], &dg(x), x[11] % 4, 1, 6, 5), &mut r);
    r
}

/// runs: 12
pub fn tree(x: &[u64; 16]) -> Vec<u64> {
    let mut t = alloc::vec![dg(x); 32];
    t[16 + (x[6] % 16) as usize][1] ^= 1;
    merkle::build(x[7], &mut t);
    let a = (x[8] % 7) as usize;
    let pos = [a, a + 1 + (x[9] % 2) as usize, 15];
    let mut sibs = Vec::new();
    merkle::open(&t, 4, &pos, &mut sibs);
    let leaves = [t[16 + pos[0]], t[16 + pos[1]], t[31]];
    let n = sibs.len() - (x[10] % 3 == 0) as usize;
    let got = match merkle::root(x[7], 4, &pos, &leaves, &sibs[..n]) {
        Some(d) => d,
        None => [0; HW],
    };
    sibs.extend_from_slice(&got);
    sibs.extend_from_slice(&t[1]);
    sibs
}
