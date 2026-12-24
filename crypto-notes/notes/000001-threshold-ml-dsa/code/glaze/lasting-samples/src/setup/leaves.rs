//! The vectors that the leaves of a tree give, and their sums.
use crate::gauss::scan::{BIAS, Scan};
use crate::hash::Four;
use crate::lanes::{Prefix, word};
use crate::pairs::Digest;
use crate::params::{LEAF, OWN_LANES};
use crate::wide;
use moulin_core::secret::Secret;
use moulin_mpc::ring::I192;
use zeroize::Zeroizing;

/// Bytes behind a residue modulo Q2.
pub const BEHIND: usize = 48;
/// The extra weight of an entry.
const EXTRA: u64 = LEAF.extra.0[0];

/// The label of the streams: sid, prover, verifier and the use of the tree.
pub fn label(sid: &Digest, prover: usize, verifier: usize, using: u8) -> Prefix {
    Prefix::new("glaze-samples/tree-leaf", &[sid, &[prover as u8, verifier as u8, using]])
}

/// Part i of a number of 48 bytes, in three parts of 16.
fn part(bytes: &[u8], i: usize) -> I192 {
    I192([word(bytes, 2 * i), word(bytes, 2 * i + 1), 0])
}

/// a + b 2^128 + c 2^256 modulo Q2.
fn joined(parts: &[I192]) -> I192 {
    let high = wide::times(wide::reduce(parts[2]), I192::pow2(128)).add(parts[1]);
    wide::reduce(wide::times(wide::reduce(high), I192::pow2(128)).add(parts[0]))
}

/// The number in 48 bytes, modulo Q2.
pub fn residue(bytes: &[u8]) -> I192 {
    joined(&[part(bytes, 0), part(bytes, 1), part(bytes, 2)])
}

/// Sums over the leaves of one tree: of their vectors, and of their four residues.
pub struct Sums {
    /// The vectors.
    pub long: Secret<Vec<i32>>,
    /// The residues.
    pub masks: Secret<Vec<I192>>,
}

/// For each of K lists of weights, the sum over the nodes. Node y has the number names[y] in its stream and the
/// weights weights[y]. It runs in fixed time.
pub fn sums<const K: usize>(
    label: &Prefix,
    nodes: &[u8],
    names: &[u64],
    weights: &[[i32; K]],
    count: usize,
    out: &mut [Sums; K],
) {
    ct::wiped!(1 << 13, {
        let mut parts = Zeroizing::new(vec![I192::ZERO; K * 3 * OWN_LANES]);
        let mut words = Zeroizing::new([0u64; BEHIND * OWN_LANES / 2]);
        for k in 0..K {
            out[k].long = Secret::new(vec![0; count]);
        }
        for first in 0..names.len().div_ceil(4) {
            // Idle lanes take the weight 0.
            let mut w = Zeroizing::new([[0i32; 4]; K]);
            let (mut heads, mut seeds) = (Zeroizing::new([0u64; 4]), Zeroizing::new([[0u64; 4]; 4]));
            for y in 4 * first..4 * first + 4 {
                if y < names.len() {
                    heads[y % 4] = names[y];
                    for i in 0..4 {
                        seeds[i][y % 4] = word(nodes, 4 * y + i);
                    }
                    for k in 0..K {
                        w[k][y % 4] = weights[y][k];
                    }
                }
            }
            let mut streams = Four::new(label, &heads, &seeds);
            streams.words(&mut words[..]);
            for x in 0..parts.len() {
                let (k, i) = (x / (3 * OWN_LANES), x % (3 * OWN_LANES));
                for l in 0..4 {
                    let part = I192([words[8 * i + l], words[8 * i + 4 + l], 0]);
                    parts[x] = parts[x].add(part.mul_i64(w[k][l] as i64));
                }
            }
            let mut scan = Scan::new(streams);
            for i in 0..count {
                let (a, b, mut r) = (scan.next(), scan.next(), [0i32; 4]);
                for l in 0..4 {
                    r[l] = (a[l].wrapping_add(b[l].wrapping_mul(EXTRA)) as i32)
                        .wrapping_sub(((1 + EXTRA) * BIAS) as i32);
                }
                for k in 0..K {
                    let mut sum = out[k].long[i];
                    for l in 0..4 {
                        sum = sum.wrapping_add(r[l].wrapping_mul(w[k][l]));
                    }
                    out[k].long[i] = sum;
                }
            }
        }
        for k in 0..K {
            out[k].masks = Secret::new(vec![I192::ZERO; OWN_LANES]);
            for m in 0..OWN_LANES {
                let at = 3 * (OWN_LANES * k + m);
                out[k].masks[m] = joined(&parts[at..at + 3]);
            }
        }
    })
}

impl Sums {
    /// No sums yet.
    pub fn empty() -> Sums {
        Sums { long: Secret::new(Vec::new()), masks: Secret::new(Vec::new()) }
    }
}
