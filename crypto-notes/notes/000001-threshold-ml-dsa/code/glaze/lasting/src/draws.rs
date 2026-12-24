//! A party's secret draws: one key for a run, and a stream of its own for each name and number.
use crate::pairs::draw_p;
use crate::params::Chain;
use crate::zq::Zq;
use glaze::draw::Draw;
use mldsa::keccak::{Stream, Xof};
use moulin_core::field::Fp;
use moulin_core::gauss::scan::{BIAS, Scan};
use moulin_core::hash::{Four, shake};
use moulin_core::secret::Secret;
use moulin_mpc::ring::I192;

/// The most draws of a chain, with its extra one.
const MOST: usize = 46;
/// The weights a_1 to a_45: 1, 6, and then each 7 times the last less the one before.
const WEIGHTS: [I192; MOST - 1] = weights();
/// 2^64 modulo P.
const WORD: Fp = Fp::residue(((1u128 << 64) % moulin_core::field::P as u128) as u64);

const fn weights() -> [I192; MOST - 1] {
    let (mut out, mut i) = ([I192::ONE; MOST - 1], 1);
    while i < MOST - 1 {
        out[i] = out[i - 1].mul_u64(7).sub(if i == 1 { I192::ONE } else { out[i - 2] });
        i += 1;
    }
    out
}

/// The sum of all weights of a chain.
fn sum(chain: Chain) -> I192 {
    let mut out = chain.extra;
    for i in 0..chain.draws {
        out = out.add(WEIGHTS[i]);
    }
    out
}

/// Each weight in four pieces of 32 bits, in the order of the draws, and the count of pieces that any weight fills.
fn pieces(chain: Chain) -> (Vec<[u64; 4]>, usize) {
    let (count, mut out, mut bits) = (chain.draws + (chain.extra.bits() > 0) as usize, Vec::new(), 0);
    for k in 0..count {
        let (weight, mut parts) = (if k < chain.draws { WEIGHTS[k] } else { chain.extra }, [0; 4]);
        for l in 0..4 {
            parts[l] = weight.shr(32 * l as u32).0[0] & 0xffff_ffff;
        }
        if weight.bits() > bits {
            bits = weight.bits();
        }
        out.push(parts);
    }
    (out, bits.div_ceil(32) as usize)
}

/// The key of the draws of one run. It hashes sid.
pub struct Draws(Secret<Vec<u8>>);

impl Draws {
    /// The key from 64 secret bytes of the start and sid.
    pub fn new(secret: &[u8; 64], sid: &[u8; 64]) -> Draws {
        ct::wiped!(1 << 11, {
            let mut key = Secret::new(vec![0; 64]);
            Draw::new("glaze-lasting/draw-key", &[secret, sid]).fill(&mut key);
            Draws(key)
        })
    }

    fn stream(&self, name: &str, number: usize) -> Stream {
        let mut x = Xof::labelled(b"glaze-lasting/draw");
        x.absorb_string(&self.0);
        x.absorb_string(name.as_bytes());
        x.absorb_string(&(number as u32).to_le_bytes());
        x.finish()
    }

    /// Four streams of SHAKE256, each on 64 bytes of the stream of this name and number.
    fn four(&self, name: &str, number: usize) -> Four {
        let mut seeds = Secret::new([0u8; 256]);
        self.stream(name, number).squeeze(&mut seeds[..]);
        Four::new([
            shake(136, &[&seeds[..64]]),
            shake(136, &[&seeds[64..128]]),
            shake(136, &[&seeds[128..192]]),
            shake(136, &[&seeds[192..]]),
        ])
    }

    /// Values of a chain, in fixed time. Value i reads stream i mod 4.
    pub fn chain(&self, name: &str, number: usize, chain: Chain, count: usize) -> Secret<Vec<I192>> {
        ct::wiped!(1 << 13, {
            let (mut scan, (pieces, used)) = (Scan::new(self.four(name, number)), pieces(chain));
            let mut out = Secret::new(vec![sum(chain).mul_u64(BIAS).negate(); count]);
            for first in 0..count.div_ceil(4) {
                // A sum adds at most 46 products of 9 and 32 bits.
                let mut sums = [[0u64; 4]; 4];
                for k in 0..pieces.len() {
                    let drawn = scan.next();
                    for l in 0..used {
                        for j in 0..4 {
                            let term = (drawn[j] & 511).wrapping_mul(pieces[k][l] & 0xffff_ffff);
                            sums[l][j] = sums[l][j].wrapping_add(term);
                        }
                    }
                }
                for j in 0..4 {
                    if 4 * first + j < count {
                        for l in 0..used {
                            let part = I192([sums[l][j], 0, 0]).shl(32 * l as u32);
                            out[4 * first + j] = out[4 * first + j].add(part);
                        }
                    }
                }
            }
            out
        })
    }

    /// Uniform values modulo P.
    pub fn uniform_p(&self, name: &str, number: usize, count: usize) -> Secret<Vec<Fp>> {
        ct::wiped!(1 << 11, {
            let (mut s, mut out) = (self.stream(name, number), Secret::new(vec![Fp::ZERO; count]));
            for i in 0..count {
                out[i] = draw_p(&mut s);
            }
            out
        })
    }

    /// Uniform values modulo Q.
    pub fn uniform_q(&self, name: &str, number: usize, count: usize) -> Secret<Vec<Zq>> {
        ct::wiped!(1 << 11, {
            let (mut s, mut out) = (self.stream(name, number), Secret::new(vec![Zq::ZERO; count]));
            Zq::fill(&mut s, &mut out);
            out
        })
    }

    /// Uniform bytes.
    pub fn bytes(&self, name: &str, number: usize, out: &mut [u8]) {
        ct::wiped!(1 << 11, { self.stream(name, number).squeeze(out) })
    }
}

/// For tests: the largest size of a value of a chain.
#[cfg(feature = "lab")]
pub fn top(chain: Chain) -> I192 {
    sum(chain).mul_u64(moulin_core::gauss::tables::WIDE.len() as u64)
}

/// x modulo P, for any x of three words.
pub fn mod_p(x: I192) -> Fp {
    // A negative x is its words less 2^192, so its top word counts 2^64 less.
    let top = Fp::reduce(x.0[2]) - Fp::residue(WORD.value() & core::hint::black_box(x.sign()));
    (top * WORD + Fp::reduce(x.0[1])) * WORD + Fp::reduce(x.0[0])
}

/// The integer nearest to x that is y modulo P.
pub fn near(x: I192, y: Fp) -> I192 {
    x.add(I192::from_i64((y - mod_p(x)).centred()))
}
