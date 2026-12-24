//! SHAKE, ExpandA and the NTT on eight inputs at a time.
use super::DRAWS;
use super::K;
use super::KEY_BYTES;
use super::L;
use super::N;
use super::Poly;
use crate::fq::Q;
use crate::fq::powq;
use crate::hash;
use crate::hash::Single;
use crate::hash::Sponges;
use crate::hash::Wide;
use aggregate_hash::States;
use alloc::vec::Vec;
use core::array::from_fn;

/// SHAKE at a rate of R bytes: 168 for SHAKE128 and 136 for SHAKE256.
pub struct Shake<const R: usize> {
    /// The Keccak state.
    state: [u64; 25],
    /// Bytes of the current block already read.
    at: usize,
}
/// SHAKE256.
pub type Shake256 = Shake<136>;
impl<const R: usize> Shake<R> {
    /// Absorbs the parts in order and pads the input.
    pub fn new(parts: &[&[u8]]) -> Self {
        let (mut state, mut at) = ([0u64; 25], 0);
        for b in parts.iter().flat_map(|p| p.iter()) {
            state[at / 8] ^= (*b as u64) << (8 * (at % 8));
            at += 1;
            if at == R {
                Single.f1600(&mut state);
                at = 0
            }
        }
        state[at / 8] ^= 0x1f << (8 * (at % 8));
        state[R / 8 - 1] ^= 1 << 63;
        // A full block marks that the first byte needs a permutation.
        Self { state, at: R }
    }
    /// Squeezes the next byte.
    pub fn byte(&mut self) -> u8 {
        if self.at == R {
            Single.f1600(&mut self.state);
            self.at = 0
        }
        self.at += 1;
        (self.state[(self.at - 1) / 8] >> (8 * ((self.at - 1) % 8))) as u8
    }
    /// Squeezes the next M bytes.
    pub fn bytes<const M: usize>(&mut self) -> [u8; M] {
        from_fn(|_| self.byte())
    }
}

/// pkDecode (FIPS 204, Algorithm 23): rho, and t1 with ten bits a coefficient.
fn decode_key(pk: &[u8; KEY_BYTES]) -> ([u8; 32], [Poly; K]) {
    let mut t1 = [[0; N]; K];
    let fours = t1.as_flattened_mut().as_chunks_mut::<4>().0;
    for (c, four) in pk[32..].as_chunks::<5>().0.iter().zip(fours) {
        let x = u64::from_le_bytes([c[0], c[1], c[2], c[3], c[4], 0, 0, 0]);
        *four = from_fn(|j| (x >> (10 * j) & 0x3ff) as u32)
    }
    (from_fn(|i| pk[i]), t1)
}

/// Draws of 3 bytes in one block of SHAKE128.
const EACH: usize = 56;
/// Appends those of a block's first `draws` draws that lie below q to `kept[n..]`, and returns the new count.
fn keep_below_q(block: &[u64; 21], draws: usize, kept: &mut [u32; N + EACH], mut n: usize) -> usize {
    // Three words hold eight draws of 24 bits. The mask clears each draw's top bit, as CoeffFromThreeBytes does.
    let mut z = [[0u32; 8]; EACH / 8];
    for (z, [a, b, c]) in z.iter_mut().zip(block.as_chunks().0) {
        let eight = [*a, a >> 24, a >> 48 | b << 16, b >> 8, b >> 32, b >> 56 | c << 8, c >> 16, c >> 40];
        *z = eight.map(|x| x as u32 & 0x7f_ffff)
    }
    let z = &z.as_flattened()[..draws];
    // About nineteen blocks in twenty hold no draw to refuse, so they are copied whole.
    if z.iter().fold(0, |most, x| most.max(*x)) < Q {
        kept[n..n + draws].copy_from_slice(z);
        return n + draws;
    }
    for x in z {
        kept[n] = *x;
        n += (*x < Q) as usize
    }
    n
}
/// ExpandA (FIPS 204, Algorithm 32), eight entries at a time, or None if an entry needs more than `DRAWS` draws.
pub fn expand_matrix(rho: &[u8; 32]) -> Option<[[Poly; L]; K]> {
    let mut a = [[[0; N]; L]; K];
    for (batch, entries) in a.as_flattened_mut().chunks_mut(8).enumerate() {
        // Entry (k, l) seeds its stream with rho, then the bytes l and k.
        let place: [[u8; 2]; 8] = from_fn(|i| [((8 * batch + i) % L) as u8, ((8 * batch + i) / L) as u8]);
        let mut x = Sponges::<Wide, 21>::new(&from_fn(|i| [&rho[..], &place[i]]));
        // A block may keep values past the 256th, so each list has room for one block more.
        let (mut kept, mut count) = ([[0; N + EACH]; 8], [0; 8]);
        let mut drawn = 0;
        while count[..entries.len()].iter().any(|n| *n < N) {
            if drawn == DRAWS {
                return None;
            }
            // The last block reads only the draws that remain under the bound.
            let draws = EACH.min(DRAWS - drawn);
            for ((block, kept), n) in x.block().iter().zip(&mut kept).zip(&mut count) {
                if *n < N {
                    *n = keep_below_q(block, draws, kept, *n)
                }
            }
            drawn += draws
        }
        for (entry, kept) in entries.iter_mut().zip(&kept) {
            entry.copy_from_slice(&kept[..N])
        }
    }
    Some(a)
}

/// zeta^brv8(m) for zeta = 1753 (FIPS 204, appendix B).
const ZETAS: [u32; N] = {
    let (mut z, mut m) = ([0; N], 0);
    while m < N {
        z[m] = powq(1753, (m as u8).reverse_bits() as u64);
        m += 1
    }
    z
};
/// floor(2^32 z / q) for each z of `ZETAS`, for Shoup's product.
const SHOUP: [u32; N] = {
    let (mut s, mut m) = ([0; N], 0);
    while m < N {
        s[m] = (((ZETAS[m] as u64) << 32) / Q as u64) as u32;
        m += 1
    }
    s
};
/// The transforms of up to eight polynomials at once, each equal to what `ntt` gives.
/// Each butterfly treats the same place of all eight, so that it can run on vector lanes.
pub fn ntt_each<const M: usize>(polys: &mut [Poly; M]) {
    const { assert!(M <= 8) }
    // Shoup's product by a constant z: with s = floor(2^32 z / q) and b below 2^32, b z - floor(b s / 2^32) q lies in
    // `[0, 2 q)`. The casts keep both factors at 32 bits.
    let times = |a: u64, b: u64| a as u32 as u64 * (b as u32 as u64);
    // Passing q through black_box keeps its product a multiplication of 32 by 32 bits.
    let q = core::hint::black_box(Q as u64);
    let by = |b: u64, z: u64, s: u64| times(b, z) - times(times(b, s) >> 32, q);
    let mut w = [[0u64; 8]; N];
    for (p, poly) in polys.iter().enumerate() {
        for (place, x) in w.iter_mut().zip(poly) {
            place[p] = *x as u64
        }
    }
    let (mut m, mut len) = (0, N / 2);
    while len >= 1 {
        for block in w.chunks_exact_mut(2 * len) {
            m += 1;
            let (z, s) = (ZETAS[m] as u64, SHOUP[m] as u64);
            let (low, high) = block.split_at_mut(len);
            // Values grow by at most 2 q a layer, so they stay below 17 q, which is below 2^32 as Shoup's product needs.
            // Since t is below 2 q, the difference a + 2 q - t does not underflow.
            for (a, b) in low.as_flattened_mut().iter_mut().zip(high.as_flattened_mut()) {
                let t = by(*b, z, s);
                (*a, *b) = (*a + t, *a + 2 * q - t)
            }
        }
        len /= 2
    }
    for x in w.as_flattened_mut() {
        // A product by 1 brings the value below 2 q, and the least of x and x - q, wrapping, brings it below q.
        let below_2q = by(*x, 1, SHOUP[0] as u64);
        *x = below_2q.min(below_2q.wrapping_sub(q))
    }
    for (p, poly) in polys.iter_mut().enumerate() {
        for (x, place) in poly.iter_mut().zip(&w) {
            *x = place[p] as u32
        }
    }
}

/// A-hat and the transform of 2^13 t1 of a key, or None if ExpandA passes its bound on draws.
pub fn expand_key(pk: &[u8; KEY_BYTES]) -> Option<([[Poly; L]; K], [Poly; K])> {
    let (rho, mut t) = decode_key(pk);
    for x in t.as_flattened_mut() {
        // t1 is below 2^10, so 2^13 t1 is at most q - 1.
        *x <<= 13
    }
    ntt_each(&mut t);
    Some((expand_matrix(&rho)?, t))
}
/// tr = SHAKE256(pk, 64) of each key, in the order of the keys.
pub fn key_hashes(keys: &[[u8; KEY_BYTES]]) -> Vec<[u8; 64]> {
    hash::shake256_each(keys.len(), |i| [&keys[i]])
}

#[cfg(test)]
mod tests;
