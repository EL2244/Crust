//! Keccak-`f[1600]` in the forms that this build runs fastest, and the hash calls that come in batches: rows and
//! nodes of a tree, SHAKE256 on many inputs, and the matrix streams of moraine-flat.md, section 2.
//! `Single` runs one state and `Wide` runs eight. The build's target features pick both.
//! Every form gives the same words as the portable forms `One` and `Plain`.
use aggregate_hash::Blocks;
use aggregate_hash::States;
use aggregate_hash::frame::FLAT_PAIR_START;
use aggregate_hash::frame::LAST;
use aggregate_hash::keccak::f1600;
use aggregate_hash::sha512::compress;
use aggregate_hash::stream_block;
use alloc::vec::Vec;
use core::array::from_fn;

/// Eight states side by side, with the moves between a word of each state and eight words of one state.
pub trait Eight: States + Blocks<V = <Self as States>::W> + Copy + Default {
    /// Puts word i into state i.
    fn join(words: [u64; 8]) -> Self::W;
    /// Takes word i from state i.
    fn split(w: Self::W) -> [u64; 8];
    /// Moves place j of entry i to place i of entry j.
    fn transpose(rows: [Self::W; 8]) -> [Self::W; 8];
}

/// The portable form of eight states, which runs them one after another.
#[derive(Clone, Copy, Debug, Default)]
pub struct Plain;
impl States for Plain {
    type W = [u64; 8];
    fn splat(&self, x: u64) -> Self::W {
        [x; 8]
    }
    fn xor(&self, a: Self::W, b: Self::W) -> Self::W {
        from_fn(|i| a[i] ^ b[i])
    }
    fn f1600(&self, s: &mut [Self::W; 25]) {
        for lane in 0..8 {
            let mut one = s.map(|w| w[lane]);
            f1600(&mut one);
            for (w, x) in s.iter_mut().zip(one) {
                w[lane] = x
            }
        }
    }
}
impl Blocks for Plain {
    type V = [u64; 8];
    fn all(&self, x: u64) -> Self::V {
        [x; 8]
    }
    fn mix(&self, a: Self::V, b: Self::V) -> Self::V {
        self.xor(a, b)
    }
    fn turn(&self, a: Self::V) -> Self::V {
        a.map(u64::swap_bytes)
    }
    fn compress(&self, h: &mut [Self::V; 8], block: &[Self::V; 16]) {
        for lane in 0..8 {
            let mut one = h.map(|w| w[lane]);
            compress(&mut one, &block.map(|w| w[lane]));
            for (w, x) in h.iter_mut().zip(one) {
                w[lane] = x
            }
        }
    }
}
impl Eight for Plain {
    fn join(words: [u64; 8]) -> Self::W {
        words
    }
    fn split(w: Self::W) -> [u64; 8] {
        w
    }
    fn transpose(rows: [Self::W; 8]) -> [Self::W; 8] {
        from_fn(|j| from_fn(|i| rows[i][j]))
    }
}

#[cfg(all(feature = "vector", target_arch = "x86_64", target_feature = "avx2"))]
pub mod avx2;
#[cfg(all(feature = "vector", target_arch = "x86_64", target_feature = "avx512vl"))]
pub mod avx512;

/// The form that runs eight states: here the portable one, since the build has no AVX2.
#[cfg(not(all(feature = "vector", target_arch = "x86_64", target_feature = "avx2")))]
pub use Plain as Wide;
/// The form that runs one state: here the portable one, since the build has no AVX-512.
#[cfg(not(all(feature = "vector", target_arch = "x86_64", target_feature = "avx512vl")))]
pub use aggregate_hash::One as Single;
/// The form that runs eight states with AVX2, as two groups of four.
#[cfg(all(
    feature = "vector",
    target_arch = "x86_64",
    target_feature = "avx2",
    not(target_feature = "avx512vl")
))]
pub use avx2::TwoFours as Wide;
/// The form that runs eight states with AVX-512, one state in each lane of a vector.
#[cfg(all(feature = "vector", target_arch = "x86_64", target_feature = "avx512vl"))]
pub use avx512::EightLanes as Wide;
/// The form that runs one state with AVX-512, the state held in vectors.
#[cfg(all(feature = "vector", target_arch = "x86_64", target_feature = "avx512vl"))]
pub use avx512::InVectors as Single;

#[cfg(all(feature = "vector", not(feature = "gf128")))]
mod trees;
#[cfg(all(feature = "vector", not(feature = "gf128")))]
pub use trees::tree_calls;

/// The byte that ends an input of SHAKE: four bits of domain, then the first bit of the padding.
pub const SHAKE_END: u8 = 0x1f;
/// Block b of the parts in order, at a rate of R words, with the byte `end` and the padding if the parts end in it.
/// A block that lies inside one part is read in place, and any other is put together in `room`.
#[inline(always)]
fn block_of<'a, const R: usize>(
    parts: &[&'a [u8]],
    b: usize,
    end: u8,
    room: &'a mut [[u8; 8]; R],
) -> &'a [[u8; 8]; R] {
    let (mut skip, mut at) = (8 * R * b, 0);
    for p in parts {
        let rest = p.get(skip..).unwrap_or_default();
        if at == 0
            && let Some(whole) = rest.as_chunks().0.first_chunk()
        {
            return whole;
        }
        skip -= p.len() - rest.len();
        let n = rest.len().min(8 * R - at);
        room.as_flattened_mut()[at..at + n].copy_from_slice(&rest[..n]);
        at += n
    }
    // The input ends in this block: the end byte follows it, and the last bit of the padding closes the block.
    if at < 8 * R {
        room.as_flattened_mut()[at] = end;
        room[R - 1][7] ^= (LAST >> 56) as u8
    }
    room
}
/// Eight sponges at a rate of R words: 21 for SHAKE128, and 17 for SHAKE256.
pub struct Sponges<S: Eight, const R: usize> {
    /// The 25 lanes, each holding one word of every sponge.
    state: [S::W; 25],
}
impl<S: Eight, const R: usize> Sponges<S, R> {
    /// Absorbs eight inputs of SHAKE, each the parts in order and then the padding.
    /// The inputs may differ in length.
    pub fn new<const P: usize>(inputs: &[[&[u8]; P]; 8]) -> Self {
        const { assert!(R > 16 && R <= 24) }
        let f = S::default();
        let blocks = inputs.map(|parts| parts.iter().map(|p| p.len()).sum::<usize>() / (8 * R) + 1);
        let most = blocks.into_iter().max().unwrap_or(1);
        let mut state = [f.splat(0); 25];
        // A shorter input starts later, so that all inputs end together. `left` counts the blocks still to come.
        for left in (1..=most).rev() {
            if left < most {
                f.f1600(&mut state);
                if blocks.contains(&left) {
                    for s in &mut state {
                        let old = S::split(*s);
                        *s = S::join(from_fn(|i| if blocks[i] == left { 0 } else { old[i] }))
                    }
                }
            }
            let mut rooms = [[[0; 8]; R]; 8];
            let mut words = [&[[0; 8]; R]; 8];
            for (((lane, room), parts), n) in words.iter_mut().zip(&mut rooms).zip(inputs).zip(blocks) {
                if left <= n {
                    *lane = block_of(parts, n - left, SHAKE_END, room)
                }
            }
            // The last transpose takes the block's last eight words, and only those from word 16 on are new.
            for (from, new) in [(0, 0), (8, 8), (R - 8, 16)] {
                let mut rows = [f.splat(0); 8];
                for (row, lane) in rows.iter_mut().zip(words) {
                    *row = S::join(from_fn(|i| u64::from_le_bytes(lane[from + i])))
                }
                for (s, w) in state[new..from + 8].iter_mut().zip(&S::transpose(rows)[new - from..]) {
                    *s = f.xor(*s, *w)
                }
            }
        }
        Self { state }
    }
    /// The next block of output of each sponge.
    pub fn block(&mut self) -> [[u64; R]; 8] {
        S::default().f1600(&mut self.state);
        let mut out = [[0; R]; 8];
        for k in [0, 8] {
            let rows = S::transpose(from_fn(|i| self.state[k + i]));
            for (o, row) in out.iter_mut().zip(rows) {
                o[k..k + 8].copy_from_slice(&S::split(row))
            }
        }
        for k in 16..R {
            for (o, w) in out.iter_mut().zip(S::split(self.state[k])) {
                o[k] = w
            }
        }
        out
    }
}
impl<S: Eight, const R: usize> Sponges<S, R> {
    /// The first eight words of the next block of each sponge, which is all that a digest of 64 bytes reads.
    pub fn head(self) -> [[u64; 8]; 8] {
        S::transpose(S::default().f1600_head(self.state)).map(S::split)
    }
}
/// The first M bytes of some words of output, which must hold at least as many bytes.
fn bytes<const R: usize, const M: usize>(block: &[u64; R]) -> [u8; M] {
    let mut out = [0; M];
    out.copy_from_slice(&block.map(u64::to_le_bytes).as_flattened()[..M]);
    out
}
/// The first M bytes, at most one block, of SHAKE256 on each of n inputs; `input(i)` gives the parts of input i.
pub fn shake256_each<'a, const P: usize, const M: usize>(
    n: usize,
    input: impl Fn(usize) -> [&'a [u8]; P],
) -> Vec<[u8; M]> {
    const { assert!(M <= 136) }
    let mut out = Vec::with_capacity(n);
    for first in (0..n).step_by(8) {
        // The last group repeats input n - 1 in its unused sponges, and their outputs are dropped.
        let inputs = from_fn(|i| input((first + i).min(n - 1)));
        let mut sponges = Sponges::<Wide, 17>::new(&inputs);
        if M <= 64 {
            out.extend(sponges.head().iter().take(n - first).map(bytes))
        } else {
            out.extend(sponges.block().iter().take(n - first).map(bytes))
        }
    }
    out
}
/// The first `words` words of the matrix streams of eight addresses (moraine-flat.md, section 2).
pub fn matrix_streams(addresses: [u64; 8], words: usize) -> [Vec<u64>; 8] {
    let (body, mut streams) = ([Wide::join(addresses)], from_fn(|_| Vec::with_capacity(words + 7)));
    // Block j of each stream is one SHA-512 call of eight words, under the label aggregate/flat-pair.
    for j in 0..words.div_ceil(8) {
        let block = Wide::transpose(stream_block(&Wide, &FLAT_PAIR_START, j as u32, &body));
        for (stream, eight) in streams.iter_mut().zip(block) {
            stream.extend_from_slice(&Wide::split(eight))
        }
    }
    streams.iter_mut().for_each(|s| s.truncate(words));
    streams
}
