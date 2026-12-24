//! Sums over seeds of bits and of values modulo 16, where a value reads four bits of a stream. The stream of a seed is
//! AES-256 in counter mode, and value n is half byte n, the low half first.
#![forbid(unsafe_code)]
use aes::Aes256Enc;
use aes::cipher::consts::U16;
use aes::cipher::typenum::Unsigned;
use aes::cipher::{
    BlockCipherEncBackend, BlockCipherEncClosure, BlockCipherEncrypt, BlockSizeUser, KeyInit, ParBlocks,
};

/// The key of a stream.
pub type Key = [u8; 32];
/// The modulus of ML-DSA.
pub const Q: u32 = 8380417;
/// The seeds whose products are added in registers.
pub const GROUP: usize = 16;
/// The lanes of 16 bits in a register.
const W: usize = if cfg!(target_feature = "avx512bw") { 32 } else { 16 };
/// A lane holds one value in its lowest four bits and one in its highest, so that one product serves both.
const ENDS: u16 = 0xf00f;
// The sum of the low products of a group stays under the high value, and the sum of products by residues fits 32 bits.
const _: () = assert!(15 + 225 * GROUP < 1 << 12 && 15 * Q as u64 * (GROUP as u64) < 1 << 32);

struct Pour<F>(usize, F);

impl<F> BlockSizeUser for Pour<F> {
    type BlockSize = U16;
}

impl<F: FnMut(usize, &[u8])> BlockCipherEncClosure for Pour<F> {
    #[inline(always)]
    fn call<B: BlockCipherEncBackend<BlockSize = U16>>(mut self, backend: &B) {
        let (n, mut at) = (B::ParBlocksSize::USIZE, 0);
        let (mut counters, mut out) = (ParBlocks::<B>::default(), ParBlocks::<B>::default());
        for i in 0..n {
            counters[i][..8].copy_from_slice(&(i as u64).to_le_bytes());
        }
        while at < self.0 {
            backend.encrypt_par_blocks((&counters, &mut out).into());
            let words =
                aes::Block::cast_slice_to_core_mut(&mut counters).as_flattened_mut().as_chunks_mut::<8>().0;
            for w in 0..2 * n {
                let step = if w % 2 == 0 { n as u64 } else { 0 };
                words[w] = u64::from_le_bytes(words[w]).wrapping_add(step).to_le_bytes();
            }
            let bytes = aes::Block::cast_slice_to_core(&out).as_flattened();
            if self.0 - at >= n {
                self.1(16 * at, bytes);
            } else {
                self.1(16 * at, &bytes[..16 * (self.0 - at)]);
            }
            at += n;
        }
    }
}

/// As in seed-engine/src/ext.rs, the call is a method of the library's array, so that its load of blocks is inlined.
trait Calls {
    fn run(cipher: &Aes256Enc, run: impl BlockCipherEncClosure<BlockSize = U16>);
}

impl Calls for aes::Block {
    #[inline(never)]
    fn run(cipher: &Aes256Enc, run: impl BlockCipherEncClosure<BlockSize = U16>) {
        cipher.encrypt_with_backend(run);
    }
}

/// Hands the first bytes of a stream, a multiple of 16, to the sink in parts, each with its place.
pub fn pour(key: &Key, bytes: usize, sink: impl FnMut(usize, &[u8])) {
    aes::Block::run(&Aes256Enc::new(key.into()), Pour(bytes / 16, sink));
}

/// Adds bytes to words, bit by bit.
#[inline(always)]
pub fn xor(sum: &mut [u64], bytes: &[u8]) {
    for (s, b) in sum.iter_mut().zip(bytes.as_chunks::<8>().0) {
        *s ^= u64::from_le_bytes(*b);
    }
}

/// Adds the stream of a seed to a sum of bits.
pub fn add_bits(sum: &mut [u64], key: &Key) {
    pour(key, 8 * sum.len(), |at, bytes| xor(&mut sum[at / 8..][..bytes.len() / 8], bytes));
}

/// Numbers that start at a line of the cache.
#[derive(Clone, Copy)]
#[repr(align(64))]
struct Line<T>(T);

type Bytes = [u8; 2 * W];
type Lanes = Line<[[u16; W]; 8]>;
/// The low and the high halves of the sums of groups, which serve up to 2^16 groups.
type Residues = Line<[[[u32; W / 2]; 2]; 8]>;

/// Adds two of the four values of each word, which is first turned by TURN bits, times the eight coordinates of a weight.
#[inline(always)]
fn add_half<const TURN: u32>(sums: &mut Lanes, raw: &[Bytes], step: usize, w: &[Lanes; GROUP]) {
    let mut held = sums.0;
    for g in 0..GROUP {
        let (b, mut x) = (&raw[g * step], [0u16; W]);
        for i in 0..W {
            x[i] = u16::from_le_bytes([b[2 * i], b[2 * i + 1]]).rotate_left(TURN) & ENDS;
        }
        for c in 0..8 {
            for i in 0..W {
                held[c][i] = held[c][i].wrapping_add(x[i].wrapping_mul(w[g].0[c][i]));
            }
        }
    }
    for c in 0..8 {
        for i in 0..W {
            sums.0[c][i] = held[c][i] & ENDS;
        }
    }
}

#[inline(never)]
fn add_ring(sums: &mut [[Lanes; 2]], raw: &[Bytes], w: &[Lanes; GROUP]) {
    let step = sums.len() + 1;
    for b in 0..sums.len() {
        add_half::<0>(&mut sums[b][0], &raw[b..], step, w);
        add_half::<8>(&mut sums[b][1], &raw[b..], step, w);
    }
}

/// Adds value K of each word of eight values, times a residue.
#[inline(always)]
fn add_one<const K: usize>(sums: &mut Residues, raw: &[Bytes], step: usize, w: &[u32; GROUP]) {
    let mut held = [0u32; W / 2];
    for g in 0..GROUP {
        let x = raw[g * step].as_chunks::<4>().0;
        for i in 0..W / 2 {
            held[i] = held[i].wrapping_add(((u32::from_le_bytes(x[i]) >> (4 * K)) & 15).wrapping_mul(w[g]));
        }
    }
    for i in 0..W / 2 {
        sums.0[K][0][i] = sums.0[K][0][i].wrapping_add(held[i] & 0xffff);
        sums.0[K][1][i] = sums.0[K][1][i].wrapping_add(held[i] >> 16);
    }
}

#[inline(never)]
fn add_residues(sums: &mut [Residues], raw: &[Bytes], w: &[u32; GROUP]) {
    let step = sums.len() + 1;
    for b in 0..sums.len() {
        let (to, from) = (&mut sums[b], &raw[b..]);
        add_one::<0>(to, from, step, w);
        add_one::<1>(to, from, step, w);
        add_one::<2>(to, from, step, w);
        add_one::<3>(to, from, step, w);
        add_one::<4>(to, from, step, w);
        add_one::<5>(to, from, step, w);
        add_one::<6>(to, from, step, w);
        add_one::<7>(to, from, step, w);
    }
}

/// Sums of values times weights in GR(16, 8), slot by slot, and times residues if these are asked for.
pub struct Sums {
    blocks: usize,
    /// The streams of a group from a line of the cache on, with a spare block after each, so that they spread over the
    /// sets of the cache.
    raw: Vec<u8>,
    ring: Vec<[Lanes; 2]>,
    residues: Vec<Residues>,
}

impl Sums {
    /// For a multiple of 128 values.
    pub fn new(values: usize, slots: usize, residues: bool) -> Sums {
        assert!(values.is_multiple_of(128));
        let blocks = values / (4 * W);
        Sums {
            blocks,
            raw: vec![0; 2 * W * GROUP * (blocks + 1) + 64],
            ring: vec![[Line([[0; W]; 8]); 2]; slots * blocks],
            residues: vec![Line([[[0; W / 2]; 2]; 8]); residues as usize * blocks],
        }
    }

    /// Adds up to GROUP seeds. A weight holds its eight coordinates in four bits each, and a seed has one for each slot.
    pub fn add(&mut self, keys: &[Key], weights: &[u32], over_q: &[u32]) {
        let (n, slots) = (self.blocks, self.ring.len() / self.blocks);
        let first = self.raw.as_ptr().align_offset(64);
        let raw = self.raw[first..].as_chunks_mut::<{ 2 * W }>().0;
        for g in 0..keys.len() {
            let to = raw[g * (n + 1)..][..n].as_flattened_mut();
            pour(&keys[g], 2 * W * n, |at, bytes| to[at..][..bytes.len()].copy_from_slice(bytes));
        }
        for s in 0..slots {
            let mut w = [Line([[0; W]; 8]); GROUP];
            for g in 0..keys.len() {
                for c in 0..8 {
                    w[g].0[c] = [(weights[g * slots + s] >> (4 * c)) as u16 & 15; W];
                }
            }
            add_ring(&mut self.ring[s * n..(s + 1) * n], raw, &w);
        }
        if !self.residues.is_empty() {
            let w = core::array::from_fn(|g| if g < keys.len() { over_q[g] } else { 0 });
            add_residues(&mut self.residues, raw, &w);
        }
    }

    /// Coordinate c of the sum for value n in a slot.
    pub fn ring(&self, slot: usize, c: usize, n: usize) -> u16 {
        let (word, (half, shift)) = (n / 4, [(0, 0), (1, 12), (1, 0), (0, 12)][n % 4]);
        (self.ring[slot * self.blocks + word / W][half].0[c][word % W] >> shift) & 15
    }

    /// The sum modulo q for value n.
    pub fn residue(&self, n: usize) -> u32 {
        let (word, lane) = (&self.residues[n / (4 * W)].0[n % 8], n / 8 % (W / 2));
        ((word[0][lane] as u64 + ((word[1][lane] as u64) << 16)) % Q as u64) as u32
    }
}
