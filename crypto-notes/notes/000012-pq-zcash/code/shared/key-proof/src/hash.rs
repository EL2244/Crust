//! BLAKE3 compressions: the ledger's tagged hash, and the keyed calls that compile a key proof.
#[allow(dead_code)]
#[path = "../../blake3-lanes/compress.rs"]
mod lanes;
use std::arch::x86_64::*;

/// 32 bytes as four little-endian limbs
pub type Word = [u64; 4];
pub type Block = [u64; 8];
pub const IV: Word = [0xBB67AE856A09E667, 0xA54FF53A3C6EF372, 0x9B05688C510E527F, 0x5BE0CD191F83D9AB];
/// 64 bytes; CHUNK_START | CHUNK_END | ROOT | KEYED_HASH
pub const KEYED: u64 = 64 | 27 << 32;

/// Kinds of keyed call.
pub const STEP: u64 = 1;
pub const COLUMN: u64 = 2;
pub const NODE: u64 = 3;
pub const SQUEEZE: u64 = 4;
pub const MASK: u64 = 5;
pub const FORMAT: u64 = 7;
pub const JOINT: u64 = 9;

/// One compression, with all 64 bytes of output. lf holds the length and, from bit 32, the flags.
pub fn compress(cv: &Word, m: &Block, counter: u64, lf: u64) -> Block {
    unsafe {
        let m: [i32; 16] = std::mem::transmute(*m);
        let p = cv.as_ptr() as *const __m128i;
        let (k0, k1) = (_mm_loadu_si128(p), _mm_loadu_si128(p.add(1)));
        let (mut a, mut b, mut c) = (k0, k1, _mm_loadu_si128(IV.as_ptr() as *const _));
        let mut d = _mm_set_epi64x(lf as i64, counter as i64);
        macro_rules! half {
            ($s:expr, $i:expr, $r1:expr, $r2:expr) => {
                let x = _mm_setr_epi32(m[$s[$i]], m[$s[$i + 2]], m[$s[$i + 4]], m[$s[$i + 6]]);
                a = _mm_add_epi32(_mm_add_epi32(a, x), b);
                d = _mm_ror_epi32(_mm_xor_si128(d, a), $r1);
                c = _mm_add_epi32(c, d);
                b = _mm_ror_epi32(_mm_xor_si128(b, c), $r2);
            };
        }
        macro_rules! round {
            ($r:expr) => {
                half!(lanes::SCHED[$r], 0, 16, 12);
                half!(lanes::SCHED[$r], 1, 8, 7);
                (b, c, d) = (_mm_shuffle_epi32(b, 0x39), _mm_shuffle_epi32(c, 0x4e), _mm_shuffle_epi32(d, 0x93));
                half!(lanes::SCHED[$r], 8, 16, 12);
                half!(lanes::SCHED[$r], 9, 8, 7);
                (b, c, d) = (_mm_shuffle_epi32(b, 0x93), _mm_shuffle_epi32(c, 0x4e), _mm_shuffle_epi32(d, 0x39));
            };
        }
        round!(0);
        round!(1);
        round!(2);
        round!(3);
        round!(4);
        round!(5);
        round!(6);
        std::mem::transmute([_mm_xor_si128(a, c), _mm_xor_si128(b, d), _mm_xor_si128(c, k0), _mm_xor_si128(d, k1)])
    }
}

/// The counter of a keyed call: a prefix that no other call has, the kind, a number and an index or nonce.
pub const fn counter(kind: u64, n: usize, i: usize) -> u64 {
    (0xe0b1_0000 + 256 * kind + n as u64) << 32 | i as u64
}

pub fn call(kind: u64, n: usize, i: usize, key: &Word, m: &Block) -> Block {
    compress(key, m, counter(kind, n, i), KEYED)
}

/// Keyed calls with indices first .. first + count; input gives the key and the block of each.
pub fn calls(kind: u64, n: usize, first: usize, count: usize, input: impl Fn(usize) -> (Word, Block)) -> Vec<Block> {
    let mut out = Vec::with_capacity(count + 15);
    for base in (first..first + count).step_by(16) {
        unsafe {
            let (mut k, mut m) = ([[0u64; 8]; 16], [[0u64; 8]; 16]);
            for j in 0..16.min(first + count - base) {
                let x = input(base + j);
                k[j][..4].copy_from_slice(&x.0);
                m[j] = x.1;
            }
            let (mut k, mut m): ([lanes::V; 16], [lanes::V; 16]) = (std::mem::transmute(k), std::mem::transmute(m));
            lanes::transpose16(&mut k);
            lanes::transpose16(&mut m);
            let (lo, hi) = lanes::tw16(counter(kind, n, base));
            let mut o = lanes::compress16(k[..8].try_into().unwrap(), &m, lo, hi);
            lanes::transpose16(&mut o);
            out.extend(std::mem::transmute::<_, [Block; 16]>(o));
        }
    }
    out.truncate(count);
    out
}

/// True if the low bits of the last four bytes are zero.
pub fn ground(y: &Block, bits: u32) -> bool {
    y[7] >> 32 & ((1 << bits) - 1) == 0
}

/// The least nonce below 2^(bits + 7) whose call is ground.
pub fn grind(kind: u64, n: usize, key: &Word, m: &Block, bits: u32) -> Option<(u32, Block)> {
    unsafe {
        let k = lanes::bcast(key);
        let w: [i32; 16] = std::mem::transmute(*m);
        let w = w.map(|x| _mm512_set1_epi32(x));
        for base in (0..1usize << (bits + 7)).step_by(16) {
            let (lo, hi) = lanes::tw16(counter(kind, n, base));
            let hit = _mm512_testn_epi32_mask(lanes::compress16(&k, &w, lo, hi)[15], _mm512_set1_epi32((1 << bits) - 1));
            if hit != 0 {
                let i = base + hit.trailing_zeros() as usize;
                return Some((i as u32, call(kind, n, i, key, m)));
            }
        }
    }
    None
}

pub fn low(y: &Block) -> Word {
    [y[0], y[1], y[2], y[3]]
}

pub fn pair(a: &Word, b: &Word) -> Block {
    [a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]]
}

/// The network and chain that the ledger's hash is tied to.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Chain {
    pub net: u64,
    pub id: Word,
}

impl Chain {
    /// the test chain of the Lean model
    pub const TEST: Chain =
        Chain { net: 1, id: [0x7b9f63c379b33d6e, 0xaf0633173b0a8b7b, 0xf3f2ced6147cd6dc, 0x3d972ce00c5f1d9a] };
    /// the chaining value after the tag block
    pub fn tag(&self, t: u64) -> Word {
        low(&compress(&IV, &pair(&[0x00687361682d7170, 0, t, self.net], &self.id), 0, 64 | 1 << 32))
    }
    /// BLAKE3 of the tag block and 1 to 30 words
    pub fn hash(&self, t: u64, x: &[Word]) -> Word {
        assert!((1..=30).contains(&x.len()));
        let last = (x.len() - 1) / 2;
        x.chunks(2).enumerate().fold(self.tag(t), |cv, (i, b)| {
            let flags = if i == last { 10 } else { 0 };
            low(&compress(&cv, &pair(&b[0], b.get(1).unwrap_or(&[0; 4])), 0, 32 * b.len() as u64 | flags << 32))
        })
    }
}

pub fn bytes(w: &[u64]) -> Vec<u8> {
    w.iter().flat_map(|x| x.to_le_bytes()).collect()
}

pub fn words(b: &[u8]) -> Vec<u64> {
    b.chunks_exact(8).map(|x| u64::from_le_bytes(x.try_into().unwrap())).collect()
}

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
