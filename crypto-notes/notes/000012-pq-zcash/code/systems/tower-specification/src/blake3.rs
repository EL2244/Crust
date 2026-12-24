//! BLAKE3's compression function, once or on 16 lanes, and the hash of a string of words or bytes.
//! The lanes are plain arrays, which the compiler turns into vector code where the machine has it.
use crate::word::*;

pub const IV: W = [0xBB67AE856A09E667, 0xA54FF53A3C6EF372, 0x9B05688C510E527F, 0x5BE0CD191F83D9AB];
const IV32: [u32; 4] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A];
pub const START: u32 = 1;
pub const END: u32 = 2;
pub const PARENT: u32 = 4;
pub const ROOT: u32 = 8;
pub const KEYED: u32 = 16;

const PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const fn schedule() -> [[usize; 16]; 7] {
    let mut s = [[0; 16]; 7];
    let mut r = 0;
    while r < 7 {
        let mut i = 0;
        while i < 16 {
            s[r][i] = if r == 0 { i } else { s[r - 1][PERM[i]] };
            i += 1;
        }
        r += 1;
    }
    s
}
const SCHEDULE: [[usize; 16]; 7] = schedule();

/// What a round needs of a state word: a single u32, or one for each lane.
trait Cell: Copy {
    fn add(self, o: Self) -> Self;
    fn xor(self, o: Self) -> Self;
    fn ror<const K: u32>(self) -> Self;
}
impl Cell for u32 {
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        self.wrapping_add(o)
    }
    #[inline(always)]
    fn xor(self, o: Self) -> Self {
        self ^ o
    }
    #[inline(always)]
    fn ror<const K: u32>(self) -> Self {
        self.rotate_right(K)
    }
}

pub const LANES: usize = 16;
/// One 32-bit word in each lane.
pub type Lanes = [u32; LANES];
impl Cell for Lanes {
    #[inline(always)]
    fn add(mut self, o: Self) -> Self {
        for i in 0..LANES {
            self[i] = self[i].wrapping_add(o[i]);
        }
        self
    }
    #[inline(always)]
    fn xor(mut self, o: Self) -> Self {
        for i in 0..LANES {
            self[i] ^= o[i];
        }
        self
    }
    #[inline(always)]
    fn ror<const K: u32>(mut self) -> Self {
        for i in 0..LANES {
            self[i] = self[i].rotate_right(K);
        }
        self
    }
}

#[inline(always)]
fn rounds<T: Cell>(v: &mut [T; 16], m: &[T; 16]) {
    macro_rules! g {
        ($r:expr, $i:expr, $a:expr, $b:expr, $c:expr, $d:expr) => {
            v[$a] = v[$a].add(v[$b]).add(m[SCHEDULE[$r][2 * $i]]);
            v[$d] = v[$d].xor(v[$a]).ror::<16>();
            v[$c] = v[$c].add(v[$d]);
            v[$b] = v[$b].xor(v[$c]).ror::<12>();
            v[$a] = v[$a].add(v[$b]).add(m[SCHEDULE[$r][2 * $i + 1]]);
            v[$d] = v[$d].xor(v[$a]).ror::<8>();
            v[$c] = v[$c].add(v[$d]);
            v[$b] = v[$b].xor(v[$c]).ror::<7>();
        };
    }
    macro_rules! round {
        ($($r:expr),*) => { $(
            g!($r, 0, 0, 4, 8, 12);
            g!($r, 1, 1, 5, 9, 13);
            g!($r, 2, 2, 6, 10, 14);
            g!($r, 3, 3, 7, 11, 15);
            g!($r, 4, 0, 5, 10, 15);
            g!($r, 5, 1, 6, 11, 12);
            g!($r, 6, 2, 7, 8, 13);
            g!($r, 7, 3, 4, 9, 14);
        )* };
    }
    round!(0, 1, 2, 3, 4, 5, 6);
}

#[inline(always)]
pub fn halves<const N: usize, const M: usize>(x: &[u64; N]) -> [u32; M] {
    std::array::from_fn(|i| (x[i / 2] >> (32 * (i % 2))) as u32)
}

/// The 64-byte output block of one compression, as eight limbs.
#[inline]
pub fn compress_wide(cv: &W, block: &[u64; 8], counter: u64, len: u32, flags: u32) -> [u64; 8] {
    let k: [u32; 8] = halves(cv);
    let m: [u32; 16] = halves(block);
    let mut v = [
        k[0], k[1], k[2], k[3], k[4], k[5], k[6], k[7], IV32[0], IV32[1], IV32[2], IV32[3],
        counter as u32, (counter >> 32) as u32, len, flags,
    ];
    rounds(&mut v, &m);
    let o = |i: usize| if i < 8 { v[i] ^ v[i + 8] } else { v[i] ^ k[i - 8] } as u64;
    std::array::from_fn(|i| o(2 * i) | o(2 * i + 1) << 32)
}

/// The low half of the output block: a chaining value or a 32-byte hash.
#[inline]
pub fn compress(cv: &W, p: &W, q: &W, counter: u64, len: u32, flags: u32) -> W {
    let o = compress_wide(cv, &[p[0], p[1], p[2], p[3], q[0], q[1], q[2], q[3]], counter, len, flags);
    [o[0], o[1], o[2], o[3]]
}

/// 16 compressions; the counters are below 2^32. Returns the 16 output words of each lane.
#[inline]
pub fn compress_lanes(cv: &[Lanes; 8], m: &[Lanes; 16], counter: Lanes, len: u32, flags: u32) -> [Lanes; 16] {
    let s = |x: u32| [x; LANES];
    let mut v = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], s(IV32[0]), s(IV32[1]), s(IV32[2]), s(IV32[3]),
        counter, s(0), s(len), s(flags),
    ];
    rounds(&mut v, m);
    let mut o = v;
    for i in 0..8 {
        o[i] = v[i].xor(v[i + 8]);
        o[i + 8] = v[i + 8].xor(cv[i]);
    }
    o
}

pub fn broadcast(w: &W) -> [Lanes; 8] {
    halves::<4, 8>(w).map(|x| [x; LANES])
}

/// The rest of one chunk, from chaining value cv. `first` is START if no block came before, `last` the flags of the last block.
pub fn chunk(mut cv: W, mut first: u32, last: u32, counter: u64, mut data: &[u8]) -> W {
    while data.len() > 64 {
        cv = compress(&cv, &from_bytes(&data[..32]), &from_bytes(&data[32..64]), counter, 64, first);
        first = 0;
        data = &data[64..];
    }
    let cut = data.len().min(32);
    compress(&cv, &from_bytes(&data[..cut]), &from_bytes(&data[cut..]), counter, data.len() as u32, first | last)
}

fn subtree(data: &[u8], counter: u64, root: u32) -> W {
    if data.len() <= 1024 {
        return chunk(IV, START, END | root, counter, data);
    }
    let chunks = 1usize << ((data.len() - 1) / 1024).ilog2();
    let (l, r) = data.split_at(1024 * chunks);
    compress(&IV, &subtree(l, counter, 0), &subtree(r, counter + chunks as u64, 0), 0, 64, PARENT | root)
}

/// BLAKE3-256 of a byte string.
pub fn hash(data: &[u8]) -> W {
    subtree(data, 0, ROOT)
}

pub fn hash_words(xs: &[W]) -> W {
    hash(&xs.iter().flat_map(to_bytes).collect::<Vec<u8>>())
}
