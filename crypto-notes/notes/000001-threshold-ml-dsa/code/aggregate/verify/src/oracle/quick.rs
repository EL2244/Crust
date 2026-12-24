//! The calls from saved states, with eight or four states at once.
use crate::oracle::SALT_WORDS;
use crate::oracle::Stream;
use aggregate_hash::Blocks;
use aggregate_hash::Lone;
use aggregate_hash::One;
use aggregate_hash::Strings;
use aggregate_hash::Words;
use aggregate_hash::frame;
use aggregate_hash::frame::Start;
use aggregate_hash::frame::tree_tail;
use aggregate_hash::sha512::compress;
use aggregate_hash::stream_block;
use aggregate_hash::tree_call_from;
use alloc::vec::Vec;
use core::arch::x86_64::*;

pub(crate) fn list_id(words: &[u64]) -> [u64; 8] {
    aggregate_hash::list_id(&Single, words)
}
pub(crate) fn list_salt(version: u8, trs: &[u64]) -> [u64; SALT_WORDS] {
    aggregate_hash::list_salt(&Single, version, trs)
}
pub(crate) fn any_id(trs: &[u64]) -> [u64; 8] {
    aggregate_hash::any_id(&Single, trs)
}
pub(crate) fn any_salt() -> [u64; SALT_WORDS] {
    aggregate_hash::any_salt(&Single)
}
pub(crate) fn statement_key(class: u8, words: &[u64]) -> [u64; 8] {
    aggregate_hash::statement_key(&Single, Strings::Outer, class, words)
}
pub(crate) fn streams(stream: Stream, addresses: &[u64; 8], count: usize, out: &mut [[u64; 8]]) {
    let (f, mut body) = (Eight(u8::MAX >> (8 - count.max(1))), [*addresses; SALT_WORDS + 1]);
    let (start, words) = match stream {
        Stream::Matrix => (&frame::MATRIX_START, 1),
        Stream::RingPair => (&frame::RING_PAIR_START, 1),
        Stream::AnyPair(salt) => {
            for i in 0..SALT_WORDS {
                body[i] = [salt[i]; 8]
            }
            (&frame::ANY_PAIR_START, SALT_WORDS + 1)
        }
    };
    for (j, block) in out.as_chunks_mut().0.iter_mut().enumerate() {
        *block = stream_block(&f, start, j as u32, &body[..words])
    }
}

/// Whether this processor's forms give the words of module plain, on a key, two rounds and two heights of a
/// tree.
pub(crate) fn forms_agree() -> bool {
    use crate::oracle::plain;
    let words: Vec<u64> = (1..=360u64).map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15)).collect();
    let key = statement_key(3, &words[..40]);
    let (mut a, mut b) = (Chain::keyed(&key, 3), plain::Chain::keyed(&key, 3));
    let mut same = key == plain::statement_key(3, &words[..40]);
    for m in [5, 33] {
        a.absorb_words(&words[..m]);
        b.absorb_words(&words[..m]);
        same &= (0..40).all(|_| a.squeeze() == b.squeeze())
    }
    for (height, width, count) in [(0, 40, 9), (1, 8, 3)] {
        same &= a.placed((1, height), width, &words[..count], &words)
            == b.placed((1, height), width, &words[..count], &words)
    }
    same
}

pub(crate) struct Chain(aggregate_hash::Chain<Single>);
impl Chain {
    pub(crate) fn keyed(key: &[u64; 8], class: u8) -> Self {
        Self(aggregate_hash::Chain::keyed(Single, Strings::Outer, key, class))
    }
    pub(crate) fn absorb(&mut self, w: u64) {
        self.0.absorb(w)
    }
    pub(crate) fn absorb_words(&mut self, words: &[u64]) {
        self.0.absorb_words(words)
    }
    pub(crate) fn squeeze(&mut self) -> u64 {
        #[cfg(test)]
        if let Some(word) = super::tests::planted() {
            self.0.squeeze();
            return word;
        }
        self.0.squeeze()
    }
    pub(crate) fn placed(&self, at: (u8, u8), words: usize, index: &[u64], rows: &[u64]) -> Vec<[u64; 4]> {
        placed(self.0.tree_start(), at, words, index, rows)
    }
    pub(crate) fn placed_level3(
        &self,
        at: (u8, u8),
        words: usize,
        index: &[u64],
        rows: &[u64],
    ) -> Vec<[u64; 6]> {
        placed(self.0.tree_start(), at, words, index, rows)
    }
}
fn placed<const N: usize>(
    state: &Start,
    (tree, height): (u8, u8),
    words: usize,
    index: &[u64],
    rows: &[u64],
) -> Vec<[u64; N]> {
    let n = index.len();
    let (mut out, mut from) = (Vec::with_capacity(n), 0);
    while from < n {
        // The last input fills the states that are left over.
        let live = (n - from).min(8);
        let (mut start, mut place) = ([0; 8], [0; 8]);
        for l in 0..8 {
            let j = from + l.min(live - 1);
            start[l] = j * words;
            place[l] = tree_tail(tree, height, index[j] as u32)
        }
        let get = |k: usize| start.map(|at| rows[at + k]);
        let d = tree_call_from::<_, N>(&Eight(u8::MAX >> (8 - live)), state, words, get, place);
        for l in 0..live {
            out.push(d.map(|w| w[l]))
        }
        from += live
    }
    out
}

/// One state. In vector registers four blocks cost as much as one.
#[derive(Clone, Copy)]
struct Single;
impl Blocks for Single {
    type V = u64;
    #[inline(always)]
    fn all(&self, x: u64) -> u64 {
        x
    }
    #[inline(always)]
    fn mix(&self, a: u64, b: u64) -> u64 {
        a ^ b
    }
    #[inline(always)]
    fn turn(&self, a: u64) -> u64 {
        a.swap_bytes()
    }
    fn compress(&self, h: &mut [u64; 8], block: &[u64; 16]) {
        if crate::keccak::narrow_vectors() {
            // SAFETY: the processor executes AVX-512 F and VL, and the system saves their registers.
            return unsafe { one(h, block) };
        }
        One.compress(h, block)
    }
}
impl Lone for Single {
    fn at_once(&self) -> usize {
        if crate::keccak::path() >= 2 { 4 } else { 1 }
    }
    fn each(&self, h: &[u64; 8], blocks: &[[u64; 16]; 4], n: usize) -> [[u64; 8]; 4] {
        if crate::keccak::narrow_vectors() {
            // SAFETY: as in compress.
            unsafe { each_vl(h, blocks) }
        } else if crate::keccak::path() >= 2 {
            // SAFETY: paths 2 and 3 hold only where the processor executes AVX2.
            unsafe { each_avx2(h, blocks) }
        } else {
            One.each(h, blocks, n)
        }
    }
}
/// Eight states, of which the mask names those in use.
struct Eight(u8);
type Row = [u64; 8];
impl Blocks for Eight {
    type V = Row;
    #[inline(always)]
    fn all(&self, x: u64) -> Row {
        [x; 8]
    }
    #[inline(always)]
    fn mix(&self, a: Row, b: Row) -> Row {
        core::array::from_fn(|l| a[l] ^ b[l])
    }
    #[inline(always)]
    fn turn(&self, a: Row) -> Row {
        a.map(u64::swap_bytes)
    }
    fn compress(&self, h: &mut [Row; 8], block: &[Row; 16]) {
        match crate::keccak::path() {
            // SAFETY: path 3 holds only where the processor executes AVX-512 F and the system saves its
            // registers.
            3 if self.0 > 1 => unsafe { eight(h, block) },
            2 if self.0 > 1 => {
                for half in 0..2 {
                    if self.0 >> (4 * half) & 15 != 0 {
                        // SAFETY: path 2 holds only where the processor executes AVX2; 4 half is 0 or 4.
                        unsafe { four(h, block, 4 * half) }
                    }
                }
            }
            _ => {
                for l in 0..8 {
                    if self.0 >> l & 1 == 1 {
                        let mut one = h.map(|w| w[l]);
                        Single.compress(&mut one, &block.map(|w| w[l]));
                        for i in 0..8 {
                            h[i][l] = one[i]
                        }
                    }
                }
            }
        }
    }
}
#[derive(Clone, Copy)]
struct Z(__m512i);
#[derive(Clone, Copy)]
struct Y(__m256i);
/// Four words under AVX-512 VL.
#[derive(Clone, Copy)]
struct Yv(__m256i);
#[derive(Clone, Copy)]
struct X(__m128i);
// SAFETY (each block): a value of this type is made only in a function that enables its instructions, and
// they touch registers alone.
impl Words for Z {
    #[inline(always)]
    fn all(x: u64) -> Self {
        Self(unsafe { _mm512_set1_epi64(x as i64) })
    }
    #[inline(always)]
    fn add(self, b: Self) -> Self {
        Self(unsafe { _mm512_add_epi64(self.0, b.0) })
    }
    #[inline(always)]
    fn xor3(self, b: Self, c: Self) -> Self {
        Self(unsafe { _mm512_ternarylogic_epi64::<0x96>(self.0, b.0, c.0) })
    }
    #[inline(always)]
    fn rol<const L: i32, const R: i32>(self) -> Self {
        Self(unsafe { _mm512_rol_epi64::<L>(self.0) })
    }
    #[inline(always)]
    fn shr6(self) -> Self {
        Self(unsafe { _mm512_srli_epi64::<6>(self.0) })
    }
    #[inline(always)]
    fn shr7(self) -> Self {
        Self(unsafe { _mm512_srli_epi64::<7>(self.0) })
    }
    #[inline(always)]
    fn ch(self, b: Self, c: Self) -> Self {
        Self(unsafe { _mm512_ternarylogic_epi64::<0xca>(self.0, b.0, c.0) })
    }
    #[inline(always)]
    fn maj(self, b: Self, c: Self) -> Self {
        Self(unsafe { _mm512_ternarylogic_epi64::<0xe8>(self.0, b.0, c.0) })
    }
}
// SAFETY (each block): a value of this type is made only in a function that enables its instructions, and
// they touch registers alone.
impl Words for Y {
    #[inline(always)]
    fn all(x: u64) -> Self {
        Self(unsafe { _mm256_set1_epi64x(x as i64) })
    }
    #[inline(always)]
    fn add(self, b: Self) -> Self {
        Self(unsafe { _mm256_add_epi64(self.0, b.0) })
    }
    #[inline(always)]
    fn xor3(self, b: Self, c: Self) -> Self {
        Self(unsafe { _mm256_xor_si256(self.0, _mm256_xor_si256(b.0, c.0)) })
    }
    #[inline(always)]
    fn rol<const L: i32, const R: i32>(self) -> Self {
        Self(unsafe { _mm256_or_si256(_mm256_slli_epi64::<L>(self.0), _mm256_srli_epi64::<R>(self.0)) })
    }
    #[inline(always)]
    fn shr6(self) -> Self {
        Self(unsafe { _mm256_srli_epi64::<6>(self.0) })
    }
    #[inline(always)]
    fn shr7(self) -> Self {
        Self(unsafe { _mm256_srli_epi64::<7>(self.0) })
    }
    #[inline(always)]
    fn ch(self, b: Self, c: Self) -> Self {
        Self(unsafe { _mm256_xor_si256(c.0, _mm256_and_si256(self.0, _mm256_xor_si256(b.0, c.0))) })
    }
    #[inline(always)]
    fn maj(self, b: Self, c: Self) -> Self {
        Self(unsafe {
            _mm256_xor_si256(b.0, _mm256_and_si256(_mm256_xor_si256(self.0, b.0), _mm256_xor_si256(b.0, c.0)))
        })
    }
}
// SAFETY (each block): as for Z.
impl Words for Yv {
    #[inline(always)]
    fn all(x: u64) -> Self {
        Self(unsafe { _mm256_set1_epi64x(x as i64) })
    }
    #[inline(always)]
    fn add(self, b: Self) -> Self {
        Self(unsafe { _mm256_add_epi64(self.0, b.0) })
    }
    #[inline(always)]
    fn xor3(self, b: Self, c: Self) -> Self {
        Self(unsafe { _mm256_ternarylogic_epi64::<0x96>(self.0, b.0, c.0) })
    }
    #[inline(always)]
    fn rol<const L: i32, const R: i32>(self) -> Self {
        Self(unsafe { _mm256_rol_epi64::<L>(self.0) })
    }
    #[inline(always)]
    fn shr6(self) -> Self {
        Self(unsafe { _mm256_srli_epi64::<6>(self.0) })
    }
    #[inline(always)]
    fn shr7(self) -> Self {
        Self(unsafe { _mm256_srli_epi64::<7>(self.0) })
    }
    #[inline(always)]
    fn ch(self, b: Self, c: Self) -> Self {
        Self(unsafe { _mm256_ternarylogic_epi64::<0xca>(self.0, b.0, c.0) })
    }
    #[inline(always)]
    fn maj(self, b: Self, c: Self) -> Self {
        Self(unsafe { _mm256_ternarylogic_epi64::<0xe8>(self.0, b.0, c.0) })
    }
}
// SAFETY (each block): as for Z.
impl Words for X {
    #[inline(always)]
    fn all(x: u64) -> Self {
        Self(unsafe { _mm_set1_epi64x(x as i64) })
    }
    #[inline(always)]
    fn add(self, b: Self) -> Self {
        Self(unsafe { _mm_add_epi64(self.0, b.0) })
    }
    #[inline(always)]
    fn xor3(self, b: Self, c: Self) -> Self {
        Self(unsafe { _mm_ternarylogic_epi64::<0x96>(self.0, b.0, c.0) })
    }
    #[inline(always)]
    fn rol<const L: i32, const R: i32>(self) -> Self {
        Self(unsafe { _mm_rol_epi64::<L>(self.0) })
    }
    #[inline(always)]
    fn shr6(self) -> Self {
        Self(unsafe { _mm_srli_epi64::<6>(self.0) })
    }
    #[inline(always)]
    fn shr7(self) -> Self {
        Self(unsafe { _mm_srli_epi64::<7>(self.0) })
    }
    #[inline(always)]
    fn ch(self, b: Self, c: Self) -> Self {
        Self(unsafe { _mm_ternarylogic_epi64::<0xca>(self.0, b.0, c.0) })
    }
    #[inline(always)]
    fn maj(self, b: Self, c: Self) -> Self {
        Self(unsafe { _mm_ternarylogic_epi64::<0xe8>(self.0, b.0, c.0) })
    }
}
/// One block into one state.
///
/// # Safety
/// The processor executes AVX-512 F and VL, and the operating system saves their registers.
#[target_feature(enable = "avx512f,avx512vl")]
unsafe fn one(h: &mut [u64; 8], block: &[u64; 16]) {
    let (mut s, mut w) = ([X(_mm_setzero_si128()); 8], [X(_mm_setzero_si128()); 16]);
    for i in 0..16 {
        w[i] = X(_mm_cvtsi64_si128(block[i] as i64))
    }
    for i in 0..8 {
        s[i] = X(_mm_cvtsi64_si128(h[i] as i64))
    }
    compress(&mut s, &w);
    for i in 0..8 {
        h[i] = _mm_cvtsi128_si64(s[i].0) as u64
    }
}
/// Four blocks from one state, in a type of four words.
macro_rules! each {
    ($name:ident, $features:literal, $four:ident) => {
        /// # Safety
        /// The processor executes the instructions that the attribute names, and the operating system saves
        /// their registers.
        #[target_feature(enable = $features)]
        unsafe fn $name(h: &[u64; 8], b: &[[u64; 16]; 4]) -> [[u64; 8]; 4] {
            let (mut s, mut w) = ([$four(_mm256_setzero_si256()); 8], [$four(_mm256_setzero_si256()); 16]);
            for i in 0..16 {
                w[i] =
                    $four(_mm256_set_epi64x(b[3][i] as i64, b[2][i] as i64, b[1][i] as i64, b[0][i] as i64))
            }
            for i in 0..8 {
                s[i] = $four(_mm256_set1_epi64x(h[i] as i64))
            }
            compress(&mut s, &w);
            let (mut out, mut four) = ([[0; 8]; 4], [0u64; 4]);
            for i in 0..8 {
                // SAFETY: the array has the 32 bytes that an unaligned store touches.
                unsafe { _mm256_storeu_si256(four.as_mut_ptr().cast(), s[i].0) }
                for l in 0..4 {
                    out[l][i] = four[l]
                }
            }
            out
        }
    };
}
each!(each_vl, "avx2,avx512f,avx512vl", Yv);
each!(each_avx2, "avx2", Y);
/// One block into each of eight states.
///
/// # Safety
/// The processor executes AVX-512 F, and the operating system saves its registers.
#[target_feature(enable = "avx512f")]
unsafe fn eight(h: &mut [Row; 8], block: &[Row; 16]) {
    let (mut s, mut w) = ([Z(_mm512_setzero_si512()); 8], [Z(_mm512_setzero_si512()); 16]);
    // SAFETY: each row has eight words, the 64 bytes that an unaligned load or store touches.
    unsafe {
        for i in 0..16 {
            w[i] = Z(_mm512_loadu_si512(block[i].as_ptr().cast()))
        }
        for i in 0..8 {
            s[i] = Z(_mm512_loadu_si512(h[i].as_ptr().cast()))
        }
        compress(&mut s, &w);
        for i in 0..8 {
            _mm512_storeu_si512(h[i].as_mut_ptr().cast(), s[i].0)
        }
    }
}
/// One block into each of four states from at on.
///
/// # Safety
/// The processor executes AVX2, the operating system saves its registers, and at is 0 or 4.
#[target_feature(enable = "avx2")]
unsafe fn four(h: &mut [Row; 8], block: &[Row; 16], at: usize) {
    let (mut s, mut w) = ([Y(_mm256_setzero_si256()); 8], [Y(_mm256_setzero_si256()); 16]);
    // SAFETY: four words from word 0 or 4 lie within a row of eight.
    unsafe {
        for i in 0..16 {
            w[i] = Y(_mm256_loadu_si256(block[i][at..].as_ptr().cast()))
        }
        for i in 0..8 {
            s[i] = Y(_mm256_loadu_si256(h[i][at..].as_ptr().cast()))
        }
        compress(&mut s, &w);
        for i in 0..8 {
            _mm256_storeu_si256(h[i][at..].as_mut_ptr().cast(), s[i].0)
        }
    }
}
