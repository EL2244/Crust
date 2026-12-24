//! Each load, store and gather on heap blocks that hold just the bytes which it may touch. Under Miri, an access
//! outside a block, to a byte that was never written or at an address that lacks its alignment fails the run.
//! The streaming store is a plain one there.
//! MIRIFLAGS="-Zmiri-symbolic-alignment-check -Zmiri-permissive-provenance" cargo +nightly miri test -p aggregate-simd --test bounds
#![allow(unsafe_code)]
use aggregate_simd::emu::*;
use core::array::from_fn;
use core::mem::MaybeUninit;

/// Byte i of the bytes 1, 2 and so on.
fn byte(i: usize) -> u8 {
    i as u8 + 1
}
fn counted<const N: usize>() -> [u8; N] {
    from_fn(byte)
}
/// The same bits as another type of vector or array of numbers.
fn cast<A: Copy, B: Copy>(a: A) -> B {
    const { assert!(size_of::<A>() == size_of::<B>()) };
    // SAFETY: the sizes are equal, and the tests pass only types of which each bit pattern is a value.
    unsafe { core::mem::transmute_copy(&a) }
}
/// Masks on n places: none, all, each head, each tail, each single place, and every other place.
fn masks(n: u32) -> Vec<u64> {
    let all = u64::MAX >> (64 - n);
    let each = (0..n).flat_map(|i| [all >> i, all << i & all, 1 << i]);
    each.chain([0, all & 0x5555_5555_5555_5555, all & 0xaaaa_aaaa_aaaa_aaaa]).collect()
}
/// A vector of N bytes in memory, of which only the span from the first to the last place of a mask lies in a block.
/// Places have SIZE bytes, and those that the mask leaves out are never written.
struct Span<const N: usize, const SIZE: usize> {
    mask: u64,
    block: Box<[MaybeUninit<u8>]>,
}
impl<const N: usize, const SIZE: usize> Span<N, SIZE> {
    fn new(mask: u64) -> Self {
        let places = if mask == 0 { 0 } else { 64 - mask.leading_zeros() - mask.trailing_zeros() };
        Self { mask, block: Box::new_uninit_slice(SIZE * places as usize) }
    }
    fn first(&self) -> usize {
        if self.mask == 0 { 0 } else { SIZE * self.mask.trailing_zeros() as usize }
    }
    fn set(&self, byte: usize) -> bool {
        self.mask >> (byte / SIZE) & 1 == 1
    }
    /// The address of place 0, which may lie before the block.
    fn at<T>(&mut self) -> *mut T {
        self.block.as_mut_ptr().wrapping_sub(self.first()).cast()
    }
    /// The counted bytes at the places of the mask, and zeros at the others.
    fn want(&self) -> [u8; N] {
        from_fn(|i| if self.set(i) { byte(i) } else { 0 })
    }
    fn filled(mut self) -> Self {
        for i in (0..N).filter(|i| self.mask >> (i / SIZE) & 1 == 1) {
            let at = i - self.first();
            self.block[at].write(byte(i));
        }
        self
    }
    /// Requires that a store writes the counted bytes at the places of the mask, and touches no other byte.
    fn stored<T>(mut self, store: impl Fn(*mut T)) {
        store(Self::new(self.mask).at());
        self.block.fill(MaybeUninit::new(0xee));
        let span = self.first()..self.first() + self.block.len();
        let others: Vec<usize> = span.filter(|i| !self.set(*i)).collect();
        let at = self.at::<u8>();
        // SAFETY: these bytes lie in the block and are written. Under Miri an access by the store ends their borrows.
        let others: Vec<&mut u8> = others.into_iter().map(|i| unsafe { &mut *at.wrapping_add(i) }).collect();
        store(at.cast());
        others.into_iter().for_each(|x| *x |= 0xee);
        for (i, x) in (self.first()..).zip(&self.block) {
            // SAFETY: the fill above wrote each byte.
            assert_eq!(unsafe { x.assume_init() }, if self.set(i) { byte(i) } else { 0xee })
        }
    }
}

#[test]
fn whole_vectors() {
    let (b8, b16, b32, b64) = (counted::<8>(), counted::<16>(), counted::<32>(), counted::<64>());
    let (h8, h16, mut h32, mut h64) = (Box::new(b8), Box::new(b16), Box::new(b32), Box::new(b64));
    let (mut a32, mut a64) = (Box::new(cast::<_, __m256i>(b32)), Box::new(cast::<_, __m512i>(b64)));
    let (zero32, zero64) = (cast([0u8; 32]), cast([0u8; 64]));
    // SAFETY: each block has the bytes that its call reads or writes, a32 and a64 are aligned to their sizes, and the
    // fence follows the streaming store.
    unsafe {
        assert_eq!(cast::<_, [u8; 16]>(_mm_loadu_si128(h16.as_ptr().cast())), b16);
        assert_eq!(cast::<_, [[u8; 8]; 2]>(_mm_loadl_epi64(h8.as_ptr().cast())), [b8, [0; 8]]);
        assert_eq!(cast::<_, [u8; 32]>(_mm256_loadu_si256(h32.as_ptr().cast())), b32);
        assert_eq!(cast::<_, [u8; 32]>(_mm256_load_si256(&*a32)), b32);
        assert_eq!(cast::<_, [u8; 64]>(_mm512_loadu_si512(h64.as_ptr().cast())), b64);
        assert_eq!(cast::<_, [u8; 64]>(_mm512_loadu_pd(h64.as_ptr().cast())), b64);
        assert_eq!(cast::<_, [u8; 64]>(_mm512_load_si512(&*a64)), b64);
        _mm256_storeu_si256(h32.as_mut_ptr().cast(), zero32);
        _mm256_store_si256(&mut *a32, zero32);
        _mm512_storeu_si512(h64.as_mut_ptr().cast(), zero64);
        assert!(*h32 == [0; 32] && cast::<_, [u8; 32]>(*a32) == [0; 32] && *h64 == [0; 64]);
        _mm512_storeu_pd(h64.as_mut_ptr().cast(), cast(b64));
        _mm512_stream_si512(&mut *a64, zero64);
        _mm_sfence();
        assert!(*h64 == b64 && cast::<_, [u8; 64]>(*a64) == [0; 64])
    }
}

#[test]
fn masked_vectors() {
    let all = cast(counted::<64>());
    // SAFETY: the places of each mask lie in its block, and they are written before a load.
    unsafe {
        for k in masks(32) {
            let mut s = Span::<32, 1>::new(k).filled();
            assert_eq!(cast::<_, [u8; 32]>(_mm256_maskz_loadu_epi8(k as u32, s.at())), s.want())
        }
        for k in masks(64) {
            let mut s = Span::<64, 1>::new(k).filled();
            assert_eq!(cast::<_, [u8; 64]>(_mm512_maskz_loadu_epi8(k, s.at())), s.want());
            s.stored(|at| _mm512_mask_storeu_epi8(at, k, all))
        }
        for k in 0..256 {
            let mut s = Span::<64, 8>::new(k).filled();
            assert_eq!(cast::<_, [u8; 64]>(_mm512_maskz_loadu_epi64(k as u8, s.at())), s.want());
            s.stored(|at| _mm512_mask_storeu_epi64(at, k as u8, all))
        }
    }
}

/// Gathers from the middle of a block of 64 bytes reach its first and its last byte.
fn gathers_at<const SCALE: i32>() {
    let block = Box::new(counted::<64>());
    let middle = block.as_ptr().wrapping_add(32);
    let steps = |size: i32| [-32, 32 - size, 0, -8, 8, -16, 16, -24].map(|bytes| bytes / SCALE);
    let at = |step: i32| (32 + step * SCALE) as usize;
    let fours = steps(4).map(|x| *block[at(x)..].first_chunk::<4>().unwrap());
    let eights = steps(8).map(|x| *block[at(x)..].first_chunk::<8>().unwrap());
    // SAFETY: each address that a lane reads lies in the block with all its bytes. The lanes that a mask leaves out
    // name addresses outside it.
    unsafe {
        let found = _mm256_i32gather_epi32::<SCALE>(middle.cast(), cast(steps(4)));
        assert_eq!(cast::<_, [[u8; 4]; 8]>(found), fours);
        let found = _mm512_i32gather_pd::<SCALE>(cast(steps(8)), middle.cast());
        assert_eq!(cast::<_, [[u8; 8]; 8]>(found), eights);
        let found = _mm512_i64gather_epi64::<SCALE>(cast(steps(8).map(i64::from)), middle.cast());
        assert_eq!(cast::<_, [[u8; 8]; 8]>(found), eights);
        for k in masks(8) {
            let set = |i: usize| k >> i & 1 == 1;
            let steps: [i32; 8] = from_fn(|i| if set(i) { steps(4)[i] } else { i32::MIN + i as i32 });
            let found =
                _mm256_mmask_i32gather_epi32::<SCALE>(cast([9u8; 32]), k as u8, cast(steps), middle.cast());
            assert_eq!(cast::<_, [[u8; 4]; 8]>(found), from_fn(|i| if set(i) { fours[i] } else { [9; 4] }))
        }
    }
}
#[test]
fn gathers() {
    gathers_at::<1>();
    gathers_at::<2>();
    gathers_at::<4>();
    gathers_at::<8>()
}
