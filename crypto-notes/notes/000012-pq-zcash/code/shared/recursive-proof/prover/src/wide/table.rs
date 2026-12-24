//! The table of a wide proof in memory. A tile is 2,048 blocks. Within a tile, each row of the table (two words of every block)
//! is 512 vectors of four blocks, so word p of a row is at position p of that row's polynomial.
use crate::simd::V;

pub const TILE: usize = 2048;

/// Zeroed memory on huge pages, for vectors of words.
pub(crate) struct Buf<T> {
    ptr: *mut T,
    len: usize,
}
unsafe impl<T> Send for Buf<T> {}
unsafe impl<T> Sync for Buf<T> {}
#[cfg(target_os = "linux")]
extern "C" {
    fn madvise(p: *mut u8, n: usize, advice: i32) -> i32;
}
impl<T: Copy> Buf<T> {
    fn layout(len: usize) -> std::alloc::Layout {
        std::alloc::Layout::from_size_align(size_of::<T>() * len.max(1), 1 << 21).unwrap()
    }
    pub fn new(len: usize) -> Buf<T> {
        unsafe {
            let l = Self::layout(len);
            let ptr = std::alloc::alloc(l);
            assert!(!ptr.is_null());
            #[cfg(target_os = "linux")]
            madvise(ptr, l.size(), 14); // MADV_HUGEPAGE
            std::ptr::write_bytes(ptr, 0, l.size());
            Buf { ptr: ptr as _, len }
        }
    }
    /// A pointer to entry i, which may lie past the end if it is only prefetched.
    #[inline(always)]
    pub fn at(&self, i: usize) -> *mut T {
        self.ptr.wrapping_add(i)
    }
    pub fn slice_mut(&mut self) -> &mut [T] {
        unsafe { std::slice::from_raw_parts_mut(self.ptr, self.len) }
    }
}
impl<T> Drop for Buf<T> {
    fn drop(&mut self) {
        let l = std::alloc::Layout::from_size_align(size_of::<T>() * self.len.max(1), 1 << 21).unwrap();
        unsafe { std::alloc::dealloc(self.ptr as _, l) }
    }
}

pub struct Tiles {
    pub rows: usize,
    /// tiles in the shape, and tiles up to the last one in use
    pub cap: usize,
    pub used: usize,
    buf: Buf<V>,
}
impl Tiles {
    pub fn new(rows: usize, cap: usize) -> Tiles {
        assert!((97..128).contains(&rows));
        Tiles { rows, cap, used: 0, buf: Buf::new(cap * (rows * 512 + 8)) }
    }
    #[inline(always)]
    pub fn row(&self, tile: usize, r: usize) -> *mut V {
        self.buf.at(tile * (self.rows * 512 + 8) + r * 512)
    }
    #[inline(always)]
    pub fn vectors(&self, tile: usize, r: usize) -> &[V] {
        assert!(tile < self.used && r < self.rows);
        unsafe { std::slice::from_raw_parts(self.row(tile, r), 512) }
    }
    /// The place of position p of row r.
    #[inline(always)]
    pub fn word(&self, r: usize, p: usize) -> *mut u64 {
        (self.row(p >> 12, r) as *mut u64).wrapping_add(p & 4095)
    }
    /// The word in column 256 u + j.
    #[inline(always)]
    pub fn get(&self, col: u32) -> u64 {
        let (u, j) = ((col >> 8) as usize, (col & 255) as usize);
        assert!(u < self.used * TILE && j < 2 * self.rows);
        unsafe { *self.word(j >> 1, 2 * u + (j & 1)) }
    }
}

#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub fn prefetch<T>(p: *const T) {
    unsafe { std::arch::x86_64::_mm_prefetch::<{ std::arch::x86_64::_MM_HINT_T1 }>(p as _) }
}
#[cfg(not(target_arch = "x86_64"))]
pub use crate::simd::prefetch;

/// Transposes eight by eight words.
#[cfg(all(target_feature = "avx512f", target_feature = "avx512vl", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
#[inline(always)]
pub fn transpose8(a: &mut [V; 8]) {
    use std::arch::x86_64::*;
    unsafe {
        let b: [V; 8] = std::array::from_fn(|i| if i & 1 == 0 { a[i].unpacklo64(a[i + 1]) } else { a[i - 1].unpackhi64(a[i]) });
        let pick = |x: V, y: V, odd: bool| {
            V(if odd { _mm512_shuffle_i64x2::<0xdd>(x.0, y.0) } else { _mm512_shuffle_i64x2::<0x88>(x.0, y.0) })
        };
        let c: [V; 8] = std::array::from_fn(|i| pick(b[i & 5], b[i & 5 | 2], i & 2 != 0));
        *a = std::array::from_fn(|i| pick(c[i & 3], c[i & 3 | 4], i & 4 != 0));
    }
}
#[cfg(not(all(
    target_feature = "avx512f",
    target_feature = "avx512vl",
    target_feature = "avx512bw",
    target_feature = "vpclmulqdq"
)))]
#[inline(always)]
pub fn transpose8(a: &mut [V; 8]) {
    let w = a.map(V::words);
    *a = std::array::from_fn(|i| V::from_words(std::array::from_fn(|j| w[j][i])));
}

/// Quarter i of the result is the XOR of the four quarters of a[i].
#[cfg(all(target_feature = "avx512f", target_feature = "avx512vl", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
#[inline(always)]
pub fn fold_quarters(a: [V; 4]) -> V {
    use std::arch::x86_64::*;
    unsafe {
        let f = |x: V, y: V| V(_mm512_shuffle_i64x2::<0x44>(x.0, y.0)).xor(V(_mm512_shuffle_i64x2::<0xee>(x.0, y.0)));
        let (u, v) = (f(a[0], a[1]), f(a[2], a[3]));
        V(_mm512_shuffle_i64x2::<0x88>(u.0, v.0)).xor(V(_mm512_shuffle_i64x2::<0xdd>(u.0, v.0)))
    }
}
#[cfg(not(all(
    target_feature = "avx512f",
    target_feature = "avx512vl",
    target_feature = "avx512bw",
    target_feature = "vpclmulqdq"
)))]
#[inline(always)]
pub fn fold_quarters(a: [V; 4]) -> V {
    let w = a.map(|x| x.fold128().words());
    V::from_words(std::array::from_fn(|i| w[i / 2][i & 1]))
}
