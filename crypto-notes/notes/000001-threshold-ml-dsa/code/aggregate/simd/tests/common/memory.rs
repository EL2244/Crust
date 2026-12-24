//! Loads, stores and gathers, also against guard pages, so that an emulation that touches a masked lane faults.
use crate::common::*;
use aggregate_simd::emu as E;
use aggregate_simd::emu::{__m128i, __m256i, __m512d, __m512i};

/// Iterations of a main loop (guard-page and gather loops run ITERS / 4 + 100, the guarded gather 200).
const ITERS: usize = 4000;

/// The real intrinsics, each behind a #[target_feature] wrapper so that this file builds for any x86-64 level. On other
/// targets the same names exist and are never called, since real() is false there.
mod r {
    use super::*;
    macro_rules! real { ($($name:ident $(<$g:ident>)? ($($a:ident: $t:ty),*) $(-> $ret:ty)?;)*) => { $(
        /// The real instruction.
        ///
        /// # Safety
        ///
        /// The CPU must have the features this function is compiled with (real() says so), and every pointer must be
        /// valid for the access, as core::arch's function of the same name requires.
        #[cfg(target_arch = "x86_64")]
        #[target_feature(enable = "avx512f,avx512bw,avx512vl,avx2,avx,sse2,sse4.1")]
        #[allow(unused_unsafe)] // _mm_sfence is a safe function on x86_64
        pub unsafe fn $name $(<const $g: i32>)? ($($a: $t),*) $(-> $ret)? {
            // SAFETY: the caller upholds core::arch's contract for the pointers (see # Safety), and this function is
            // compiled with the instruction's features.
            unsafe { core::arch::x86_64::$name $(::<$g>)? ($($a),*) }
        }
        /// Never called: real() is false on this target.
        ///
        /// # Safety
        ///
        /// None to uphold; it is unsafe only so that its callers are written the same way on every target.
        #[cfg(not(target_arch = "x86_64"))]
        #[allow(unused_variables)]
        pub unsafe fn $name $(<const $g: i32>)? ($($a: $t),*) $(-> $ret)? { unreachable!("no real instruction on this target") }
    )* } }
    real! {
        _mm_loadu_si128(p: *const __m128i) -> __m128i;
        _mm_loadl_epi64(p: *const __m128i) -> __m128i;
        _mm256_load_si256(p: *const __m256i) -> __m256i;
        _mm256_loadu_si256(p: *const __m256i) -> __m256i;
        _mm256_store_si256(p: *mut __m256i, a: __m256i);
        _mm256_storeu_si256(p: *mut __m256i, a: __m256i);
        _mm512_load_si512(p: *const __m512i) -> __m512i;
        _mm512_loadu_si512(p: *const __m512i) -> __m512i;
        _mm512_loadu_pd(p: *const f64) -> __m512d;
        _mm512_storeu_si512(p: *mut __m512i, a: __m512i);
        _mm512_storeu_pd(p: *mut f64, a: __m512d);
        _mm512_stream_si512(p: *mut __m512i, a: __m512i);
        _mm256_maskz_loadu_epi8(k: u32, p: *const i8) -> __m256i;
        _mm512_maskz_loadu_epi8(k: u64, p: *const i8) -> __m512i;
        _mm512_mask_storeu_epi8(p: *mut i8, k: u64, a: __m512i);
        _mm512_maskz_loadu_epi64(k: u8, p: *const i64) -> __m512i;
        _mm512_mask_storeu_epi64(p: *mut i64, k: u8, a: __m512i);
        _mm256_i32gather_epi32<S>(p: *const i32, o: __m256i) -> __m256i;
        _mm256_mmask_i32gather_epi32<S>(src: __m256i, k: u8, o: __m256i, p: *const i32) -> __m256i;
        _mm512_i32gather_pd<S>(o: __m256i, p: *const f64) -> __m512d;
        _mm512_i64gather_epi64<S>(o: __m512i, p: *const i64) -> __m512i;
        _mm_sfence();
    }
}

/// Whether this CPU has every feature that the wrappers in r are compiled with, so that the tests can call them.
pub fn real() -> bool {
    #[cfg(target_arch = "x86_64")]
    {
        std::is_x86_feature_detected!("avx512f")
            && std::is_x86_feature_detected!("avx512bw")
            && std::is_x86_feature_detected!("avx512vl")
            && std::is_x86_feature_detected!("avx2")
            && std::is_x86_feature_detected!("sse4.1")
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        false
    }
}

// SAFETY: the C library's mmap, mprotect, munmap and getpagesize, with the argument and result types of their POSIX
// prototypes on 64-bit Linux and macOS (size_t as usize, off_t as i64, int as i32). getpagesize has no preconditions.
unsafe extern "C" {
    fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
    fn mprotect(addr: *mut u8, len: usize, prot: i32) -> i32;
    fn munmap(addr: *mut u8, len: usize) -> i32;
    safe fn getpagesize() -> i32;
}
/// MAP_PRIVATE | MAP_ANONYMOUS.
#[cfg(target_os = "macos")]
const MAP_PRIVATE_ANON: i32 = 0x1002;
#[cfg(not(target_os = "macos"))]
const MAP_PRIVATE_ANON: i32 = 0x22;
/// The bytes of a guarded window: the unit the guard-page tests draw positions in, whatever the system's page size.
const WIN: usize = 4096;
#[derive(Clone, Copy)]
enum Side {
    /// The window ends where a guard page starts.
    Tail,
    /// The window starts where a guard page ends.
    Head,
}
/// A window of WIN seeded bytes next to an inaccessible page, so that any access past that edge faults, which ends the
/// test process (a failure). The window lies at one end of a readable page of the system's size between two guards (on
/// 4 KB pages it touches both); only its bytes come from the generator, so the digests do not depend on the page size.
struct Guarded {
    map: *mut u8,
    page: usize,
    win: *mut u8,
}
impl Guarded {
    fn new(side: Side, rng: &mut Rng) -> Self {
        let page = getpagesize() as usize;
        assert!(page >= WIN && page.is_multiple_of(WIN), "page size {page}");
        // SAFETY: a new private anonymous mapping (PROT_READ | PROT_WRITE) at an address the kernel picks touches no
        // memory that anything else uses.
        let map = unsafe { mmap(core::ptr::null_mut(), 3 * page, 3, MAP_PRIVATE_ANON, -1, 0) };
        assert!(!map.is_null() && map as isize != -1, "mmap failed");
        let (first, last) = (map, map.wrapping_add(2 * page));
        // SAFETY: the first and the last page of the three are this mapping's own, and nothing refers to them yet.
        assert_eq!(unsafe { mprotect(first, page, 0) }, 0);
        // SAFETY: as above.
        assert_eq!(unsafe { mprotect(last, page, 0) }, 0);
        let win = match side {
            Side::Tail => map.wrapping_add(2 * page - WIN),
            Side::Head => map.wrapping_add(page),
        };
        // SAFETY: win..win + WIN lies in the middle page, which is readable, writable, and referred to by nothing else.
        rng.fill(unsafe { core::slice::from_raw_parts_mut(win, WIN) });
        Self { map, page, win }
    }
    fn start(&self) -> *mut u8 {
        self.win
    }
    fn end(&self) -> *mut u8 {
        self.win.wrapping_add(WIN)
    }
    fn bytes(&self) -> &[u8] {
        // SAFETY: the window is WIN readable bytes that live as long as self; the tests write to it only through raw
        // pointers, never while a slice returned here is alive.
        unsafe { core::slice::from_raw_parts(self.win, WIN) }
    }
    fn copy_from(&self, o: &Self) {
        // SAFETY: both windows are WIN readable and writable bytes, in two different mappings, so they do not overlap.
        unsafe { core::ptr::copy_nonoverlapping(o.win, self.win, WIN) }
    }
    /// Whether the readable page outside the window still holds only the zeros mmap gave it.
    fn rest_untouched(&self) -> bool {
        // SAFETY: the middle page is readable, lives as long as self, and nothing writes to it while this slice lives.
        let all = unsafe { core::slice::from_raw_parts(self.map.wrapping_add(self.page), self.page) };
        let at = self.win as usize - self.map as usize - self.page;
        all[..at].iter().chain(&all[at + WIN..]).all(|&b| b == 0)
    }
}
impl Drop for Guarded {
    fn drop(&mut self) {
        // SAFETY: unmaps exactly the mapping that new made; no slice of it outlives self.
        unsafe { munmap(self.map, 3 * self.page) };
    }
}

#[repr(C, align(64))]
struct Buf([u8; 8192]);
fn buf(rng: &mut Rng) -> Box<Buf> {
    let mut b = Box::new(Buf([0; 8192]));
    rng.fill(&mut b.0);
    b
}
/// Masks of the shapes that matter: random or edge-valued (as the generator gives), tail (low n bits), head (high
/// bits from n up), a single bit, none, all.
fn mask(rng: &mut Rng, bits: u32) -> u64 {
    let all = if bits == 64 { !0u64 } else { (1u64 << bits) - 1 };
    let n = rng.below(bits as u64 + 1) as u32;
    let low = if n == 64 { !0 } else { (1u64 << n) - 1 };
    (match rng.below(7) {
        0 => draw::<u64>(rng),
        1 => low,
        2 => !low,
        3 => 1u64 << rng.below(bits as u64),
        4 => 0,
        5 => !0,
        _ => rng.next(),
    }) & all
}
/// The real result x against the emulation's y, with a description of the call made only on a mismatch.
fn eq<T: Plain, U: Plain>(what: &str, x: T, y: U, ctx: impl Fn() -> String) {
    if bytes(&x) != bytes(&y) {
        panic!("{what} {}: real {:x?} emu {:x?}", ctx(), bytes(&x), bytes(&y));
    }
}
/// Hashes the emulation's result e and, when real is set, compares it with the real instruction's. Each use passes
/// pointers that are valid for the access its intrinsic makes; a comment at each use says why.
macro_rules! both { ($h:expr, $real:expr, $name:ident $(::<$g:tt>)?, ($($a:expr),*), $ctx:expr) => {{
    // SAFETY: the pointers are valid for the access (see the use), which is the contract of E's function.
    let e = unsafe { E::$name $(::<$g>)? ($($a),*) };
    $h.put(&bytes(&e));
    if $real {
        // SAFETY: as above, and $real is true only when real() found the features that r's functions are compiled with.
        let r = unsafe { r::$name $(::<$g>)? ($($a),*) };
        eq(stringify!($name), r, e, $ctx)
    }
}} }

pub fn loads(real: bool) -> u128 {
    let (mut h, mut rng) = (Fnv::new(), Rng::new(seed0("loads")));
    let b = buf(&mut rng);
    for _ in 0..ITERS {
        let off = rng.below(8192 - 64) as usize;
        let p = b.0.as_ptr().wrapping_add(off);
        let (p32, p64) = (b.0.as_ptr().wrapping_add(off & !31), b.0.as_ptr().wrapping_add(off & !63));
        let c = || format!("at offset {off}");
        // off + 64 <= 8192, so each load (at most 64 bytes) from p, p32 or p64 lies in b; b is aligned to 64, so p32
        // and p64 have the alignments that the aligned loads need.
        both!(h, real, _mm_loadu_si128, (p as _), c);
        both!(h, real, _mm_loadl_epi64, (p as _), c);
        both!(h, real, _mm256_loadu_si256, (p as _), c);
        both!(h, real, _mm256_load_si256, (p32 as _), c);
        both!(h, real, _mm512_loadu_si512, (p as _), c);
        both!(h, real, _mm512_load_si512, (p64 as _), c);
        both!(h, real, _mm512_loadu_pd, (p as _), c);
    }
    h.0
}

pub fn stores(real: bool) -> u128 {
    let (mut h, mut rng) = (Fnv::new(), Rng::new(seed0("stores")));
    // x takes the real stores, y the emulation's.
    let (mut x, mut y) = (buf(&mut rng), Box::new(Buf([0; 8192])));
    y.0 = x.0;
    for i in 0..ITERS {
        let off = rng.below(8192 - 64) as usize;
        let (v, d): (__m512i, __m512d) = (draw(&mut rng), draw(&mut rng));
        let v2: __m256i = draw(&mut rng);
        let (px, py) = (x.0.as_mut_ptr().wrapping_add(off), y.0.as_mut_ptr().wrapping_add(off));
        let (a32, a64) = (off & !31, off & !63);
        // SAFETY: off + 64 <= 8192, so each store (at most 64 bytes) at px, py, a32 or a64 lies in x or y; both are
        // aligned to 64, so a32 and a64 have the alignments that the aligned and streaming stores need.
        unsafe {
            match i % 6 {
                0 => {
                    E::_mm512_storeu_si512(py as _, v);
                    if real {
                        r::_mm512_storeu_si512(px as _, v)
                    }
                }
                1 => {
                    E::_mm512_storeu_pd(py as _, d);
                    if real {
                        r::_mm512_storeu_pd(px as _, d)
                    }
                }
                2 => {
                    E::_mm256_storeu_si256(py as _, v2);
                    if real {
                        r::_mm256_storeu_si256(px as _, v2)
                    }
                }
                3 => {
                    E::_mm256_store_si256(y.0.as_mut_ptr().add(a32) as _, v2);
                    if real {
                        r::_mm256_store_si256(x.0.as_mut_ptr().add(a32) as _, v2)
                    }
                }
                4 => {
                    E::_mm512_stream_si512(y.0.as_mut_ptr().add(a64) as _, v);
                    E::_mm_sfence();
                    if real {
                        r::_mm512_stream_si512(x.0.as_mut_ptr().add(a64) as _, v);
                        r::_mm_sfence()
                    }
                }
                _ => {
                    let k = mask(&mut rng, 8) as u8;
                    E::_mm512_mask_storeu_epi64(py as _, k, v);
                    if real {
                        r::_mm512_mask_storeu_epi64(px as _, k, v)
                    }
                }
            }
        }
        h.put(&y.0[off.saturating_sub(64)..(off + 128).min(8192)]);
        if real {
            assert!(x.0 == y.0, "store kind {} at offset {off} left different memory", i % 6);
        }
    }
    h.put(&y.0);
    h.0
}

pub fn masked_loads(real: bool) -> u128 {
    let (mut h, mut rng) = (Fnv::new(), Rng::new(seed0("masked_loads")));
    let b = buf(&mut rng);
    for _ in 0..ITERS {
        let off = rng.below(8192 - 64) as usize;
        let p = b.0.as_ptr().wrapping_add(off);
        let (k64, k32, k8) = (mask(&mut rng, 64), mask(&mut rng, 32) as u32, mask(&mut rng, 8) as u8);
        // off + 64 <= 8192, so the 64 bytes from p, which hold every lane of these loads, lie in b.
        both!(h, real, _mm512_maskz_loadu_epi8, (k64, p as _), || format!("k={k64:x} off={off}"));
        both!(h, real, _mm256_maskz_loadu_epi8, (k32, p as _), || format!("k={k32:x} off={off}"));
        both!(h, real, _mm512_maskz_loadu_epi64, (k8, p as _), || format!("k={k8:x} off={off}"));
    }
    h.0
}

/// Windows that run off the end of a guarded window into its guard page (tail), or start in the guard page before one
/// (head), with masks that cover only the readable part: the instructions suppress the fault, and the emulation must
/// not touch the guard page.
pub fn masked_loads_at_guard_pages(real: bool) -> u128 {
    let (mut h, mut rng) = (Fnv::new(), Rng::new(seed0("masked_loads_at_guard_pages")));
    let (gt, gh) = (Guarded::new(Side::Tail, &mut rng), Guarded::new(Side::Head, &mut rng));
    for _ in 0..ITERS / 4 + 100 {
        for &(w, lanes) in &[(1usize, 64u32), (1, 32), (8, 8)] {
            let n = rng.below(lanes as u64 + 1) as u32; // lanes inside the window
            let inside = if n == 64 { !0u64 } else { (1u64 << n) - 1 };
            let sub = mask(&mut rng, lanes) & inside;
            // The load starts n lanes before the guard page after gt's window (its first n lanes are readable)...
            let tail = gt.end().wrapping_sub(w * n as usize);
            // ...or starts lanes - n lanes before gh's window (its last n lanes are readable).
            let head = gh.start().wrapping_sub(w * (lanes - n) as usize);
            let hsub = if lanes == 64 {
                sub.wrapping_shl(64 - n)
            } else {
                (sub << (lanes - n)) & ((1u64 << lanes) - 1)
            };
            let hsub = if n == 0 { 0 } else { hsub };
            for (p, k, side) in [(tail, sub, "tail"), (head, hsub, "head")] {
                let c = || format!("{side} n={n} k={k:x}");
                // The lanes that k selects lie in the readable window; a masked load reads only those (the instruction
                // suppresses faults on the others, and an emulation that touched them would fault and end the test).
                match (w, lanes) {
                    (1, 64) => both!(h, real, _mm512_maskz_loadu_epi8, (k, p as _), c),
                    (1, _) => both!(h, real, _mm256_maskz_loadu_epi8, (k as u32, p as _), c),
                    _ => both!(h, real, _mm512_maskz_loadu_epi64, (k as u8, p as _), c),
                }
            }
        }
    }
    h.0
}

/// The same for the masked stores: each store goes to its own guarded window (same initial bytes), then the windows are
/// compared.
pub fn masked_stores_at_guard_pages(real: bool) -> u128 {
    let (mut h, mut rng) = (Fnv::new(), Rng::new(seed0("masked_stores_at_guard_pages")));
    // The x windows take the real stores, the y windows the emulation's.
    let (xt, xh) = (Guarded::new(Side::Tail, &mut rng), Guarded::new(Side::Head, &mut rng));
    let (yt, yh) = (Guarded::new(Side::Tail, &mut rng), Guarded::new(Side::Head, &mut rng));
    yt.copy_from(&xt);
    yh.copy_from(&xh);
    for it in 0..ITERS / 4 + 100 {
        let (w, lanes) = if it % 2 == 0 { (1usize, 64u32) } else { (8, 8) };
        let n = rng.below(lanes as u64 + 1) as u32;
        let inside = if n == 64 { !0u64 } else { (1u64 << n) - 1 };
        let sub = mask(&mut rng, lanes) & inside;
        let hsub = if n == 0 {
            0
        } else if lanes == 64 {
            sub.wrapping_shl(64 - n)
        } else {
            (sub << (lanes - n)) & 0xff
        };
        let v: __m512i = draw(&mut rng);
        for (tail, k) in [(true, sub), (false, hsub)] {
            let (x, y) = if tail { (&xt, &yt) } else { (&xh, &yh) };
            let at = |g: &Guarded| {
                if tail {
                    g.end().wrapping_sub(w * n as usize)
                } else {
                    g.start().wrapping_sub(w * (lanes - n) as usize)
                }
            };
            // SAFETY: the lanes that k selects lie in the writable window, and a masked store writes only those (the
            // instruction suppresses faults on the others, and an emulation that touched them would fault).
            unsafe {
                if w == 1 {
                    E::_mm512_mask_storeu_epi8(at(y) as _, k, v);
                    if real {
                        r::_mm512_mask_storeu_epi8(at(x) as _, k, v)
                    }
                } else {
                    E::_mm512_mask_storeu_epi64(at(y) as _, k as u8, v);
                    if real {
                        r::_mm512_mask_storeu_epi64(at(x) as _, k as u8, v)
                    }
                }
            }
            // A store touches at most the 64 bytes next to the guard.
            h.put(if tail { &y.bytes()[WIN - 64..] } else { &y.bytes()[..64] });
            if real {
                assert!(
                    x.bytes() == y.bytes(),
                    "{} w={w} n={n} k={k:x}: windows differ",
                    if tail { "tail" } else { "head" }
                );
            }
        }
    }
    for y in [&yt, &yh] {
        h.put(y.bytes());
        assert!(y.rest_untouched(), "the emulation wrote outside its window");
    }
    h.0
}

pub fn masked_stores(real: bool) -> u128 {
    let (mut h, mut rng) = (Fnv::new(), Rng::new(seed0("masked_stores")));
    let (mut x, mut y) = (buf(&mut rng), Box::new(Buf([0; 8192])));
    y.0 = x.0;
    for _ in 0..ITERS {
        let off = rng.below(8192 - 64) as usize;
        let (v, k): (__m512i, u64) = (draw(&mut rng), mask(&mut rng, 64));
        // SAFETY: off + 64 <= 8192, so the 64 bytes from off, which hold every lane of the store, lie in x and in y.
        unsafe {
            E::_mm512_mask_storeu_epi8(y.0.as_mut_ptr().add(off) as _, k, v);
            if real {
                r::_mm512_mask_storeu_epi8(x.0.as_mut_ptr().add(off) as _, k, v)
            }
        }
        h.put(&y.0[off..off + 64]);
        if real {
            assert!(x.0 == y.0, "_mm512_mask_storeu_epi8 k={k:x} off={off}");
        }
    }
    h.put(&y.0);
    h.0
}

/// Indices in [lo, hi] such that base + index * scale stays inside a 4096-byte buffer whose middle is base.
fn idx(rng: &mut Rng, scale: i32, elem: i64) -> i64 {
    let (lo, hi) = (-2048 / scale as i64, (2048 - elem) / scale as i64);
    lo + rng.below((hi - lo + 1) as u64) as i64
}
fn gathers_with<const S: i32>(h: &mut Fnv, real: bool, rng: &mut Rng) {
    let b = buf(rng);
    let base = b.0.as_ptr().wrapping_add(4096);
    for _ in 0..ITERS / 4 + 100 {
        let o32: [i32; 8] = core::array::from_fn(|_| idx(rng, S, 4) as i32);
        let o32d: [i32; 8] = core::array::from_fn(|_| idx(rng, S, 8) as i32);
        let o64: [i64; 8] = core::array::from_fn(|_| idx(rng, S, 8));
        let (src, k): (__m256i, u8) = (draw(rng), mask(rng, 8) as u8);
        let (v32, v32d, v64): (__m256i, __m256i, __m512i) = (cast(o32), cast(o32d), cast(o64));
        let c = || format!("scale {S}");
        // idx keeps base + index * S and the element after it inside b's 8192 bytes, whose middle is base.
        both!(h, real, _mm256_i32gather_epi32::<S>, (base as _, v32), c);
        both!(h, real, _mm256_mmask_i32gather_epi32::<S>, (src, k, v32, base as _), c);
        both!(h, real, _mm512_i32gather_pd::<S>, (v32d, base as _), c);
        both!(h, real, _mm512_i64gather_epi64::<S>, (v64, base as _), c);
    }
    // Masked-off lanes of the masked gather point before the window into its guard page, or past its end (a guard on
    // 4 KB pages): only the unmasked lanes may be read.
    let g = Guarded::new(Side::Head, rng);
    for _ in 0..200 {
        let k = mask(rng, 8) as u8;
        let base = g.start() as *const i32;
        let o: [i32; 8] = core::array::from_fn(|i| {
            if k >> i & 1 == 1 {
                (rng.below((WIN as u64 - 4) / S as u64)) as i32
            } else {
                [-1, -8, (WIN as i32 + 16) / S][rng.below(3) as usize]
            }
        });
        let (v, src): (__m256i, __m256i) = (cast(o), draw(rng));
        // The lanes that k selects read 4 bytes inside the window; a masked gather reads only those.
        both!(h, real, _mm256_mmask_i32gather_epi32::<S>, (src, k, v, base), || format!(
            "scale {S} k={k:x} (guard)"
        ));
    }
}
pub fn gathers(real: bool) -> u128 {
    let (mut h, mut rng) = (Fnv::new(), Rng::new(seed0("gathers")));
    gathers_with::<1>(&mut h, real, &mut rng);
    gathers_with::<2>(&mut h, real, &mut rng);
    gathers_with::<4>(&mut h, real, &mut rng);
    gathers_with::<8>(&mut h, real, &mut rng);
    h.0
}
