//! Loads, stores, gathers, prefetch, the fence and the time-stamp counter.
//!
//! Aligned forms keep the instruction's alignment requirement (a misaligned pointer is undefined behaviour here, as it
//! faults there); the others are unaligned. Masked forms read or write only the elements whose mask bit is set, because
//! the instructions suppress faults on masked-off elements and callers rely on that at the ends of buffers. Gathers
//! read each element at base + index * SCALE with the index sign-extended.
//!
//! Timing: the masked loads and stores branch on the mask. A full mask takes one copy. The byte forms take
//! one for a tail mask too and loop over the set bits of any other; the 64-bit forms test all eight bits.
//! Gathers read at addresses taken from the data, as the instructions do.
use super::*;

#[inline(always)]
const fn check_scale(s: i32) {
    assert!(s == 1 || s == 2 || s == 4 || s == 8, "SCALE must be 1, 2, 4 or 8")
}
/// True when the set bits of k are exactly the lowest n bits for some n (the usual tail mask).
#[inline(always)]
const fn is_prefix(k: u64) -> bool {
    k & k.wrapping_add(1) == 0
}

#[inline(always)]
/// # Safety
/// mem_addr must be valid for reads of 16 bytes, which must be initialized.
pub unsafe fn _mm_loadu_si128(mem_addr: *const __m128i) -> __m128i {
    // SAFETY: mem_addr is valid for reads of 16 initialized bytes (# Safety), and read_unaligned needs no alignment.
    unsafe { mem_addr.read_unaligned() }
}
/// The low 64 bits from memory (unaligned), the high 64 bits zero.
#[inline(always)]
/// # Safety
/// mem_addr must be valid for reads of 8 bytes, which must be initialized.
pub unsafe fn _mm_loadl_epi64(mem_addr: *const __m128i) -> __m128i {
    // SAFETY: mem_addr is valid for reads of 8 initialized bytes (# Safety), and read_unaligned needs no alignment.
    unsafe { cast([(mem_addr as *const u64).read_unaligned(), 0]) }
}
#[inline(always)]
/// # Safety
/// mem_addr must be valid for reads of 32 bytes, which must be initialized, and aligned to 32 bytes (as the instruction requires).
pub unsafe fn _mm256_load_si256(mem_addr: *const __m256i) -> __m256i {
    // SAFETY: mem_addr is valid for reads of 32 initialized bytes and aligned to 32 (# Safety), which read needs.
    unsafe { mem_addr.read() }
}
#[inline(always)]
/// # Safety
/// mem_addr must be valid for reads of 32 bytes, which must be initialized.
pub unsafe fn _mm256_loadu_si256(mem_addr: *const __m256i) -> __m256i {
    // SAFETY: mem_addr is valid for reads of 32 initialized bytes (# Safety), and read_unaligned needs no alignment.
    unsafe { mem_addr.read_unaligned() }
}
#[inline(always)]
/// # Safety
/// mem_addr must be valid for writes of 32 bytes, and aligned to 32 bytes (as the instruction requires).
pub unsafe fn _mm256_store_si256(mem_addr: *mut __m256i, a: __m256i) {
    // SAFETY: mem_addr is valid for writes of 32 bytes and aligned to 32 (# Safety), which write needs.
    unsafe { mem_addr.write(a) }
}
#[inline(always)]
/// # Safety
/// mem_addr must be valid for writes of 32 bytes.
pub unsafe fn _mm256_storeu_si256(mem_addr: *mut __m256i, a: __m256i) {
    // SAFETY: mem_addr is valid for writes of 32 bytes (# Safety), and write_unaligned needs no alignment.
    unsafe { mem_addr.write_unaligned(a) }
}
#[inline(always)]
/// # Safety
/// mem_addr must be valid for reads of 64 bytes, which must be initialized, and aligned to 64 bytes (as the instruction requires).
pub unsafe fn _mm512_load_si512(mem_addr: *const __m512i) -> __m512i {
    // SAFETY: mem_addr is valid for reads of 64 initialized bytes and aligned to 64 (# Safety), which read needs.
    unsafe { mem_addr.read() }
}
#[inline(always)]
/// # Safety
/// mem_addr must be valid for reads of 64 bytes, which must be initialized.
pub unsafe fn _mm512_loadu_si512(mem_addr: *const __m512i) -> __m512i {
    // SAFETY: mem_addr is valid for reads of 64 initialized bytes (# Safety), and read_unaligned needs no alignment.
    unsafe { mem_addr.read_unaligned() }
}
#[inline(always)]
/// # Safety
/// mem_addr must be valid for reads of 64 bytes, which must be initialized.
pub unsafe fn _mm512_loadu_pd(mem_addr: *const f64) -> __m512d {
    // SAFETY: mem_addr is valid for reads of 64 initialized bytes (# Safety), and read_unaligned needs no alignment.
    unsafe { (mem_addr as *const __m512d).read_unaligned() }
}
#[inline(always)]
/// # Safety
/// mem_addr must be valid for writes of 64 bytes.
pub unsafe fn _mm512_storeu_si512(mem_addr: *mut __m512i, a: __m512i) {
    // SAFETY: mem_addr is valid for writes of 64 bytes (# Safety), and write_unaligned needs no alignment.
    unsafe { mem_addr.write_unaligned(a) }
}
#[inline(always)]
/// # Safety
/// mem_addr must be valid for writes of 64 bytes.
pub unsafe fn _mm512_storeu_pd(mem_addr: *mut f64, a: __m512d) {
    // SAFETY: mem_addr is valid for writes of 64 bytes (# Safety), and write_unaligned needs no alignment.
    unsafe { (mem_addr as *mut __m512d).write_unaligned(a) }
}
/// A non-temporal store. On x86 it stays non-temporal (two 256-bit or four 128-bit streaming stores), so it carries
/// the instruction's duty: _mm_sfence, executed by the same thread, before any other access to those bytes.
#[inline(always)]
/// # Safety
/// mem_addr must be valid for writes of 64 bytes and aligned to 64 bytes (as the instruction requires), and the caller
/// must execute _mm_sfence on the same thread before the bytes are accessed again, by this thread or any other, as
/// core::arch requires of the instruction (streaming stores are weakly ordered).
pub unsafe fn _mm512_stream_si512(mem_addr: *mut __m512i, a: __m512i) {
    // SAFETY: mem_addr is valid for writes of 64 bytes and aligned to 64 (# Safety), which the two 32-byte or four
    // 16-byte streaming stores need at their 32- or 16-byte-aligned addresses (and write needs elsewhere); the
    // streaming stores are compiled only where the build has their instruction set (AVX, or SSE2, which every x86_64
    // CPU has); the fence they need before other accesses is the caller's duty, passed on in # Safety.
    unsafe {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx", not(miri)))]
        {
            use core::arch::x86_64::_mm256_stream_si256;
            let h: [__m256i; 2] = cast(a);
            let p = mem_addr as *mut __m256i;
            _mm256_stream_si256(p, h[0]);
            _mm256_stream_si256(p.add(1), h[1]);
        }
        #[cfg(all(target_arch = "x86_64", not(target_feature = "avx"), not(miri)))]
        {
            use core::arch::x86_64::_mm_stream_si128;
            let h: [__m128i; 4] = cast(a);
            let p = mem_addr as *mut __m128i;
            _mm_stream_si128(p, h[0]);
            _mm_stream_si128(p.add(1), h[1]);
            _mm_stream_si128(p.add(2), h[2]);
            _mm_stream_si128(p.add(3), h[3]);
        }
        #[cfg(any(not(target_arch = "x86_64"), miri))]
        mem_addr.write(a)
    }
}

/// The mask bits that name one of N bytes: bits at N and above are dropped, so that a tail mask's length is at most N.
#[inline(always)]
const fn low_bits<const N: usize>(k: u64) -> u64 {
    if N >= 64 { k } else { k & ((1u64 << N) - 1) }
}
/// Bytes whose bit in k is set come from memory, the rest are zero; N is 32 or 64, and bits of k at N or above are
/// ignored.
#[inline(always)]
/// # Safety
/// p must be valid for reads of byte i, which must be initialized, for every set bit i of k below N; no other byte is
/// read.
unsafe fn maskz_load_bytes<const N: usize>(k: u64, p: *const u8) -> [u8; N] {
    let k = low_bits::<N>(k);
    // SAFETY: after low_bits every set bit of k is below N, so the prefix copy moves at most N bytes into r, and reads
    // only bytes the caller vouched for (# Safety); the bit-by-bit path reads exactly those bytes.
    unsafe {
        let mut r = [0u8; N];
        if is_prefix(k) {
            core::ptr::copy_nonoverlapping(p, r.as_mut_ptr(), k.count_ones() as usize);
        } else {
            let mut m = k;
            while m != 0 {
                let i = m.trailing_zeros() as usize;
                r[i] = p.wrapping_add(i).read();
                m &= m - 1;
            }
        }
        r
    }
}
#[inline(always)]
/// # Safety
/// p must be valid for writes of byte i for every set bit i of k below N; no other byte is written. Bits of k at N or
/// above are ignored.
unsafe fn mask_store_bytes<const N: usize>(k: u64, p: *mut u8, a: [u8; N]) {
    let k = low_bits::<N>(k);
    // SAFETY: after low_bits every set bit of k is below N, so the prefix copy moves at most N bytes out of a, and
    // writes only bytes the caller vouched for (# Safety); the bit-by-bit path writes exactly those bytes.
    unsafe {
        if is_prefix(k) {
            core::ptr::copy_nonoverlapping(a.as_ptr(), p, k.count_ones() as usize);
        } else {
            let mut m = k;
            while m != 0 {
                let i = m.trailing_zeros() as usize;
                p.wrapping_add(i).write(a[i]);
                m &= m - 1;
            }
        }
    }
}
#[inline(always)]
/// # Safety
/// mem_addr must be valid for reads of byte i, which must be initialized, for every set bit i of k; masked-off bytes
/// are not read.
pub unsafe fn _mm256_maskz_loadu_epi8(k: __mmask32, mem_addr: *const i8) -> __m256i {
    // SAFETY: with every bit set, all 32 bytes are vouched for (# Safety) and read_unaligned needs no alignment;
    // otherwise maskz_load_bytes reads only the bytes whose bit is set, which is its own contract.
    unsafe {
        if k == !0 {
            return (mem_addr as *const __m256i).read_unaligned();
        }
        cast(maskz_load_bytes::<32>(k as u64, mem_addr as *const u8))
    }
}
#[inline(always)]
/// # Safety
/// mem_addr must be valid for reads of byte i, which must be initialized, for every set bit i of k; masked-off bytes
/// are not read.
pub unsafe fn _mm512_maskz_loadu_epi8(k: __mmask64, mem_addr: *const i8) -> __m512i {
    // SAFETY: with every bit set, all 64 bytes are vouched for (# Safety) and read_unaligned needs no alignment;
    // otherwise maskz_load_bytes reads only the bytes whose bit is set, which is its own contract.
    unsafe {
        if k == !0 {
            return (mem_addr as *const __m512i).read_unaligned();
        }
        cast(maskz_load_bytes::<64>(k, mem_addr as *const u8))
    }
}
#[inline(always)]
/// # Safety
/// mem_addr must be valid for writes of byte i for every set bit i of mask; masked-off bytes are not written.
pub unsafe fn _mm512_mask_storeu_epi8(mem_addr: *mut i8, mask: __mmask64, a: __m512i) {
    // SAFETY: with every bit set, all 64 bytes are vouched for (# Safety) and write_unaligned needs no alignment;
    // otherwise mask_store_bytes writes only the bytes whose bit is set, which is its own contract.
    unsafe {
        if mask == !0 {
            return (mem_addr as *mut __m512i).write_unaligned(a);
        }
        mask_store_bytes::<64>(mask, mem_addr as *mut u8, cast(a))
    }
}
#[inline(always)]
/// # Safety
/// mem_addr must be valid for reads of the 8-byte element i (unaligned), which must be initialized, for every set bit i
/// of k; masked-off elements are not read.
pub unsafe fn _mm512_maskz_loadu_epi64(k: __mmask8, mem_addr: *const i64) -> __m512i {
    // SAFETY: with every bit set, all 64 bytes are vouched for (# Safety); otherwise only element i with bit i set is
    // read, and wrapping_add keeps the pointer's provenance; read_unaligned needs no alignment.
    unsafe {
        if k == !0 {
            return (mem_addr as *const __m512i).read_unaligned();
        }
        let mut r = [0i64; 8];
        let mut i = 0;
        while i < 8 {
            if k >> i & 1 == 1 {
                r[i] = mem_addr.wrapping_add(i).read_unaligned();
            }
            i += 1;
        }
        cast(r)
    }
}
#[inline(always)]
/// # Safety
/// mem_addr must be valid for writes of the 8-byte element i (unaligned) for every set bit i of mask; masked-off elements
/// are not written.
pub unsafe fn _mm512_mask_storeu_epi64(mem_addr: *mut i64, mask: __mmask8, a: __m512i) {
    // SAFETY: with every bit set, all 64 bytes are vouched for (# Safety); otherwise only element i with bit i set is
    // written, and wrapping_add keeps the pointer's provenance; write_unaligned needs no alignment.
    unsafe {
        if mask == !0 {
            return (mem_addr as *mut __m512i).write_unaligned(a);
        }
        let a: [i64; 8] = cast(a);
        let mut i = 0;
        while i < 8 {
            if mask >> i & 1 == 1 {
                mem_addr.wrapping_add(i).write_unaligned(a[i]);
            }
            i += 1;
        }
    }
}

/// The address of element i of a gather or scatter: base + index * SCALE bytes. It is formed as an integer and turned
/// back into a pointer with the provenance the program has exposed, because the instruction allows the address to come
/// from the base, from the index, or from both: x86 code often passes absolute addresses as indices (cast from
/// pointers, which exposes them) with a small or zero base. Offsetting the base pointer instead would give a pointer
/// without the right provenance in that case, and reading through it would be undefined behaviour.
#[inline(always)]
fn at<T>(base: *const T, index: i64, scale: i32) -> *const T {
    let addr = base.expose_provenance().wrapping_add((index as isize).wrapping_mul(scale as isize) as usize);
    core::ptr::with_exposed_provenance(addr)
}
#[inline(always)]
/// # Safety
/// For each lane i, the 4 bytes at slice plus offsets[i] * SCALE bytes must be valid for reads (unaligned) and
/// initialized. An element that lies outside the allocation the pointer points into must be at an address the program has exposed
/// (by casting a pointer to an integer, as code does that passes absolute addresses as indices): the address is formed
/// as an integer, with wrapping arithmetic as in the instruction, and read with that exposed provenance.
pub unsafe fn _mm256_i32gather_epi32<const SCALE: i32>(slice: *const i32, offsets: __m256i) -> __m256i {
    // SAFETY: every address at() forms is one the caller vouched for (# Safety): valid for the access, initialized for
    // reads, and inside the pointer's allocation or exposed; read_unaligned and write_unaligned need no alignment.
    unsafe {
        const { check_scale(SCALE) };
        let o: [i32; 8] = cast(offsets);
        cast(lanes!(i32; 8; |i| at(slice, o[i] as i64, SCALE).read_unaligned()))
    }
}
#[inline(always)]
/// # Safety
/// For each lane i whose bit in k is set, the 4 bytes at base_addr plus vindex[i] * SCALE bytes must be valid for reads
/// (unaligned) and initialized; the other lanes read nothing. An element that lies outside the allocation the pointer points into must be at an address the program has exposed
/// (by casting a pointer to an integer, as code does that passes absolute addresses as indices): the address is formed
/// as an integer, with wrapping arithmetic as in the instruction, and read with that exposed provenance.
pub unsafe fn _mm256_mmask_i32gather_epi32<const SCALE: i32>(
    src: __m256i,
    k: __mmask8,
    vindex: __m256i,
    base_addr: *const i32,
) -> __m256i {
    // SAFETY: every address at() forms is one the caller vouched for (# Safety): valid for the access, initialized for
    // reads, and inside the pointer's allocation or exposed; read_unaligned and write_unaligned need no alignment.
    unsafe {
        const { check_scale(SCALE) };
        let (o, s): ([i32; 8], [i32; 8]) = (cast(vindex), cast(src));
        cast(
            lanes!(i32; 8; |i| if k >> i & 1 == 1 { at(base_addr, o[i] as i64, SCALE).read_unaligned() } else { s[i] }),
        )
    }
}
#[inline(always)]
/// # Safety
/// For each lane i, the 8 bytes at slice plus offsets[i] * SCALE bytes must be valid for reads (unaligned) and
/// initialized. An element that lies outside the allocation the pointer points into must be at an address the program has exposed
/// (by casting a pointer to an integer, as code does that passes absolute addresses as indices): the address is formed
/// as an integer, with wrapping arithmetic as in the instruction, and read with that exposed provenance.
pub unsafe fn _mm512_i32gather_pd<const SCALE: i32>(offsets: __m256i, slice: *const f64) -> __m512d {
    // SAFETY: every address at() forms is one the caller vouched for (# Safety): valid for the access, initialized for
    // reads, and inside the pointer's allocation or exposed; read_unaligned and write_unaligned need no alignment.
    unsafe {
        const { check_scale(SCALE) };
        let o: [i32; 8] = cast(offsets);
        cast(lanes!(f64; 8; |i| at(slice, o[i] as i64, SCALE).read_unaligned()))
    }
}
#[inline(always)]
/// # Safety
/// For each lane i, the 8 bytes at slice plus offsets[i] * SCALE bytes must be valid for reads (unaligned) and
/// initialized. An element that lies outside the allocation the pointer points into must be at an address the program has exposed
/// (by casting a pointer to an integer, as code does that passes absolute addresses as indices): the address is formed
/// as an integer, with wrapping arithmetic as in the instruction, and read with that exposed provenance.
pub unsafe fn _mm512_i64gather_epi64<const SCALE: i32>(offsets: __m512i, slice: *const i64) -> __m512i {
    // SAFETY: every address at() forms is one the caller vouched for (# Safety): valid for the access, initialized for
    // reads, and inside the pointer's allocation or exposed; read_unaligned and write_unaligned need no alignment.
    unsafe {
        const { check_scale(SCALE) };
        let o: [i64; 8] = cast(offsets);
        cast(lanes!(i64; 8; |i| at(slice, o[i], SCALE).read_unaligned()))
    }
}

/// A hint only. On x86 it is the instruction itself; on aarch64 the matching PRFM (which, like PREFETCHh, never
/// faults); elsewhere nothing.
#[inline(always)]
// A prefetch reads nothing and never faults, whatever the address, so taking a raw pointer in a safe function is sound.
#[allow(unused_variables, clippy::not_unsafe_ptr_arg_deref)]
pub fn _mm_prefetch<const STRATEGY: i32>(p: *const i8) {
    #[cfg(target_arch = "x86_64")]
    // SAFETY: every x86_64 CPU has SSE, and a prefetch never faults, whatever the address.
    unsafe {
        core::arch::x86_64::_mm_prefetch::<STRATEGY>(p)
    }
    #[cfg(target_arch = "aarch64")]
    // SAFETY: PRFM is a hint: it never faults and writes nothing, whatever the address.
    unsafe {
        match STRATEGY {
            3 => {
                core::arch::asm!("prfm pldl1keep, [{0}]", in(reg) p, options(nostack, preserves_flags, readonly))
            }
            2 => {
                core::arch::asm!("prfm pldl2keep, [{0}]", in(reg) p, options(nostack, preserves_flags, readonly))
            }
            1 => {
                core::arch::asm!("prfm pldl3keep, [{0}]", in(reg) p, options(nostack, preserves_flags, readonly))
            }
            0 => {
                core::arch::asm!("prfm pldl1strm, [{0}]", in(reg) p, options(nostack, preserves_flags, readonly))
            }
            _ => {
                core::arch::asm!("prfm pstl1keep, [{0}]", in(reg) p, options(nostack, preserves_flags, readonly))
            }
        }
    }
}

/// On x86 the instruction itself (it orders the streaming stores of _mm512_stream_si512); elsewhere a full memory fence.
#[inline(always)]
pub fn _mm_sfence() {
    #[cfg(all(target_arch = "x86_64", not(miri)))]
    // SAFETY: every x86_64 CPU has SSE (SFENCE); a fence has no operands.
    unsafe {
        core::arch::x86_64::_mm_sfence()
    }
    #[cfg(any(not(target_arch = "x86_64"), miri))]
    core::sync::atomic::fence(core::sync::atomic::Ordering::SeqCst);
}
/// A cycle-like counter for timing: RDTSC on x86, CNTVCT_EL0 (the virtual counter, a fixed frequency) on aarch64, and
/// elsewhere a counter that only increases by one a call (no time base).
#[inline(always)]
/// # Safety
/// None: it only reads a counter. It is unsafe to keep core::arch::x86_64::_rdtsc's signature.
pub unsafe fn _rdtsc() -> u64 {
    // SAFETY: RDTSC exists on every x86_64 CPU, and MRS of CNTVCT_EL0 is readable at user level on aarch64 Linux; neither touches memory.
    unsafe {
        #[cfg(target_arch = "x86_64")]
        {
            core::arch::x86_64::_rdtsc()
        }
        #[cfg(target_arch = "aarch64")]
        {
            let t: u64;
            core::arch::asm!("mrs {0}, cntvct_el0", out(reg) t, options(nomem, nostack, preserves_flags));
            t
        }
        #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
        {
            static T: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);
            T.fetch_add(1, core::sync::atomic::Ordering::Relaxed) + 1
        }
    }
}
