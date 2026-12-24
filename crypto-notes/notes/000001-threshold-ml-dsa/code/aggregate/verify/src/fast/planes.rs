//! The bit planes of t1 on AVX-512 with VBMI and GFNI, and on AVX2. A group is 64 coefficients of ten bits.
use crate::forms::any_keys::records::GROUP_BYTES;
use crate::forms::any_keys::records::KEY;
use crate::register::PK_BYTES;
use core::arch::x86_64::*;

/// Writes the planes, or returns false where the processor lacks the instructions.
pub(crate) fn wide(pk: &[u8; PK_BYTES], out: &mut [u64; KEY]) -> bool {
    let usable = super::messages::usable();
    if usable {
        // SAFETY: usable() is true only where the processor executes each instruction that by_bytes enables.
        unsafe { by_bytes(pk, out) }
    }
    usable
}
/// As wide.
pub(crate) fn narrow(pk: &[u8; PK_BYTES], out: &mut [u64; KEY]) -> bool {
    let usable = crate::cpu::level() >= 2;
    if usable {
        // SAFETY: level 2 includes AVX2 (cpu::decide).
        unsafe { by_masks(pk, out) }
    }
    usable
}

/// Word q takes eight bytes of a group from 10 q + from on.
const fn window(from: usize) -> [u8; 64] {
    let (mut t, mut i) = ([0; 64], 0);
    while i < 64 {
        let at = 10 * (i / 8) + from + i % 8;
        t[i] = if at < 64 { at } else { at + 48 } as u8;
        i += 1
    }
    t
}
/// Byte 7 - c of a word takes eight bits of coefficient c from bit low on.
const fn shifts(low: usize) -> u64 {
    let (mut x, mut c) = (0, 0);
    while c < 8 {
        x |= ((10 * c + low - if c < 4 { 0 } else { 16 }) as u64) << (8 * (7 - c));
        c += 1
    }
    x
}
/// Byte 8 e + q takes byte 8 q + e.
const TURN: [u8; 64] = {
    let (mut t, mut i) = ([0; 64], 0);
    while i < 64 {
        t[i] = (8 * (i % 8) + i / 8) as u8;
        i += 1
    }
    t
};
/// # Safety
/// The processor executes the instructions that this function enables.
#[target_feature(enable = "avx512f,avx512bw,avx512vl,avx512vbmi,gfni")]
unsafe fn by_bytes(pk: &[u8; PK_BYTES], out: &mut [u64; KEY]) {
    // SAFETY: each load reads 64 bytes of a constant or of a group of 80, and each store writes eight of a
    // group's ten words.
    unsafe {
        let load = |t: &[u8]| _mm512_loadu_si512(t[..64].as_ptr().cast());
        let (first, second, turn) = (load(&const { window(0) }), load(&const { window(2) }), load(&TURN));
        let pick = _mm512_set1_epi64(0x8040_2010_0804_0201u64 as i64);
        for (group, planes) in
            pk[32..].as_chunks::<GROUP_BYTES>().0.iter().zip(out[4..].as_chunks_mut::<10>().0)
        {
            let (a, b) = (load(group), load(&group[16..]));
            let (x, y) = (_mm512_permutex2var_epi8(a, first, b), _mm512_permutex2var_epi8(a, second, b));
            for low in [0, 2] {
                let shift = _mm512_set1_epi64(shifts(low) as i64);
                let bytes = _mm512_multishift_epi64_epi8(shift, x);
                let bytes = _mm512_mask_multishift_epi64_epi8(bytes, 0x0f0f_0f0f_0f0f_0f0f, shift, y);
                let bits = _mm512_gf2p8affine_epi64_epi8::<0>(pick, bytes);
                _mm512_storeu_si512(
                    planes[low..low + 8].as_mut_ptr().cast(),
                    _mm512_permutexvar_epi8(turn, bits),
                )
            }
        }
    }
}
/// # Safety
/// The processor executes AVX2 instructions.
#[target_feature(enable = "avx2")]
unsafe fn by_masks(pk: &[u8; PK_BYTES], out: &mut [u64; KEY]) {
    // Each half takes eight coefficients from ten bytes. The upper half is loaded six bytes early, so that no
    // load passes the end of a group.
    let spread = _mm256_setr_epi8(
        0, 1, 1, 2, 2, 3, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 6, 7, 7, 8, 8, 9, 9, 10, 11, 12, 12, 13, 13, 14, 14,
        15,
    );
    let up = _mm256_setr_epi16(64, 16, 4, 1, 64, 16, 4, 1, 64, 16, 4, 1, 64, 16, 4, 1);
    for (group, planes) in pk[32..].as_chunks::<GROUP_BYTES>().0.iter().zip(out[4..].as_chunks_mut::<10>().0)
    {
        // SAFETY: each load reads 16 bytes of the group.
        let half = |at: usize| unsafe { _mm_loadu_si128(group[at..at + 16].as_ptr().cast()) };
        let sixteen = |i: usize| {
            _mm256_mullo_epi16(
                _mm256_shuffle_epi8(_mm256_set_m128i(half(20 * i + 4), half(20 * i)), spread),
                up,
            )
        };
        *planes = [0; 10];
        for h in 0..2 {
            let (a, b) = (sixteen(2 * h), sixteen(2 * h + 1));
            let packed = |a, b| _mm256_permute4x64_epi64::<0xd8>(_mm256_packus_epi16(a, b));
            let low = _mm256_set1_epi16(255);
            let mut top = packed(_mm256_srli_epi16::<8>(a), _mm256_srli_epi16::<8>(b));
            let mut rest = packed(_mm256_and_si256(a, low), _mm256_and_si256(b, low));
            for e in (2..10).rev() {
                planes[e] |= u64::from(_mm256_movemask_epi8(top) as u32) << (32 * h);
                top = _mm256_add_epi8(top, top)
            }
            for e in [1, 0] {
                planes[e] |= u64::from(_mm256_movemask_epi8(rest) as u32) << (32 * h);
                rest = _mm256_add_epi8(rest, rest)
            }
        }
    }
}
